/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64 -- proof-setup: allow-public-import
public import GeneratedLean.BugInjectionMutantAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Common.RflKernel

/-!
# `Natural/Bug35` Mutated `message_decrypt_prekey` Sub-Atom Windows

Pre-verified contiguous `CodeAtom` windows carved from `bug35MdpClosureAtom` (`14,120` B)
covering the existing-session fast path (which skips `is_trusted_identity`) so `sym_steps`
runs in `O(window)` per instruction.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.NatTail.Bug35DecryptPrekeySubAtoms

open Arm64
open AtomSep.ObjLink (AtomId CodeAtom)
open scoped LibsignalBinary.Proofs.Common.RflKernel
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (checkSubCodeAtom)
open CryptoVerification.BugInjection.MutantAtoms (
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvNtCsaH01afIOROt_18libsignal_protocol7session19process_prekey_impl0ECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvNtCsaH01afIOROt_18libsignal_protocol7session19process_prekey_impl0ECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId
  rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtomId
  rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtom
  rNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekeyAtom
  rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId
  lanon_f338034f43cf1bed19add95adef97012_1AtomId
)

/-- Mutated `libsignal_cli_handshake::decrypt_prekey` atom (`512` B). -/
abbrev bug35DecryptPrekeyAtom : CodeAtom :=
  rNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekeyAtom

/-- Mutated `message_decrypt_prekey<Coins>::{closure#0}` atom (`14,120` B). -/
abbrev bug35MdpClosureAtom : CodeAtom :=
  rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtom

/-- Mutated `drop_glue<process_prekey_impl::{closure#0}>` atom (`376` B). -/
abbrev bug35DropProcessPrekeyAtom : CodeAtom :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvNtCsaH01afIOROt_18libsignal_protocol7session19process_prekey_impl0ECsluRIhIFoUaA_23libsignal_cli_handshakeAtom

/-- Mutant `AtomId` for `drop_glue<process_prekey_impl>`. -/
abbrev bug35DropProcessPrekeyAtomId : AtomId :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvNtCsaH01afIOROt_18libsignal_protocol7session19process_prekey_impl0ECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId

/-- Mutant `AtomId` for `drop_glue<SessionStructure>`. -/
abbrev bug35DropSsAtomId : AtomId :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId

/-- Mutant `AtomId` for `try_decrypt_with_state<Coins>`. -/
abbrev bug35TryDecryptAtomId : AtomId :=
  rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtomId

/-- Mutant `AtomId` for `Chain::clone`. -/
abbrev bug35ChainCloneAtomId : AtomId :=
  rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId

/-- Mutant `AtomId` for `drop_glue<SignalProtocolError>`. -/
abbrev bug35DropSpeAtomId : AtomId :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId

/-- Mutant `AtomId` for `lanon_1` (`RawWaker::NOOP` vtable). -/
abbrev bug35WakerVtAtomId : AtomId :=
  lanon_f338034f43cf1bed19add95adef97012_1AtomId

@[expose] def b35Win0000Atom : CodeAtom where
  id := { unit := "__b35_mdp", idx := 0x0000 }
  align := 4
  bytes := ([
    0x6db923e9#32, 0xa9017bfd#32, 0xa9026ffc#32, 0xa90367fa#32, 0xa9045ff8#32,
    0xa90557f6#32, 0xa9064ff4#32, 0x910043fd#32, 0xd13203ff#32, 0xf90003ff#32,
    0xaa0203f9#32, 0xaa0103f3#32, 0x394b0028#32, 0xaa0003f4#32, 0x910e03fc#32,
    0x910883fb#32, 0x7100111f#32, 0x5400024d#32, 0x7100191f#32, 0x5400032c#32,
    0x7100151f#32, 0x54000841#32, 0xf9416660#32, 0xf9416a61#32, 0xf9400c29#32,
    0x910fc3e8#32, 0xaa1903e1#32, 0xd63f0120#32, 0xf941fbf7#32, 0xb1000eff#32,
    0x54001301#32, 0x92800048#32, 0xf9000288#32, 0x528000a8#32, 0x14000d57#32,
    0x7100091f#32, 0x910b2278#32, 0xf90067f9#32, 0x540002ad#32, 0x71000d1f#32,
    0x540007e1#32, 0xf9416660#32, 0xf9416a61#32, 0x14000020#32, 0x71001d1f#32,
    0x540006e1#32, 0xf9416660#32, 0xf9416a61#32, 0xf9400c29#32, 0x910fc3e8#32,
    0xaa1903e1#32, 0xd63f0120#32, 0xf941fbf7#32, 0xb1000eff#32, 0x54000d61#32,
    0x92800048#32, 0xf9000288#32, 0x528000e8#32, 0x14000d3f#32, 0x3501adc8#32,
    0xad400660#32, 0x3dc01a63#32, 0xf9400661#32, 0xf9400e60#32, 0x3d803663#32,
    0xad038660#32, 0xad410a60#32, 0xad048a60#32, 0xad420a61#32, 0x9e660008#32,
    0xad058a61#32, 0xf9400d08#32, 0xd63f0100#32, 0xf9016660#32, 0xf9016a61#32,
    0xf9400c29#32, 0x910fc3e8#32, 0xaa1903e1#32, 0x910fc3f5#32, 0xd63f0120#32,
    0xf941fbf9#32, 0xb1000f3f#32, 0x54000641#32
  ] : List (BitVec 32)).flatMap leBytes32
  relocs := []

theorem b35Win0000Atom_ok :
    checkSubCodeAtom bug35MdpClosureAtom b35Win0000Atom 0x0000 = true := by
  rfl_kernel

@[expose] def b35Win0210Atom : CodeAtom where
  id := { unit := "__b35_mdp", idx := 0x0210 }
  align := 4
  bytes := ([
    0x3cc84380#32, 0x3cc94381#32, 0x9103a3e0#32, 0xb94427e8#32, 0xb94403f6#32,
    0x9100e2a1#32, 0xf941fff7#32, 0x52802702#32, 0xad000760#32, 0xb90243e8#32,
    0x94000000#32, 0xf9416a7a#32, 0xf9416675#32, 0xf9400348#32, 0xb4000068#32,
    0xaa1503e0#32, 0xd63f0100#32, 0xf9400741#32, 0xb4000081#32, 0xf9400b42#32,
    0xaa1503e0#32, 0x94000000#32, 0xb1000b3f#32, 0x54001381#32, 0xad400760#32,
    0xb94243e8#32, 0xb903a3e8#32, 0xad0b0760#32, 0x14000cd1#32, 0xf9416a78#32,
    0x3cc7c380#32, 0x3cc8c381#32, 0xb9441fe9#32, 0xb943fbf6#32, 0xf9416675#32,
    0xf9400308#32, 0xad080760#32, 0xb90343e9#32, 0xb4000068#32, 0xaa1503e0#32,
    0xd63f0100#32, 0xf9400701#32, 0xb4000081#32, 0xf9400b02#32, 0xaa1503e0#32,
    0x94000000#32, 0xb1000aff#32, 0x540008e0#32, 0x910c83e8#32, 0x140000a1#32,
    0xf9416a78#32, 0x3cc7c380#32, 0x3cc8c381#32, 0xb9441fe9#32, 0xb943fbf6#32,
    0xf9416675#32, 0xf9400308#32, 0xad050760#32, 0xb902e3e9#32, 0xb4000068#32,
    0xaa1503e0#32, 0xd63f0100#32, 0xf9400701#32, 0xb4000081#32, 0xf9400b02#32,
    0xaa1503e0#32, 0x94000000#32, 0xb1000aff#32, 0x54001161#32, 0xb9429a68#32,
    0x7100091f#32, 0x540005e0#32
  ] : List (BitVec 32)).flatMap leBytes32
  relocs := [
    { offset := 0x28, kind := .call26,
      target := .sym "memcpy" false, addend := 0 },
    { offset := 0x54, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
    { offset := 0xb4, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
    { offset := 0x108, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }
  ]

theorem b35Win0210Atom_ok :
    checkSubCodeAtom bug35MdpClosureAtom b35Win0210Atom 0x0210 = true := by
  rfl_kernel

@[expose] def b35Win03e8Atom : CodeAtom where
  id := { unit := "__b35_mdp", idx := 0x03e8 }
  align := 4
  bytes := ([
    0xa948a260#32, 0x91038262#32, 0xf9403e61#32, 0xf9401108#32, 0xd63f0100#32,
    0xf9016660#32, 0xf9016a61#32, 0xf9400c29#32, 0x910fc3e8#32, 0xaa1903e1#32,
    0xd63f0120#32, 0xf941fbf7#32, 0xb1000eff#32, 0x540000a1#32, 0x92800048#32,
    0xf9000288#32, 0x52800108#32, 0x14000c6e#32, 0xf9416a78#32, 0x3cc7c380#32,
    0x3cc8c381#32, 0xb9441fe9#32, 0xb943fbf6#32, 0xf9416675#32, 0xf9400308#32,
    0xad098760#32, 0xb90373e9#32, 0xb4000068#32, 0xaa1503e0#32, 0xd63f0100#32,
    0xf9400701#32, 0xb4000081#32, 0xf9400b02#32, 0xaa1503e0#32, 0x94000000#32,
    0xb1000aff#32, 0x54000541#32, 0xaa1303e0#32, 0xf84f8c08#32, 0x91063009#32,
    0xb9419c0a#32, 0x3dc00120#32, 0xb9418816#32, 0xb100051f#32, 0xb90393ea#32,
    0x3d800380#32, 0x54000040#32, 0x94000000#32, 0xa94ede75#32, 0xb40003f7#32,
    0x910022b8#32, 0x14000004#32, 0xf10006f7#32, 0x91006318#32, 0x54000340#32,
    0xf85f8301#32, 0xb4ffff81#32, 0xf9400300#32, 0x52800022#32, 0x94000000#32,
    0x17fffff8#32, 0xb100073f#32, 0x91038275#32, 0x54000600#32, 0xad400760#32,
    0x9103d269#32, 0xb94243e8#32, 0x91046260#32, 0x9103a3e1#32, 0x52802702#32,
    0xb900f276#32, 0x3c8f4260#32, 0xb9011668#32, 0x3d800521#32, 0x94000000#32,
    0x14000029#32, 0xf9006bf4#32, 0x14000036#32, 0x910d43e8#32, 0x1400000d#32,
    0xf9407268#32, 0xb40028e8#32
  ] : List (BitVec 32)).flatMap leBytes32
  relocs := [
    { offset := 0x88, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
    { offset := 0xbc, kind := .call26,
      target := .atom bug35DropSsAtomId 0, addend := 0 },
    { offset := 0xec, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
    { offset := 0x128, kind := .call26,
      target := .sym "memcpy" false, addend := 0 }
  ]

theorem b35Win03e8Atom_ok :
    checkSubCodeAtom bug35MdpClosureAtom b35Win03e8Atom 0x03e8 = true := by
  rfl_kernel

@[expose] def b35Win05b8Atom : CodeAtom where
  id := { unit := "__b35_mdp", idx := 0x05b8 }
  align := 4
  bytes := ([
    0x3dc01e60#32, 0x3cca8261#32, 0xf9404268#32, 0x3ccb8262#32, 0xf9006bf4#32,
    0x3d800300#32, 0x3cc98260#32, 0xa90e5e79#32, 0xad010700#32, 0x3ccc8260#32,
    0xf9016e68#32, 0xf9017275#32, 0xad020302#32, 0x911e2278#32, 0x391e227f#32,
    0xf9416668#32, 0xf9416a69#32, 0x910ce271#32, 0xf941866a#32, 0x3dc0c660#32,
    0x91128a74#32, 0x9103210c#32, 0xf941926b#32, 0xf941826d#32, 0xf9019a6c#32,
    0xf9417e6c#32, 0xf941766e#32, 0xf9417a70#32, 0xf9416e6f#32, 0xf9417276#32,
    0xf9019669#32, 0xf901ee6a#32, 0x3d80fa60#32, 0xf901fa6b#32, 0xf901fe6c#32,
    0xf902026d#32, 0xf902066e#32, 0xf9020a70#32, 0xf9022268#32, 0xf9022669#32,
    0xf9022a6f#32, 0xf9022e76#32, 0xf9005ff1#32, 0x39128a7f#32, 0x3912867f#32,
    0x9102a100#32, 0xf9020e68#32, 0xf9021269#32, 0xf902166f#32, 0xf9021a76#32,
    0xf901ce6a#32, 0x3d80ea60#32, 0xf901da6b#32, 0xf901de6c#32, 0xf901e26d#32,
    0xf901e66e#32, 0xf901ea70#32, 0x3943c115#32, 0x94000000#32, 0xaa0003fa#32,
    0xaa0103f7#32, 0x910fc3e8#32, 0xaa1603e0#32, 0x2a1503e1#32, 0xaa1a03e2#32,
    0xaa1703e3#32, 0x94000000#32, 0xf941fbfc#32, 0xf90063f8#32, 0xb400027c#32,
    0xf941fff9#32, 0xd360ff88#32, 0xd28000c9#32, 0xf2f00009#32, 0xd360ff36#32,
    0x2a0803ea#32, 0x9100393b#32, 0xb4000517#32, 0xaa1a03e0#32, 0xaa1703e1#32,
    0x52800022#32, 0x53087f98#32, 0xaa0a03f5#32, 0x94000000#32, 0xaa1503ea#32,
    0xaa1f03f7#32, 0xaa1f03f5#32, 0x14000020#32, 0x394fe3e8#32, 0x36001608#32,
    0x910e03f5#32, 0xb40000b7#32, 0xaa1a03e0#32, 0xaa1703e1#32, 0x52800022#32,
    0x94000000#32, 0xf9421a60#32, 0xf8418c08#32, 0xb100051f#32, 0x54017640#32,
    0x910fc3e8#32, 0x94000000#32, 0x394fc3e8#32, 0xaa1403fa#32, 0x36001e48#32,
    0xf94203f9#32, 0xd28000c8#32, 0xb943fbfc#32, 0xf2f00008#32, 0xb943ffea#32,
    0xf9406bf4#32, 0xd360ff36#32, 0x9100391b#32, 0xaa1f03f7#32, 0xaa1f03f5#32,
    0x53087f98#32, 0x14000005#32, 0xaa1f03f5#32, 0x53087f98#32, 0xaa1403fa#32,
    0xf9406bf4#32, 0x52800028#32, 0xb1000f7f#32, 0x39000348#32, 0x54002980#32,
    0x53185f08#32, 0xf9405fe0#32, 0x2a0a03e9#32, 0x2a1603ea#32, 0xb3401f88#32,
    0xb3607d59#32, 0xaa098116#32, 0x94000000#32, 0xb1000b7f#32, 0x540000c1#32,
    0xf9419677#32, 0xf9419a6a#32, 0x910e03f8#32, 0xf94057eb#32, 0x14000005#32,
    0xa94aabeb#32, 0xb378deb7#32, 0x910e03f8#32, 0xd360fd68#32, 0x52800029#32,
    0xb1000b7f#32, 0xf9012a7b#32, 0x391e2269#32, 0xf9012e76#32, 0xf9013279#32,
    0xb9026a6b#32, 0xb9026e68#32, 0xf9013a77#32, 0xf9013e6a#32, 0x540005e1#32,
    0xf9005bea#32, 0x5280006a#32, 0x91096268#32, 0x390ef3ea#32, 0xa947266a#32,
    0x3dc00100#32, 0xb9401108#32, 0x910a626b#32, 0xf901efff#32, 0xf901dbe9#32,
    0x910ef3e9#32, 0x3d800160#32, 0xaa1303eb#32, 0xb902aa68#32, 0x910ec3e8#32,
    0xf901e3e9#32, 0xf9404269#32, 0xf901ebe8#32, 0xf84f8d68#32, 0xf901e7ea#32,
    0xa90a2bf7#32, 0x3941c14a#32, 0xb100051f#32, 0xf90047e9#32, 0x52800109#32,
    0xd1006168#32, 0xb900bbea#32, 0xf901f3e9#32, 0xa90623eb#32, 0xf901f7ff#32,
    0x540073c0#32, 0xf9006bf4#32, 0xf9408679#32, 0xb9424274#32, 0xb4002359#32,
    0xf9408275#32, 0x94000000#32, 0xaa1903e0#32, 0x52800021#32, 0x94000000#32,
    0xb4016fc0#32, 0xaa1503e1#32, 0xaa1903e2#32, 0xaa0003fa#32, 0x94000000#32,
    0x14000110#32
  ] : List (BitVec 32)).flatMap leBytes32
  relocs := [
    { offset := 0xe8, kind := .call26,
      target := .sym "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serialize" false, addend := 0 },
    { offset := 0x108, kind := .call26,
      target := .sym "_RNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord24promote_matching_session" false, addend := 0 },
    { offset := 0x14c, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
    { offset := 0x17c, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
    { offset := 0x194, kind := .call26,
      target := .sym "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState19remote_identity_key" false, addend := 0 },
    { offset := 0x210, kind := .call26,
      target := .atom bug35DropProcessPrekeyAtomId 0, addend := 0 },
    { offset := 0x2fc, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
    { offset := 0x308, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
    { offset := 0x31c, kind := .call26,
      target := .sym "memcpy" false, addend := 0 }
  ]

theorem b35Win05b8Atom_ok :
    checkSubCodeAtom bug35MdpClosureAtom b35Win05b8Atom 0x05b8 = true := by
  rfl_kernel

@[expose] def b35Win0a48Atom : CodeAtom where
  id := { unit := "__b35_mdp", idx := 0x0a48 }
  align := 4
  bytes := ([
    0x92800037#32, 0x14000ade#32
  ] : List (BitVec 32)).flatMap leBytes32
  relocs := []

theorem b35Win0a48Atom_ok :
    checkSubCodeAtom bug35MdpClosureAtom b35Win0a48Atom 0x0a48 = true := by
  rfl_kernel

@[expose] def b35Win0b20Atom : CodeAtom where
  id := { unit := "__b35_mdp", idx := 0x0b20 }
  align := 4
  bytes := ([
    0xb84722a8#32, 0x7947efe9#32, 0xf94207ea#32, 0x394fc7eb#32, 0x794823ec#32,
    0xf9406bf4#32, 0xb90933e8#32, 0xf94203e8#32, 0x79126be9#32, 0xf941ffe9#32,
    0xf90553ea#32, 0x791553ec#32, 0x3600040b#32, 0xb94933ea#32, 0x79526beb#32,
    0x910fc3e1#32, 0xf80762a9#32, 0xf94553e9#32, 0xb903f3ea#32, 0xf9420e6a#32,
    0xf807e2a8#32, 0x795553e8#32, 0x91032140#32, 0x7907ebeb#32, 0xf80862a9#32,
    0x79081fe8#32, 0x94000000#32, 0x36000220#32, 0xaa1f03f7#32, 0xaa1f03f5#32,
    0xaa1f03f9#32, 0x2a1f03f8#32, 0x5280005c#32, 0x9280003b#32, 0x17fffefd#32
  ] : List (BitVec 32)).flatMap leBytes32
  relocs := [
    { offset := 0x68, kind := .call26,
      target := .sym "_RNvXs6_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKeyNtNtCs2kXltWtc1W_4core3cmp9PartialEq2eq" false, addend := 0 }
  ]

theorem b35Win0b20Atom_ok :
    checkSubCodeAtom bug35MdpClosureAtom b35Win0b20Atom 0x0b20 = true := by
  rfl_kernel

@[expose] def b35Win0d18Atom : CodeAtom where
  id := { unit := "__b35_mdp", idx := 0x0d18 }
  align := 4
  bytes := ([
    0xf940927c#32, 0x910883fb#32, 0x912503f6#32, 0xb400019c#32, 0xf9408e75#32,
    0x94000000#32, 0xaa1c03e0#32, 0x52800021#32, 0x94000000#32, 0xb4014cc0#32,
    0xaa1503e1#32, 0xaa1c03e2#32, 0xf90063e0#32, 0x94000000#32, 0x14000003#32,
    0x52800028#32, 0xf90063e8#32, 0xf9409e77#32, 0xb4000197#32, 0xf9409a75#32,
    0x94000000#32, 0xaa1703e0#32, 0x52800021#32, 0x94000000#32, 0xb4014b40#32,
    0xaa1503e1#32, 0xaa1703e2#32, 0xf9001fe0#32, 0x94000000#32, 0x14000003#32,
    0x52800028#32, 0xf9001fe8#32, 0xf940c668#32, 0xb9424669#32, 0xb90093f4#32,
    0xf9003bf9#32, 0xb100051f#32, 0xb90047e9#32, 0xa9056bfc#32, 0x54000200#32,
    0x910fc3e0#32, 0x91062261#32, 0x94000000#32, 0x3cc98300#32, 0x3cca8301#32,
    0x3ccb8302#32, 0xf941fbe8#32, 0xad0106c0#32, 0x3ccc8300#32, 0x3cc78301#32,
    0xf9001be8#32, 0xad0202c2#32, 0x3cc88300#32, 0xad0002c1#32, 0x14000002#32,
    0xf9001be8#32, 0xf940aa7c#32, 0xf9406bf4#32, 0xf90027f7#32, 0xb40004bc#32,
    0x52800d08#32, 0xf940a679#32, 0x9b087f95#32, 0x94000000#32, 0xaa1503e0#32,
    0x52800101#32, 0x94000000#32, 0xb4014640#32, 0x52800d08#32, 0xaa0003f6#32,
    0xaa1f03f5#32, 0x9b087f97#32, 0xaa1c03f8#32, 0xaa1903e1#32, 0xeb1502ff#32,
    0x540002c0#32, 0x910fc3e0#32, 0xd1000718#32, 0x9101a039#32, 0x8b1502da#32,
    0x94000000#32, 0x910e03e8#32, 0x9101a2b5#32, 0xaa1903e1#32, 0xad450500#32,
    0x3dc03102#32, 0x3d801742#32, 0xad018740#32, 0xad440d01#32, 0x3dc01d00#32,
    0xf9422be8#32, 0xad000740#32, 0xf9003348#32, 0x3d800b43#32, 0xb5fffd98#32,
    0x14000002#32, 0x52800116#32, 0xf940fa68#32, 0xb100051f#32, 0x54000260#32,
    0xb9420a69#32, 0xb9420e68#32, 0xf941027a#32, 0x290423e9#32, 0xb9421a68#32,
    0xb9001fe8#32, 0xb400255a#32, 0xf940fe75#32, 0x94000000#32, 0xaa1a03e0#32,
    0x52800021#32, 0x94000000#32, 0xb4013f80#32, 0xaa1503e1#32, 0xaa1a03e2#32,
    0xf9000be0#32, 0x94000000#32, 0x14000121#32
  ] : List (BitVec 32)).flatMap leBytes32
  relocs := [
    { offset := 0x14, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
    { offset := 0x20, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
    { offset := 0x34, kind := .call26,
      target := .sym "memcpy" false, addend := 0 },
    { offset := 0x50, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
    { offset := 0x5c, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
    { offset := 0x70, kind := .call26,
      target := .sym "memcpy" false, addend := 0 },
    { offset := 0xa8, kind := .call26,
      target := .atom bug35ChainCloneAtomId 0, addend := 0 },
    { offset := 0xfc, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
    { offset := 0x108, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
    { offset := 0x140, kind := .call26,
      target := .atom bug35ChainCloneAtomId 0, addend := 0 },
    { offset := 0x1b0, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
    { offset := 0x1bc, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
    { offset := 0x1d0, kind := .call26,
      target := .sym "memcpy" false, addend := 0 }
  ]

theorem b35Win0d18Atom_ok :
    checkSubCodeAtom bug35MdpClosureAtom b35Win0d18Atom 0x0d18 = true := by
  rfl_kernel

@[expose] def b35Win1370Atom : CodeAtom where
  id := { unit := "__b35_mdp", idx := 0x1370 }
  align := 4
  bytes := ([
    0xf9410a68#32, 0xf90007e8#32, 0xf9411268#32, 0xb100051f#32, 0x54000200#32,
    0xf9411a79#32, 0xb9423a68#32, 0xb9001be8#32, 0xb40001d9#32, 0xf9411675#32,
    0x94000000#32, 0xaa1903e0#32, 0x52800021#32, 0x94000000#32, 0xb40118a0#32,
    0xaa1503e1#32, 0xaa1903e2#32, 0xf90003e0#32, 0x94000000#32, 0x14000005#32,
    0x92800019#32, 0x14000003#32, 0x52800028#32, 0xf90003e8#32, 0xf940b678#32,
    0xfd412668#32, 0xf90017fc#32, 0xb40001b8#32, 0xf940b275#32, 0x94000000#32,
    0xaa1803e0#32, 0x52800021#32, 0x94000000#32, 0xb4011820#32, 0xaa1503e1#32,
    0xaa1803e2#32, 0xaa0003f7#32, 0xaa1a03fc#32, 0x94000000#32, 0x14000003#32,
    0xaa1a03fc#32, 0x52800037#32, 0xf940c27a#32, 0xb40001ba#32, 0xf940be7b#32,
    0x94000000#32, 0xaa1a03e0#32, 0x52800021#32, 0x94000000#32, 0xb40114a0#32,
    0xaa1b03e1#32, 0xaa1a03e2#32, 0xaa0003f5#32, 0x94000000#32, 0x910883fb#32,
    0x14000002#32, 0x52800035#32, 0x912503e9#32, 0x912a83e8#32, 0xf9057bf6#32,
    0xad410520#32, 0xf90583f8#32, 0xf90587f7#32, 0xf9058bf8#32, 0x3c8b8100#32,
    0x3c8c8101#32, 0xad420520#32, 0xf9058ffa#32, 0xf90593f5#32, 0x3c8d8100#32,
    0x3c8e8101#32, 0xad400520#32, 0xf9402fe9#32, 0xf90597fa#32, 0xf905cffc#32,
    0x3c898100#32, 0x3c8a8101#32, 0xf9403be8#32, 0xf90557e9#32, 0xf94063e9#32,
    0xf90553e8#32, 0xf9055be8#32, 0xa944abe8#32, 0xf90563e9#32, 0xf9401fe9#32,
    0xf905d7fc#32, 0xf9056be8#32, 0xf9056fe9#32, 0xf90573e8#32, 0xa942a3e9#32,
    0xf9055fea#32, 0xf90567ea#32, 0xf9059be8#32, 0xf9400be8#32, 0xf90577e9#32,
    0xf9057fe9#32, 0xf905d3e8#32, 0x294423e9#32, 0xf905e7f9#32, 0xf905eff9#32,
    0xb90bb7e8#32, 0xf94007e8#32, 0xb90bb3e9#32, 0xb94093e9#32, 0xf905dfe8#32,
    0xb9401fe8#32, 0x7100013f#32, 0xb90bebe9#32, 0xb90bc3e8#32, 0xf94003e8#32,
    0xfd05fbe8#32, 0xf905ebe8#32, 0xb9401be8#32, 0xb90be3e8#32, 0x52800048#32,
    0x1a890108#32, 0xb94047e9#32, 0xb90befe9#32, 0xb940bbe9#32, 0x6b09011f#32,
    0x54000a81#32, 0xf941dbe2#32, 0x394ef3e5#32, 0x910a03e0#32, 0xf94047e3#32,
    0xf94057e4#32, 0x912a83e1#32, 0x2a1f03e6#32, 0x94000000#32, 0xf94143e8#32,
    0xf94067f9#32, 0xb100091f#32, 0x54008521#32, 0x90000008#32, 0x910e03fc#32,
    0xf9400108#32, 0xf1000d1f#32, 0x54000743#32
  ] : List (BitVec 32)).flatMap leBytes32
  relocs := [
    { offset := 0x28, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
    { offset := 0x34, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
    { offset := 0x48, kind := .call26,
      target := .sym "memcpy" false, addend := 0 },
    { offset := 0x74, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
    { offset := 0x80, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
    { offset := 0x98, kind := .call26,
      target := .sym "memcpy" false, addend := 0 },
    { offset := 0xb4, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
    { offset := 0xc0, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
    { offset := 0xd4, kind := .call26,
      target := .sym "memcpy" false, addend := 0 },
    { offset := 0x200, kind := .call26,
      target := .atom bug35TryDecryptAtomId 0, addend := 0 },
    { offset := 0x214, kind := .adrpHi21,
      target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 },
    { offset := 0x21c, kind := .ldst64Lo12,
      target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 }
  ]

theorem b35Win1370Atom_ok :
    checkSubCodeAtom bug35MdpClosureAtom b35Win1370Atom 0x1370 = true := by
  rfl_kernel

@[expose] def b35Win167cAtom : CodeAtom where
  id := { unit := "__b35_mdp", idx := 0x167c }
  align := 4
  bytes := ([
    0x910fc3e0#32, 0x912a83e1#32, 0x52802b02#32, 0x94000000#32, 0xf94037e0#32,
    0x910fc3e1#32, 0x94000000#32, 0x92800037#32, 0x14000786#32
  ] : List (BitVec 32)).flatMap leBytes32
  relocs := [
    { offset := 0xc, kind := .call26,
      target := .sym "memcpy" false, addend := 0 },
    { offset := 0x18, kind := .call26,
      target := .sym "_RNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord17set_session_state" false, addend := 0 }
  ]

theorem b35Win167cAtom_ok :
    checkSubCodeAtom bug35MdpClosureAtom b35Win167cAtom 0x167c = true := by
  rfl_kernel

@[expose] def b35Win34b4Atom : CodeAtom where
  id := { unit := "__b35_mdp", idx := 0x34b4 }
  align := 4
  bytes := ([
    0xf941f7f8#32, 0xf941f3f6#32, 0xb40000f8#32, 0xaa1603f5#32, 0xaa1503e0#32,
    0x94000000#32, 0xf1000718#32, 0x9100c2b5#32, 0x54ffff81#32, 0xf941efe8#32,
    0xb40000c8#32, 0x8b080508#32, 0xaa1603e0#32, 0x52800102#32, 0xd37ced01#32,
    0x94000000#32, 0x3cc6c360#32, 0xb9429fe8#32, 0xb1000aff#32, 0xb9428bf6#32,
    0x3d801360#32, 0xb90273e8#32, 0x540001e1#32, 0xb94273e8#32, 0x3dc01360#32,
    0x910a1269#32, 0xa949aa60#32, 0xb9028276#32, 0xb9029668#32, 0xf94053e1#32,
    0xf9405be2#32, 0x3d800120#32, 0xf9401548#32, 0xd63f0100#32, 0xf9016660#32,
    0xf9016a61#32, 0x17fff2c7#32
  ] : List (BitVec 32)).flatMap leBytes32
  relocs := [
    { offset := 0x14, kind := .call26,
      target := .atom bug35DropSpeAtomId 0, addend := 0 },
    { offset := 0x3c, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }
  ]

theorem b35Win34b4Atom_ok :
    checkSubCodeAtom bug35MdpClosureAtom b35Win34b4Atom 0x34b4 = true := by
  rfl_kernel

@[expose] def b35Win35c4Atom : CodeAtom where
  id := { unit := "__b35_mdp", idx := 0x35c4 }
  align := 4
  bytes := ([
    0xad4b0760#32, 0x52800028#32, 0xb943a3e9#32, 0xf9000297#32, 0xb9000a96#32,
    0x3c80c280#32, 0x3c81c281#32, 0xb9002e89#32, 0x390b0268#32, 0x913203ff#32,
    0xa9464ff4#32, 0xa94557f6#32, 0xa9445ff8#32, 0xa94367fa#32, 0xa9426ffc#32,
    0xa9417bfd#32, 0x6cc723e9#32, 0xd65f03c0#32
  ] : List (BitVec 32)).flatMap leBytes32
  relocs := []

theorem b35Win35c4Atom_ok :
    checkSubCodeAtom bug35MdpClosureAtom b35Win35c4Atom 0x35c4 = true := by
  rfl_kernel

end BugInjection.Proofs.Computational.NatTail.Bug35DecryptPrekeySubAtoms
