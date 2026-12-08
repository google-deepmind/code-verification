/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
public import GeneratedLean.BugInjectionMutantAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.AutoCliTransfer -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Common.RflKernel

/-!
# Literal Sub-Atom Windows & Outer Twin Remap for `Synthetic/Bug06` (`SynOpk.Bug06Atoms`)

Exports `bug06OuterAtom`, `bug06MdpAtom`, the 5-entry `PlRemap` (`bug06OuterRemap`) proving
`bug06OuterAtom` is a byte-identical twin of clean `handshakeDecryptPrekeyAtom`, and the 13
explicit literal sub-atom windows (`b06Win*Atom`) with `rfl_kernel` `checkSubCodeAtom` proofs
covering `Synthetic/Bug06`'s promoted-session trust-skipping path.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.SynOpk.Bug06Atoms

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64 (leBytes32)
open AtomSep.ObjLink (AtomId CodeAtom)
open LibsignalBinary.Proofs.Cli.AutoCliTransfer (PlRemap checkTwinCodeAtom)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (checkSubCodeAtom)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  handshakeDecryptPrekeyAtom messageDecryptPrekeyClosureAtom dropGlueProcessPrekeyImplAtom
)

abbrev bug06OuterAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekeyAtom

abbrev bug06MdpAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtom

abbrev bug06WakerVtId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_1AtomId

abbrev bug06TryDecryptId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtomId

abbrev bug06ChainCloneId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId

abbrev bug06DropSsId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId

abbrev bug06DropSpeId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId

abbrev bug06DropPpiId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvNtCsaH01afIOROt_18libsignal_protocol7session19process_prekey_impl0ECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId

abbrev cleanHsDropSsId : AtomId :=
  LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId

abbrev cleanHsWakerVtId : AtomId :=
  LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_1AtomId

@[expose] def bug06OuterRemap : PlRemap :=
  { atoms := [
      (handshakeDecryptPrekeyAtom.id, .atom bug06OuterAtom.id 0),
      (cleanHsWakerVtId, .atom bug06WakerVtId 0),
      (messageDecryptPrekeyClosureAtom.id, .atom bug06MdpAtom.id 0),
      (cleanHsDropSsId, .atom bug06DropSsId 0),
      (dropGlueProcessPrekeyImplAtom.id, .atom bug06DropPpiId 0)
    ] }

theorem bug06OuterAtom_twin_ok :
    checkTwinCodeAtom bug06OuterRemap bug06OuterAtom handshakeDecryptPrekeyAtom = true := by
  rfl_kernel

@[expose] def b06Win0000Atom : CodeAtom :=
  { id := { unit := "__syn_opk_b06", idx := 0x0000 }, align := 4
    bytes := [
      0x6db923e9#32, 0xa9017bfd#32, 0xa9026ffc#32, 0xa90367fa#32, 0xa9045ff8#32,
      0xa90557f6#32, 0xa9064ff4#32, 0x910043fd#32, 0xd13203ff#32, 0xf90003ff#32,
      0xaa0203f9#32, 0xaa0103f3#32, 0x394b0028#32, 0xaa0003fa#32, 0x910e03f8#32,
      0x910883fc#32, 0x7100111f#32, 0x5400024d#32, 0x7100191f#32, 0x5400030c#32,
      0x7100151f#32, 0x54000821#32, 0xf9416660#32, 0xf9416a61#32, 0xf9400c29#32,
      0x910fc3e8#32, 0xaa1903e1#32, 0xd63f0120#32, 0xf941fbf6#32, 0xb1000edf#32,
      0x54001001#32, 0x92800048#32, 0xf9000348#32, 0x528000a8#32, 0x14000dd4#32,
      0x7100091f#32, 0x912503fb#32, 0x540002ad#32, 0x71000d1f#32, 0x540007e1#32,
      0xf9416660#32, 0xf9416a61#32, 0x14000020#32, 0x71001d1f#32, 0x540006e1#32,
      0xf9416660#32, 0xf9416a61#32, 0xf9400c29#32, 0x910fc3e8#32, 0xaa1903e1#32,
      0xd63f0120#32, 0xf941fbf6#32, 0xb1000edf#32, 0x54001221#32, 0x92800048#32,
      0xf9000348#32, 0x528000e8#32, 0x14000dbd#32, 0x3501c568#32, 0xad400660#32,
      0x3dc01a63#32, 0xf9400661#32, 0xf9400e60#32, 0x3d803663#32, 0xad038660#32,
      0xad410a60#32, 0xad048a60#32, 0xad420a61#32, 0x9e660008#32, 0xad058a61#32,
      0xf9400d08#32, 0xd63f0100#32, 0xf9016660#32, 0xf9016a61#32, 0xf9400c29#32,
      0x910fc3e8#32, 0xaa1903e1#32, 0x910fc3f4#32, 0xd63f0120#32, 0xf941fbf7#32,
      0xb1000eff#32, 0x54000601#32, 0x92800048#32, 0xf9000348#32, 0x52800068#32,
      0x14000da1#32
    ].flatMap leBytes32
    relocs := [] }

theorem b06Win0000Atom_ok : checkSubCodeAtom bug06MdpAtom b06Win0000Atom 0x0000 = true := by
  rfl_kernel

@[expose] def b06Win0204Atom : CodeAtom :=
  { id := { unit := "__syn_opk_b06", idx := 0x0204 }, align := 4
    bytes := [
      0x3cc84300#32, 0x3cc94301#32, 0x9103a3e0#32, 0xb94427e8#32, 0xb94403f5#32,
      0x9100e281#32, 0xf941fff6#32, 0x52802702#32, 0xad000780#32, 0xb90243e8#32,
      0x94000000#32, 0xf9416a78#32, 0xf9416674#32, 0xf9400308#32, 0xb4000068#32,
      0xaa1403e0#32, 0xd63f0100#32, 0xf9400701#32, 0xb4000081#32, 0xf9400b02#32,
      0xaa1403e0#32, 0x94000000#32, 0xb1000aff#32, 0x54001441#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x28, kind := .call26,
        target := .sym "memcpy" false, addend := 0 },
      { offset := 0x54, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }
    ] }

theorem b06Win0204Atom_ok : checkSubCodeAtom bug06MdpAtom b06Win0204Atom 0x0204 = true := by
  rfl_kernel

@[expose] def b06Win0278Atom : CodeAtom :=
  { id := { unit := "__syn_opk_b06", idx := 0x0278 }, align := 4
    bytes := [
      0xf9416a77#32, 0x3cc7c300#32, 0x3cc8c301#32, 0xb9441fe9#32, 0xb943fbf5#32,
      0xf9416674#32, 0xf94002e8#32, 0xad050780#32, 0xb902e3e9#32, 0xb4000068#32,
      0xaa1403e0#32, 0xd63f0100#32, 0xf94006e1#32, 0xb4000081#32, 0xf9400ae2#32,
      0xaa1403e0#32, 0x94000000#32, 0xb1000adf#32, 0x54001661#32, 0xb9429a68#32,
      0x7100091f#32, 0x54000940#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x40, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }
    ] }

theorem b06Win0278Atom_ok : checkSubCodeAtom bug06MdpAtom b06Win0278Atom 0x0278 = true := by
  rfl_kernel

@[expose] def b06Win03f4Atom : CodeAtom :=
  { id := { unit := "__syn_opk_b06", idx := 0x03f4 }, align := 4
    bytes := [
      0xa948a260#32, 0x91038262#32, 0xf9403e61#32, 0xf9401108#32, 0xd63f0100#32,
      0xf9016660#32, 0xf9016a61#32, 0xf9400c29#32, 0x910fc3e8#32, 0xaa1903e1#32,
      0xd63f0120#32, 0xf941fbf6#32, 0xb1000edf#32, 0x540000a1#32, 0x92800048#32,
      0xf9000348#32, 0x52800108#32, 0x14000ce8#32, 0xf9416a77#32, 0x3cc7c300#32,
      0x3cc8c301#32, 0xb9441fe9#32, 0xb943fbf5#32, 0xf9416674#32, 0xf94002e8#32,
      0xad098780#32, 0xb90373e9#32, 0xb4000068#32, 0xaa1403e0#32, 0xd63f0100#32,
      0xf94006e1#32, 0xb4000081#32, 0xf9400ae2#32, 0xaa1403e0#32, 0x94000000#32,
      0xb1000adf#32, 0x54000501#32, 0xaa1303e0#32, 0xf84f8c08#32, 0x91063009#32,
      0xb9419c0a#32, 0x3dc00120#32, 0xb9418815#32, 0xb100051f#32, 0xb90393ea#32,
      0x3d800300#32, 0x54000040#32, 0x94000000#32, 0xa94eda74#32, 0xb4000476#32,
      0x91002297#32, 0x14000004#32, 0xf10006d6#32, 0x910062f7#32, 0x540003c0#32,
      0xf85f82e1#32, 0xb4ffff81#32, 0xf94002e0#32, 0x52800022#32, 0x94000000#32,
      0x17fffff8#32, 0xb10006ff#32, 0x91038274#32, 0x54000740#32, 0xad400780#32,
      0x9103d269#32, 0xb94243e8#32, 0x91046260#32, 0x9103a3e1#32, 0x52802702#32,
      0xb900f275#32, 0x3c8f4260#32, 0xb9011668#32, 0x3d800521#32, 0x94000000#32,
      0x14000033#32, 0x910d43e8#32, 0xad400500#32, 0xb9402108#32, 0xf9414261#32,
      0xb903a3e8#32, 0xad000700#32, 0xb5000461#32, 0x14000c85#32, 0xf9407268#32,
      0xb4001c68#32, 0x8b080508#32, 0xaa1403e0#32, 0x52800102#32, 0xd37df101#32,
      0x94000000#32, 0x92800036#32, 0x14000c95#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x88, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0xbc, kind := .call26,
        target := .atom bug06DropSsId 0, addend := 0 },
      { offset := 0xec, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x128, kind := .call26,
        target := .sym "memcpy" false, addend := 0 },
      { offset := 0x168, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }
    ] }

theorem b06Win03f4Atom_ok : checkSubCodeAtom bug06MdpAtom b06Win03f4Atom 0x03f4 = true := by
  rfl_kernel

@[expose] def b06Win05ecAtom : CodeAtom :=
  { id := { unit := "__syn_opk_b06", idx := 0x05ec }, align := 4
    bytes := [
      0x3dc01e60#32, 0x910b2269#32, 0x3cca8261#32, 0xf9404268#32, 0x3ccb8262#32,
      0x910e4278#32, 0x3d800120#32, 0x3cc98260#32, 0xa90e5a77#32, 0xad010520#32,
      0x3ccc8260#32, 0xf9016e68#32, 0xf9017274#32, 0xad020122#32, 0x390e427f#32,
      0xad578660#32, 0xf9416668#32, 0xf9419269#32, 0xf9019668#32, 0x9102a100#32,
      0xad1a8660#32, 0xad568a60#32, 0x3dc0c661#32, 0xf901c269#32, 0x91032109#32,
      0xf901c669#32, 0xad198a60#32, 0x3d80de61#32, 0x3943c116#32, 0x3d8037e2#32,
      0x94000000#32, 0x3dc037e0#32, 0xaa0003f4#32, 0xaa0103f5#32, 0x910fc3e8#32,
      0x2a1603e1#32, 0xaa1403e2#32, 0x9e660000#32, 0xaa1503e3#32, 0x94000000#32,
      0xf941fbf7#32, 0xb4000277#32, 0xd360fef6#32, 0xd28000c8#32, 0xf941fffb#32,
      0xf2f00008#32, 0x53087ef8#32, 0xf9005bf9#32, 0x2a1603ec#32, 0x9100390b#32,
      0xb4000315#32, 0xaa1403e0#32, 0xaa1503e1#32, 0x52800022#32, 0xaa0b03f4#32,
      0xaa0c03f6#32, 0x94000000#32, 0xaa1603ec#32, 0xaa1403eb#32, 0x14000467#32,
      0x394fe3e8#32, 0x360003a8#32, 0xf9005bf9#32, 0xb40000b5#32, 0xaa1403e0#32,
      0xaa1503e1#32, 0x52800022#32, 0x94000000#32, 0xf9419a6a#32, 0xf941c679#32,
      0x2a1f03f8#32, 0x52800057#32, 0x9280002b#32, 0x14000459#32, 0x14000458#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x78, kind := .call26,
        target := .sym "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serialize" false,
        addend := 0 },
      { offset := 0x9c, kind := .call26,
        target := .sym "_RNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord24promote_matching_session" false,
        addend := 0 },
      { offset := 0xe0, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x10c, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }
    ] }

theorem b06Win05ecAtom_ok : checkSubCodeAtom bug06MdpAtom b06Win05ecAtom 0x05ec = true := by
  rfl_kernel

@[expose] def b06Win08d4Atom : CodeAtom :=
  { id := { unit := "__syn_opk_b06", idx := 0x08d4 }, align := 4
    bytes := [0x92800036#32, 0x14000bb8#32, 0xf9403ffa#32].flatMap leBytes32
    relocs := [] }

theorem b06Win08d4Atom_ok : checkSubCodeAtom bug06MdpAtom b06Win08d4Atom 0x08d4 = true := by
  rfl_kernel

@[expose] def b06Win1874Atom : CodeAtom :=
  { id := { unit := "__syn_opk_b06", idx := 0x1874 }, align := 4
    bytes := [
      0x53185f08#32, 0xb9026a69#32, 0x52800029#32, 0xb100097f#32, 0xf9012a6b#32,
      0xb3401ee8#32, 0xf901327b#32, 0xb9026e75#32, 0xaa0c8108#32, 0xf9013a6a#32,
      0x390e4269#32, 0xf9012e68#32, 0xf9013e79#32, 0x54001361#32, 0xf90037ea#32,
      0x5280006a#32, 0x91096268#32, 0x390ef3ea#32, 0xa947266a#32, 0x3dc00100#32,
      0xb9401108#32, 0x910a626b#32, 0x910e03fb#32, 0xf901efff#32, 0xf901dbe9#32,
      0x910ef3e9#32, 0x3d800160#32, 0xaa1303eb#32, 0xb902aa68#32, 0x910ec3e8#32,
      0xf901e3e9#32, 0xf9404269#32, 0xf901ebe8#32, 0xf84f8d68#32, 0xf901e7ea#32,
      0xf9005fea#32, 0x3941c14a#32, 0xb100051f#32, 0xf9004fe9#32, 0x52800109#32,
      0xd1006168#32, 0xb900c3ea#32, 0xf901f3e9#32, 0xa905e7eb#32, 0xa9076be8#32,
      0xf901f7ff#32, 0x54003960#32, 0xf9408677#32, 0xb942427c#32, 0xb4001817#32,
      0xf9408274#32, 0x94000000#32, 0xaa1703e0#32, 0x52800021#32, 0x94000000#32,
      0xb40102e0#32, 0xaa1403e1#32, 0xaa1703e2#32, 0xf9006be0#32, 0x94000000#32,
      0xf9409275#32, 0xb4001715#32, 0xf9408e74#32, 0x94000000#32, 0xaa1503e0#32,
      0x52800021#32, 0x94000000#32, 0xb4010100#32, 0xaa1403e1#32, 0xaa1503e2#32,
      0xf90067e0#32, 0x94000000#32, 0xf9409e78#32, 0xb4001618#32, 0xf9409a74#32,
      0x94000000#32, 0xaa1803e0#32, 0x52800021#32, 0x94000000#32, 0xb4010040#32,
      0xaa1403e1#32, 0xaa1803e2#32, 0xf90027e0#32, 0x94000000#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0xcc, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
        addend := 0 },
      { offset := 0xd8, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0xec, kind := .call26,
        target := .sym "memcpy" false, addend := 0 },
      { offset := 0xfc, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
        addend := 0 },
      { offset := 0x108, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x11c, kind := .call26,
        target := .sym "memcpy" false, addend := 0 },
      { offset := 0x12c, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
        addend := 0 },
      { offset := 0x138, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x14c, kind := .call26,
        target := .sym "memcpy" false, addend := 0 }
    ] }

theorem b06Win1874Atom_ok : checkSubCodeAtom bug06MdpAtom b06Win1874Atom 0x1874 = true := by
  rfl_kernel

@[expose] def b06Win19c4Atom : CodeAtom :=
  { id := { unit := "__syn_opk_b06", idx := 0x19c4 }, align := 4
    bytes := [
      0xf940c668#32, 0xb9424669#32, 0xb100051f#32, 0xb90057e9#32, 0x54001500#32,
      0x910fc3e0#32, 0x91062261#32, 0x94000000#32, 0x3cc98360#32, 0x3cca8361#32,
      0x912503e8#32, 0x3ccb8362#32, 0xf941fbe9#32, 0xad010500#32, 0x3ccc8360#32,
      0x3cc78361#32, 0xf90023e9#32, 0xad020102#32, 0x3cc88360#32, 0xad000101#32,
      0xf940aa76#32, 0xb900a3fc#32, 0xf90043f5#32, 0xb4001356#32, 0xaa1703fc#32,
      0x52800d08#32, 0xf940a677#32, 0xf9001ff8#32, 0x9b087ed4#32, 0x94000000#32,
      0xaa1403e0#32, 0x52800101#32, 0x94000000#32, 0xb400fbe0#32, 0x52800d08#32,
      0xaa0003f9#32, 0xaa1f03f4#32, 0x9b087ed5#32, 0xaa1603fa#32, 0xaa1703e1#32,
      0xeb1402bf#32, 0x54000260#32, 0x910fc3e0#32, 0xd10006d6#32, 0x9101a037#32,
      0x8b140338#32, 0x94000000#32, 0xad450760#32, 0x9101a294#32, 0x3dc03362#32,
      0xf9422be8#32, 0xaa1703e1#32, 0xad018700#32, 0xad440f61#32, 0x3dc01f60#32,
      0x3d801702#32, 0xf9003308#32, 0xad000700#32, 0x3d800b03#32, 0xb5fffdb6#32,
      0xf9401ff8#32, 0xaa1c03f7#32, 0xaa1a03f6#32, 0xf940fa68#32, 0xb100051f#32,
      0x54000e80#32, 0xb9420a69#32, 0xb9420e68#32, 0xf941027b#32, 0x290523e9#32,
      0xb9421a68#32, 0xb90027e8#32, 0xb4000dfb#32, 0xf940fe74#32, 0x94000000#32,
      0xaa1b03e0#32, 0x52800021#32, 0x94000000#32, 0xb400f6a0#32, 0xaa1403e1#32,
      0xaa1b03e2#32, 0xf9000fe0#32, 0x94000000#32, 0x14000066#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x1c, kind := .call26,
        target := .atom bug06ChainCloneId 0, addend := 0 },
      { offset := 0x74, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
        addend := 0 },
      { offset := 0x80, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0xb8, kind := .call26,
        target := .atom bug06ChainCloneId 0, addend := 0 },
      { offset := 0x128, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
        addend := 0 },
      { offset := 0x134, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x148, kind := .call26,
        target := .sym "memcpy" false, addend := 0 }
    ] }

theorem b06Win19c4Atom_ok : checkSubCodeAtom bug06MdpAtom b06Win19c4Atom 0x19c4 = true := by
  rfl_kernel

@[expose] def b06Win1ca8Atom : CodeAtom :=
  { id := { unit := "__syn_opk_b06", idx := 0x1ca8 }, align := 4
    bytes := [
      0xf9410a68#32, 0xf9000be8#32, 0xf9411268#32, 0xf9001ff6#32, 0xb100051f#32,
      0x54000200#32, 0xf9411a76#32, 0xb9423a68#32, 0xb90023e8#32, 0xb40001d6#32,
      0xf9411674#32, 0x94000000#32, 0xaa1603e0#32, 0x52800021#32, 0x94000000#32,
      0xb400e7c0#32, 0xaa1403e1#32, 0xaa1603e2#32, 0xf90007e0#32, 0x94000000#32,
      0x14000005#32, 0x92800016#32, 0x14000003#32, 0x52800028#32, 0xf90007e8#32,
      0xf940b675#32, 0xfd412668#32, 0xaa1803fa#32, 0xb4000355#32, 0xf940b274#32,
      0x94000000#32, 0xaa1503e0#32, 0x52800021#32, 0x94000000#32, 0xb400e380#32,
      0xaa1403e1#32, 0xaa1503e2#32, 0xaa0003f8#32, 0xaa1703fc#32, 0x94000000#32,
      0xf940c277#32, 0xf9001bfb#32, 0xb4000237#32, 0xf940be7b#32, 0x94000000#32,
      0xaa1703e0#32, 0x52800021#32, 0x94000000#32, 0xb400e220#32, 0xaa1b03e1#32,
      0xaa1703e2#32, 0xaa0003f4#32, 0x94000000#32, 0x14000007#32, 0xaa1703fc#32,
      0x52800038#32, 0xf940c277#32, 0xf9001bfb#32, 0xb5fffe37#32, 0x52800034#32,
      0x912503fb#32, 0x912a83e8#32, 0xf90587f8#32, 0xad410760#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x2c, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
        addend := 0 },
      { offset := 0x38, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x4c, kind := .call26,
        target := .sym "memcpy" false, addend := 0 },
      { offset := 0x78, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
        addend := 0 },
      { offset := 0x84, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x9c, kind := .call26,
        target := .sym "memcpy" false, addend := 0 },
      { offset := 0xb0, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
        addend := 0 },
      { offset := 0xbc, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0xd0, kind := .call26,
        target := .sym "memcpy" false, addend := 0 }
    ] }

theorem b06Win1ca8Atom_ok : checkSubCodeAtom bug06MdpAtom b06Win1ca8Atom 0x1ca8 = true := by
  rfl_kernel

@[expose] def b06Win1d98Atom : CodeAtom :=
  { id := { unit := "__syn_opk_b06", idx := 0x1d98 }, align := 4
    bytes := [
      0x912503fb#32, 0x912a83e8#32, 0xf90587f8#32, 0xad410760#32, 0x910e03f8#32,
      0xf90553fc#32, 0xf9055bfc#32, 0x3c8b8100#32, 0x3c8c8101#32, 0xad420760#32,
      0xf9056bfa#32, 0xf90573fa#32, 0x3c8d8100#32, 0x3c8e8101#32, 0xad400760#32,
      0xf9057bf9#32, 0xf90583f5#32, 0x3c898100#32, 0x3c8a8101#32, 0xa94ca3e9#32,
      0xf9058bf5#32, 0xf9058ff7#32, 0xf90557e8#32, 0xf94043e8#32, 0xf90563e9#32,
      0xf9055fe8#32, 0xf90567e8#32, 0xf94027e8#32, 0xf90593f4#32, 0xf9056fe8#32,
      0xa943a3e9#32, 0xf90597f7#32, 0xf905e7f6#32, 0xf90577e9#32, 0xf9057fe9#32,
      0xf9400fe9#32, 0xf9059be8#32, 0xf9401be8#32, 0xf905d3e9#32, 0xf905cfe8#32,
      0xf905d7e8#32, 0x294523e9#32, 0xf905eff6#32, 0xfd05fbe8#32, 0xb90bb7e8#32,
      0xf9400be8#32, 0xb90bb3e9#32, 0xb940a3e9#32, 0xf905dfe8#32, 0xb94027e8#32,
      0x7100013f#32, 0xb90bebe9#32, 0xb90bc3e8#32, 0xf94007e8#32, 0xf905ebe8#32,
      0xb94023e8#32, 0xb90be3e8#32, 0x52800048#32, 0x1a890108#32, 0xb94057e9#32,
      0xb90befe9#32, 0xb940c3e9#32, 0x6b09011f#32, 0x54000aa1#32, 0xf941dbe2#32,
      0x394ef3e5#32, 0x910a03e0#32, 0xf9404fe3#32, 0xf9405fe4#32, 0x912a83e1#32,
      0x2a1f03e6#32, 0x94000000#32, 0xf94143e8#32, 0xf9403ffa#32, 0x910883fc#32,
      0xf9405bf9#32, 0xb100091f#32, 0x54008601#32, 0x90000008#32, 0xf9400108#32,
      0xf1000d1f#32, 0x54000743#32, 0x910fc3e8#32, 0x912a83e0#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x11c, kind := .call26,
        target := .atom bug06TryDecryptId 0, addend := 0 },
      { offset := 0x138, kind := .adrpHi21,
        target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 },
      { offset := 0x13c, kind := .ldst64Lo12,
        target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 }
    ] }

theorem b06Win1d98Atom_ok : checkSubCodeAtom bug06MdpAtom b06Win1d98Atom 0x1d98 = true := by
  rfl_kernel

@[expose] def b06Win1fc4Atom : CodeAtom :=
  { id := { unit := "__syn_opk_b06", idx := 0x1fc4 }, align := 4
    bytes := [
      0x910fc3e0#32, 0x912a83e1#32, 0x52802b02#32, 0x94000000#32, 0xf9403be0#32,
      0x910fc3e1#32, 0x94000000#32, 0x92800036#32, 0x140005b2#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0xc, kind := .call26,
        target := .sym "memcpy" false, addend := 0 },
      { offset := 0x18, kind := .call26,
        target := .sym "_RNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord17set_session_state" false,
        addend := 0 }
    ] }

theorem b06Win1fc4Atom_ok : checkSubCodeAtom bug06MdpAtom b06Win1fc4Atom 0x1fc4 = true := by
  rfl_kernel

@[expose] def b06Win36acAtom : CodeAtom :=
  { id := { unit := "__syn_opk_b06", idx := 0x36ac }, align := 4
    bytes := [
      0xf941f7f7#32, 0xf941f3f5#32, 0xb40000f7#32, 0xaa1503f4#32, 0xaa1403e0#32,
      0x94000000#32, 0xf10006f7#32, 0x9100c294#32, 0x54ffff81#32, 0xf941efe8#32,
      0xb40000c8#32, 0x8b080508#32, 0xaa1503e0#32, 0x52800102#32, 0xd37ced01#32,
      0x94000000#32, 0x3cc6c380#32, 0xb9429fe8#32, 0xb1000adf#32, 0xb9428bf5#32,
      0x3d801380#32, 0xb90273e8#32, 0x540001c1#32, 0xb94273e8#32, 0x3dc01380#32,
      0x910a1269#32, 0xa949aa60#32, 0xb9028275#32, 0xb9029668#32, 0xa94607e2#32,
      0x3d800120#32, 0xf9401548#32, 0xd63f0100#32, 0xf9016660#32, 0xf9016a61#32,
      0x17fff24a#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x14, kind := .call26,
        target := .atom bug06DropSpeId 0, addend := 0 },
      { offset := 0x3c, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }
    ] }

theorem b06Win36acAtom_ok : checkSubCodeAtom bug06MdpAtom b06Win36acAtom 0x36ac = true := by
  rfl_kernel

@[expose] def b06Win37b8Atom : CodeAtom :=
  { id := { unit := "__syn_opk_b06", idx := 0x37b8 }, align := 4
    bytes := [
      0xad4b0780#32, 0x52800028#32, 0xb943a3e9#32, 0xf9000356#32, 0xb9000b55#32,
      0x3c80c340#32, 0x3c81c341#32, 0xb9002f49#32, 0x390b0268#32, 0x913203ff#32,
      0xa9464ff4#32, 0xa94557f6#32, 0xa9445ff8#32, 0xa94367fa#32, 0xa9426ffc#32,
      0xa9417bfd#32, 0x6cc723e9#32, 0xd65f03c0#32
    ].flatMap leBytes32
    relocs := [] }

theorem b06Win37b8Atom_ok : checkSubCodeAtom bug06MdpAtom b06Win37b8Atom 0x37b8 = true := by
  rfl_kernel

end BugInjection.Proofs.Computational.SynOpk.Bug06Atoms
