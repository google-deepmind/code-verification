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
# Literal Sub-Atom Windows & Outer Twin Remap for `Synthetic/Bug07` (`SynOpk.Bug07Atoms`)

Exports `bug07OuterAtom`, `bug07MdpAtom`, the 5-entry `PlRemap` (`bug07OuterRemap`) proving
`bug07OuterAtom` is a byte-identical twin of clean `handshakeDecryptPrekeyAtom`, twin proofs for
`drop_glue<process_prekey_impl>`, `try_decrypt_from_record::{closure#0}`, and
`drop_glue<SignalProtocolError>`, and the 15 explicit literal sub-atom windows (`b07Win*Atom`)
with `rfl_kernel` `checkSubCodeAtom` proofs covering `Synthetic/Bug07`'s implicit-reject-MAC path.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.SynOpk.Bug07Atoms

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64 (leBytes32)
open AtomSep.ObjLink (AtomId CodeAtom ObjDataAtom)
open LibsignalBinary.Proofs.Cli.AutoCliTransfer (PlRemap checkTwinCodeAtom checkTwinDataAtom)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (checkSubCodeAtom)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  handshakeDecryptPrekeyAtom messageDecryptPrekeyClosureAtom dropGlueProcessPrekeyImplAtom
  tryDecryptFromRecordClosureAtom handshakeDropGlueSpeAtom handshakeDropGlueSpeJtAtom
)

abbrev bug07OuterAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekeyAtom

abbrev bug07MdpAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtom

abbrev bug07WakerVtId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_1AtomId

abbrev bug07TryDecryptId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtomId

abbrev bug07TryDecRecAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1pAtom

abbrev bug07TryDecRecId : AtomId := bug07TryDecRecAtom.id

abbrev bug07ChainCloneId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId

abbrev bug07DropSsId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId

abbrev bug07DropSpeAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom

abbrev bug07DropSpeId : AtomId := bug07DropSpeAtom.id

abbrev bug07DropSpeJtAtom : ObjDataAtom :=
  CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom

abbrev bug07DropPpiAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvNtCsaH01afIOROt_18libsignal_protocol7session19process_prekey_impl0ECsluRIhIFoUaA_23libsignal_cli_handshakeAtom

abbrev bug07DropPpiId : AtomId := bug07DropPpiAtom.id

abbrev bug07Lanon17Id : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_17AtomId

abbrev bug07Lanon20Atom : ObjDataAtom :=
  CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_20Atom

abbrev bug07Lanon20Id : AtomId := bug07Lanon20Atom.id

abbrev bug07Cst16Off40Atom : ObjDataAtom :=
  CryptoVerification.BugInjection.MutantAtoms.cst16_off40Atom

abbrev bug07Cst16Off40Id : AtomId := bug07Cst16Off40Atom.id

abbrev cleanHsDropSsId : AtomId :=
  LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId

abbrev cleanHsWakerVtId : AtomId :=
  LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_1AtomId

@[expose] def bug07OuterRemap : PlRemap :=
  { atoms := [
      (handshakeDecryptPrekeyAtom.id, .atom bug07OuterAtom.id 0),
      (cleanHsWakerVtId, .atom bug07WakerVtId 0),
      (messageDecryptPrekeyClosureAtom.id, .atom bug07MdpAtom.id 0),
      (cleanHsDropSsId, .atom bug07DropSsId 0),
      (dropGlueProcessPrekeyImplAtom.id, .atom bug07DropPpiId 0)
    ] }

theorem bug07OuterAtom_twin_ok :
    checkTwinCodeAtom bug07OuterRemap bug07OuterAtom handshakeDecryptPrekeyAtom = true := by
  rfl_kernel

@[expose] def bug07DropSpeRemap : PlRemap :=
  { atoms := [
      (handshakeDropGlueSpeAtom.id, .atom bug07DropSpeId 0),
      (handshakeDropGlueSpeJtAtom.id, .atom bug07DropSpeJtAtom.id 0)
    ] }

theorem bug07DropSpeAtom_twin_ok :
    checkTwinCodeAtom bug07DropSpeRemap bug07DropSpeAtom handshakeDropGlueSpeAtom = true := by
  rfl_kernel

theorem bug07DropSpeJtAtom_twin_ok :
    checkTwinDataAtom bug07DropSpeRemap bug07DropSpeJtAtom handshakeDropGlueSpeJtAtom = true := by
  rfl_kernel

@[expose] def b07Win0000Atom : CodeAtom :=
  { id := { unit := "__syn_opk_b07", idx := 0x0000 }, align := 4
    bytes := [
      0x6db923e9#32, 0xa9017bfd#32, 0xa9026ffc#32, 0xa90367fa#32, 0xa9045ff8#32,
      0xa90557f6#32, 0xa9064ff4#32, 0x910043fd#32, 0xd13143ff#32, 0xf90003ff#32,
      0xaa0203fc#32, 0xaa0103f3#32, 0x394b0028#32, 0x910d43fa#32, 0x910883fb#32,
      0xf90073e0#32, 0x7100111f#32, 0x5400010d#32, 0x7100191f#32, 0x540001ac#32,
      0x7100151f#32, 0x54000701#32, 0xf9416660#32, 0xf9416a61#32, 0x14000cb7#32,
      0x7100091f#32, 0x540002cd#32, 0x71000d1f#32, 0x54000841#32, 0xf9416660#32,
      0xf9416a61#32, 0x14000021#32, 0x71001d1f#32, 0x54000741#32, 0xf9416660#32,
      0xf9416a61#32, 0xf9400c29#32, 0x910f03e8#32, 0xaa1c03e1#32, 0xd63f0120#32,
      0xf941e3f6#32, 0xb1000edf#32, 0x54000c61#32, 0xf94073e9#32, 0x92800048#32,
      0xf9000128#32, 0x528000e8#32, 0x14000d50#32, 0x3501b4e8#32, 0xad400660#32,
      0x3dc01a63#32, 0xf9400661#32, 0xf9400e60#32, 0x3d803663#32, 0xad038660#32,
      0xad410a60#32, 0xad048a60#32, 0xad420a61#32, 0x9e660008#32, 0xad058a61#32,
      0xf9400d08#32, 0xd63f0100#32, 0xf9016660#32, 0xf9016a61#32, 0xf9400c29#32,
      0x910f03e8#32, 0xaa1c03e1#32, 0x910f03f5#32, 0xd63f0120#32, 0xf941e3f9#32,
      0xb1000f3f#32, 0x54000521#32
    ].flatMap leBytes32
    relocs := [] }

theorem b07Win0000Atom_ok : checkSubCodeAtom bug07MdpAtom b07Win0000Atom 0x0000 = true := by
  rfl_kernel

@[expose] def b07Win01c0Atom : CodeAtom :=
  { id := { unit := "__syn_opk_b07", idx := 0x01c0 }, align := 4
    bytes := [
      0x3cc84340#32, 0x3cc94341#32, 0x9103a3e0#32, 0xb943f7e8#32, 0xb943d3f7#32,
      0x9100e2a1#32, 0xf941e7f6#32, 0x52802702#32, 0xad000760#32, 0xb90243e8#32,
      0x94000000#32, 0xf9416a78#32, 0xf9416675#32, 0xf9400308#32, 0xb4000068#32,
      0xaa1503e0#32, 0xd63f0100#32, 0xf9400701#32, 0xb4000081#32, 0xf9400b02#32,
      0xaa1503e0#32, 0x94000000#32, 0xb1000b3f#32, 0x54000781#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x28, kind := .call26, target := .sym "memcpy" false, addend := 0 },
      { offset := 0x54, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }
    ] }

theorem b07Win01c0Atom_ok : checkSubCodeAtom bug07MdpAtom b07Win01c0Atom 0x01c0 = true := by
  rfl_kernel

@[expose] def b07Win030cAtom : CodeAtom :=
  { id := { unit := "__syn_opk_b07", idx := 0x030c }, align := 4
    bytes := [
      0xb100073f#32, 0x91038275#32, 0x54000280#32, 0xad400760#32, 0x9103d269#32,
      0xb94243e8#32, 0x91046260#32, 0x9103a3e1#32, 0x52802702#32, 0xb900f277#32,
      0x3c8f4260#32, 0xb9011668#32, 0x3d800521#32, 0x94000000#32, 0x1400000d#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x34, kind := .call26, target := .sym "memcpy" false, addend := 0 }
    ] }

theorem b07Win030cAtom_ok : checkSubCodeAtom bug07MdpAtom b07Win030cAtom 0x030c = true := by
  rfl_kernel

@[expose] def b07Win0378Atom : CodeAtom :=
  { id := { unit := "__syn_opk_b07", idx := 0x0378 }, align := 4
    bytes := [
      0x3dc01e60#32, 0x910b2269#32, 0x3cca8261#32, 0xf9404268#32, 0x3ccb8262#32,
      0xa90e5a79#32, 0x3d800120#32, 0x3cc98260#32, 0xf9016e68#32, 0xad010520#32,
      0x3ccc8260#32, 0xf9017275#32, 0x910e4275#32, 0xad020122#32, 0x390e427f#32,
      0xad568660#32, 0x52800023#32, 0xf9416668#32, 0xf9419269#32, 0xf9417660#32,
      0xad198660#32, 0xad578662#32, 0xf9019668#32, 0x91032102#32, 0x9e660001#32,
      0xf901c269#32, 0xad1a8662#32, 0x3dc0c661#32, 0x9e660048#32, 0xf901c662#32,
      0x3d80de61#32, 0xf9401908#32, 0xd63f0100#32, 0xf901ce60#32, 0xf901d261#32,
      0xf9400c29#32, 0x910f03e8#32, 0xaa1c03e1#32, 0xd63f0120#32, 0xf941e3f6#32,
      0xb1000edf#32, 0x54000061#32, 0x52800068#32, 0x140003ee#32, 0x910d43e8#32,
      0x7847d359#32, 0xf941d278#32, 0xb847911a#32, 0xb943dbe8#32, 0xf941ebe9#32,
      0xa90c57fc#32, 0x394f23f7#32, 0x394f3ffc#32, 0xf9006be8#32, 0xb943dfe8#32,
      0xf941f3f4#32, 0xf941f7fb#32, 0xf941ce75#32, 0xa90b27e8#32, 0xf9400308#32,
      0xb4000068#32, 0xaa1503e0#32, 0xd63f0100#32, 0xf9400701#32, 0xb4000081#32,
      0xf9400b02#32, 0xaa1503e0#32, 0x94000000#32, 0xb1000adf#32, 0x54000401#32,
      0x36000717#32, 0xf941b676#32, 0xf941ba78#32, 0x910e6271#32, 0xf941be68#32,
      0xf941c26a#32, 0x9113ca7b#32, 0xf941ae6b#32, 0xf941b26d#32, 0xf941a66f#32,
      0xf941aa70#32, 0xf9419669#32, 0xf9419a6c#32, 0xf9419e6e#32, 0xf941a277#32,
      0xf94063fc#32, 0xf9021676#32, 0xf9021a78#32, 0xf9021e68#32, 0xf902226a#32,
      0xf902266b#32, 0xf9022a6d#32, 0xf9022e6f#32, 0xf9023270#32, 0xf9024a69#32,
      0xf9024e6c#32, 0xf902526e#32, 0xf9025677#32, 0xf90053f1#32, 0x3913ca7f#32,
      0x1400003e#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x10c, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }
    ] }

theorem b07Win0378Atom_ok : checkSubCodeAtom bug07MdpAtom b07Win0378Atom 0x0378 = true := by
  rfl_kernel

@[expose] def b07Win0600Atom : CodeAtom :=
  { id := { unit := "__syn_opk_b07", idx := 0x0600 }, align := 4
    bytes := [
      0x3913c67f#32, 0x9102a120#32, 0xf9023669#32, 0xf9023a6c#32, 0xf9023e6e#32,
      0xf9024277#32, 0xf901fe68#32, 0xf902026a#32, 0xf902066b#32, 0xf9020a6d#32,
      0xf9020e6f#32, 0xf9021270#32, 0x3943c139#32, 0x94000000#32, 0xaa0003f5#32,
      0xaa0103fa#32, 0x910f03e8#32, 0xaa1703e0#32, 0x2a1903e1#32, 0xaa1503e2#32,
      0xaa1a03e3#32, 0x94000000#32, 0xf941e3f7#32, 0xf9005bfb#32, 0xb4000277#32,
      0xf941e7e8#32, 0xd360fef6#32, 0xaa0803fb#32, 0xd360fd18#32, 0xd28000c8#32,
      0xf2f00008#32, 0x9100390a#32, 0xb40000fa#32, 0xaa1503e0#32, 0xaa1a03e1#32,
      0x52800022#32, 0xaa0a03f5#32, 0x94000000#32, 0xaa1503ea#32, 0xaa1f03f9#32,
      0xaa1f03f5#32, 0x910d43fa#32, 0x14000346#32, 0x394f23e8#32, 0x36000788#32,
      0xb40000ba#32, 0xaa1503e0#32, 0xaa1a03e1#32, 0x52800022#32, 0x94000000#32,
      0xf9424260#32, 0xf8418c08#32, 0xb100051f#32, 0x54017f80#32, 0x910f03e8#32,
      0x94000000#32, 0x394f03e8#32, 0x910d43fa#32, 0x360037c8#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x34, kind := .call26,
        target := .sym "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serialize" false, addend := 0 },
      { offset := 0x54, kind := .call26,
        target := .sym "_RNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord24promote_matching_session" false, addend := 0 },
      { offset := 0x94, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0xc4, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0xdc, kind := .call26,
        target := .sym "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState19remote_identity_key" false, addend := 0 }
    ] }

theorem b07Win0600Atom_ok : checkSubCodeAtom bug07MdpAtom b07Win0600Atom 0x0600 = true := by
  rfl_kernel

@[expose] def b07Win0de0Atom : CodeAtom :=
  { id := { unit := "__syn_opk_b07", idx := 0x0de0 }, align := 4
    bytes := [
      0xb8472348#32, 0x79478fe9#32, 0xf941efea#32, 0x394f07eb#32, 0x7947c3ec#32,
      0xb90903e8#32, 0xf941ebe8#32, 0x79120be9#32, 0xf941e7e9#32, 0xf9053bea#32,
      0x7914f3ec#32, 0x3600148b#32, 0xb94903ea#32, 0x79520beb#32, 0x910f03e1#32,
      0xf8076349#32, 0xf9453be9#32, 0xb903c3ea#32, 0xf942366a#32, 0xf807e348#32,
      0x7954f3e8#32, 0x91032140#32, 0x79078beb#32, 0xf8086349#32, 0x7907bfe8#32,
      0x94000000#32, 0x360012a0#32, 0xaa1f03f9#32, 0xaa1f03f5#32, 0xaa1f03fb#32,
      0x52800057#32, 0x9280002a#32, 0x14000158#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x64, kind := .call26,
        target := .sym "_RNvXs6_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKeyNtNtCs2kXltWtc1W_4core3cmp9PartialEq2eq" false, addend := 0 }
    ] }

theorem b07Win0de0Atom_ok : checkSubCodeAtom bug07MdpAtom b07Win0de0Atom 0x0de0 = true := by
  rfl_kernel

@[expose] def b07Win13c0Atom : CodeAtom :=
  { id := { unit := "__syn_opk_b07", idx := 0x13c0 }, align := 4
    bytes := [
      0xf9405be9#32, 0x52800028#32, 0xb1000d5f#32, 0x39000128#32, 0x54000121#32,
      0xf94067f5#32, 0x52800088#32, 0xf94073e9#32, 0x390002a8#32, 0x92800048#32,
      0xf9000128#32, 0x52800088#32, 0x14000883#32, 0xb3607f1b#32, 0xf94053e0#32,
      0x2a1703e8#32, 0xaa168116#32, 0xaa1b03f8#32, 0xaa0a03fb#32, 0x94000000#32,
      0xd348fec8#32, 0xaa1b03ec#32, 0xb1000b7f#32, 0x540000c1#32, 0xf9419a79#32,
      0xf941c67b#32, 0x9129c3ea#32, 0xf9406beb#32, 0x14000006#32, 0xf9406beb#32,
      0xf9403ffb#32, 0xb378deb9#32, 0x9129c3ea#32, 0xd360fd6d#32, 0xb378dd17#32,
      0x52800028#32, 0xb100099f#32, 0xf9012a6c#32, 0x390e4268#32, 0xf9012e77#32,
      0xf9013278#32, 0xb9026a6b#32, 0xb9026e6d#32, 0xf9013a79#32, 0xf9013e7b#32,
      0x54000621#32, 0x5280006a#32, 0x91096268#32, 0x910a626b#32, 0x390e33ea#32,
      0xa947266a#32, 0x3dc00100#32, 0xb9401108#32, 0xf901d7ff#32, 0xf901dfff#32,
      0xf901c3e9#32, 0x910e33e9#32, 0x3d800160#32, 0xaa1303eb#32, 0xb902aa68#32,
      0x910e03e8#32, 0xf901cbe9#32, 0xf9404269#32, 0xf901d3e8#32, 0xf84f8d68#32,
      0xf901cfea#32, 0xf9005bea#32, 0x3941c14a#32, 0xb100051f#32, 0xf9004fe9#32,
      0x52800109#32, 0xd1006168#32, 0xb900bbea#32, 0xf901dbe9#32, 0xa90623eb#32,
      0xf90063fc#32, 0xa9076ff9#32, 0x54003860#32, 0xf9408676#32, 0xb9424268#32,
      0xb900d3e8#32, 0xf90067f6#32, 0xb4000a96#32, 0xf9408275#32, 0x94000000#32,
      0xaa1603e0#32, 0x52800021#32, 0x94000000#32, 0xb4011300#32, 0xaa1503e1#32,
      0xaa1603e2#32, 0xf90053e0#32, 0x94000000#32, 0x1400004b#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x4c, kind := .call26, target := .atom bug07DropPpiId 0, addend := 0 },
      { offset := 0x150, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
      { offset := 0x15c, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x170, kind := .call26, target := .sym "memcpy" false, addend := 0 }
    ] }

theorem b07Win13c0Atom_ok : checkSubCodeAtom bug07MdpAtom b07Win13c0Atom 0x13c0 = true := by
  rfl_kernel

@[expose] def b07Win1660Atom : CodeAtom :=
  { id := { unit := "__syn_opk_b07", idx := 0x1660 }, align := 4
    bytes := [
      0xf9409277#32, 0x912443f6#32, 0xb4000197#32, 0xf9408e75#32, 0x94000000#32,
      0xaa1703e0#32, 0x52800021#32, 0x94000000#32, 0xb4010860#32, 0xaa1503e1#32,
      0xaa1703e2#32, 0xf90043e0#32, 0x94000000#32, 0x14000003#32, 0x52800028#32,
      0xf90043e8#32, 0xf9409e78#32, 0xb4000198#32, 0xf9409a75#32, 0x94000000#32,
      0xaa1803e0#32, 0x52800021#32, 0x94000000#32, 0xb4010560#32, 0xaa1503e1#32,
      0xaa1803e2#32, 0xf9002be0#32, 0x94000000#32, 0x14000003#32, 0x52800028#32,
      0xf9002be8#32, 0xf940c668#32, 0xb9424669#32, 0xb100051f#32, 0xb9005fe9#32,
      0x54000200#32, 0x910f03e0#32, 0x91062261#32, 0x94000000#32, 0x3cc98340#32,
      0x3cca8341#32, 0x3ccb8342#32, 0xf941e3e8#32, 0xad0106c0#32, 0x3ccc8340#32,
      0x3cc78341#32, 0xf90027e8#32, 0xad0202c2#32, 0x3cc88340#32, 0xad0002c1#32,
      0x14000002#32, 0xf90027e8#32, 0xf940aa76#32, 0xf90023f6#32, 0xb4000536#32,
      0xaa1803fc#32, 0x52800d08#32, 0xf940a678#32, 0xf9001bf7#32, 0x9b087ed5#32,
      0x94000000#32, 0xaa1503e0#32, 0x52800101#32, 0x94000000#32, 0xb40101c0#32,
      0x52800d08#32, 0xaa1603f7#32, 0xaa0003f9#32, 0x9b087ed6#32, 0xaa1f03f5#32,
      0xaa1803e1#32, 0xeb1502df#32, 0x54000280#32, 0x910f03e0#32, 0xd10006f7#32,
      0x9101a038#32, 0x8b15033a#32, 0x94000000#32, 0x910d43e8#32, 0x9101a2b5#32,
      0xaa1803e1#32, 0xad450500#32, 0x3dc03102#32, 0x3d801742#32, 0xad018740#32,
      0xad440d01#32, 0x3dc01d00#32, 0xf94213e8#32, 0xad000740#32, 0xf9003348#32,
      0x3d800b43#32, 0xb5fffd97#32, 0xf9401bf7#32, 0xaa1c03f8#32, 0x14000002#32,
      0x52800119#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x10, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
      { offset := 0x1c, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x30, kind := .call26, target := .sym "memcpy" false, addend := 0 },
      { offset := 0x4c, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
      { offset := 0x58, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x6c, kind := .call26, target := .sym "memcpy" false, addend := 0 },
      { offset := 0x98, kind := .call26, target := .atom bug07ChainCloneId 0, addend := 0 },
      { offset := 0xf0, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
      { offset := 0xfc, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x134, kind := .call26, target := .atom bug07ChainCloneId 0, addend := 0 }
    ] }

theorem b07Win1660Atom_ok : checkSubCodeAtom bug07MdpAtom b07Win1660Atom 0x1660 = true := by
  rfl_kernel

@[expose] def b07Win17e0Atom : CodeAtom :=
  { id := { unit := "__syn_opk_b07", idx := 0x17e0 }, align := 4
    bytes := [
      0xf940fa68#32, 0xb100051f#32, 0x54000240#32, 0xf941027c#32, 0xb9420a76#32,
      0xb9420e74#32, 0xb9421a68#32, 0xb9002fe8#32, 0xb40001dc#32, 0xf940fe75#32,
      0x94000000#32, 0xaa1c03e0#32, 0x52800021#32, 0x94000000#32, 0xb400fc60#32,
      0xaa1503e1#32, 0xaa1c03e2#32, 0xf90013e0#32, 0x94000000#32, 0x14000005#32,
      0x9280001c#32, 0x14000005#32, 0x52800028#32, 0xf90013e8#32, 0xf9410a68#32,
      0xf9000fe8#32, 0xf9411268#32, 0xf9001ff8#32, 0xb100051f#32, 0x54000200#32,
      0xf9411a7a#32, 0xb9423a68#32, 0xb9002be8#32, 0xb40001da#32, 0xf9411675#32,
      0x94000000#32, 0xaa1a03e0#32, 0x52800021#32, 0x94000000#32, 0xb400f7c0#32,
      0xaa1503e1#32, 0xaa1a03e2#32, 0xf9000be0#32, 0x94000000#32, 0x14000005#32,
      0x9280001a#32, 0x14000003#32, 0x52800028#32, 0xf9000be8#32, 0xf940b678#32,
      0xfd412668#32, 0xf9001bfa#32, 0xb4000198#32, 0xf940b275#32, 0x94000000#32,
      0xaa1803e0#32, 0x52800021#32, 0x94000000#32, 0xb400f500#32, 0xaa1503e1#32,
      0xaa1803e2#32, 0xaa0003fb#32, 0x94000000#32, 0x14000002#32, 0x5280003b#32,
      0xf940c27a#32, 0xb400029a#32, 0xb9000ff6#32, 0x2a1403f6#32, 0xaa1c03f4#32,
      0xaa1703fc#32, 0xf940be77#32, 0x94000000#32, 0xaa1a03e0#32, 0x52800021#32,
      0x94000000#32, 0xb400f320#32, 0xaa1703e1#32, 0xaa1a03e2#32, 0xaa0003f5#32,
      0x94000000#32, 0xaa1c03f7#32, 0xaa1403fc#32, 0x2a1603f4#32, 0xb9400ff6#32,
      0x14000002#32, 0x52800035#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x28, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
      { offset := 0x34, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x48, kind := .call26, target := .sym "memcpy" false, addend := 0 },
      { offset := 0x8c, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
      { offset := 0x98, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0xac, kind := .call26, target := .sym "memcpy" false, addend := 0 },
      { offset := 0xd8, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
      { offset := 0xe4, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0xf8, kind := .call26, target := .sym "memcpy" false, addend := 0 },
      { offset := 0x120, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
      { offset := 0x12c, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x140, kind := .call26, target := .sym "memcpy" false, addend := 0 }
    ] }

theorem b07Win17e0Atom_ok : checkSubCodeAtom bug07MdpAtom b07Win17e0Atom 0x17e0 = true := by
  rfl_kernel

@[expose] def b07Win193cAtom : CodeAtom :=
  { id := { unit := "__syn_opk_b07", idx := 0x193c }, align := 4
    bytes := [
      0x912443e9#32, 0x9129c3e8#32, 0xf90547f7#32, 0xad410520#32, 0xf9054ff7#32,
      0xf90563f9#32, 0xf9056bf8#32, 0x3c8b8100#32, 0x3c8c8101#32, 0xad420520#32,
      0xf9056ffb#32, 0xf90573f8#32, 0x3c8d8100#32, 0x3c8e8101#32, 0xad400520#32,
      0xf94053e9#32, 0xf90577fa#32, 0xf9057bf5#32, 0x3c898100#32, 0x3c8a8101#32,
      0xf94067e8#32, 0xf9053fe9#32, 0xf9402be9#32, 0xf9053be8#32, 0xf90543e8#32,
      0xf94043e8#32, 0xf90557e9#32, 0xf9054be8#32, 0xa943a3ea#32, 0xf9057ffa#32,
      0xf905b7fc#32, 0xf9055fe8#32, 0xf90567e8#32, 0xf94027e8#32, 0xf90553ea#32,
      0xf90583e8#32, 0xa941a7e8#32, 0xf9055bea#32, 0xf905bffc#32, 0xf905c7e8#32,
      0xb9402fe8#32, 0xf905bbe9#32, 0xf9400be9#32, 0xb90b93e8#32, 0xf9401be8#32,
      0xf905d3e9#32, 0xb940d3e9#32, 0xf905cfe8#32, 0xf905d7e8#32, 0xb9402be8#32,
      0x7100013f#32, 0xb90bbbe9#32, 0xb90bb3e8#32, 0x52800048#32, 0x1a890108#32,
      0xb9405fe9#32, 0xb90b83f6#32, 0xb90b87f4#32, 0xb90bbfe9#32, 0xb940bbe9#32,
      0xfd05e3e8#32, 0x6b09011f#32, 0x54000ac1#32, 0xf941c3e2#32, 0x394e33e5#32,
      0x910983e0#32, 0xf9404fe3#32, 0xf9405be4#32, 0x9129c3e1#32, 0x2a1f03e6#32,
      0x94000000#32, 0xf94133e8#32, 0xf94063fc#32, 0x910883fb#32, 0xf9403bf9#32,
      0xb100091f#32, 0x54008521#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x118, kind := .call26, target := .atom bug07TryDecryptId 0, addend := 0 }
    ] }

theorem b07Win193cAtom_ok : checkSubCodeAtom bug07MdpAtom b07Win193cAtom 0x193c = true := by
  rfl_kernel

@[expose] def b07Win2b10Atom : CodeAtom :=
  { id := { unit := "__syn_opk_b07", idx := 0x2b10 }, align := 4
    bytes := [
      0xd28000c9#32, 0x910d43fa#32, 0xf2f00009#32, 0x91004537#32, 0xeb17011f#32,
      0x54003be0#32, 0xad420760#32, 0x912443e8#32, 0x3dc01b62#32, 0x90000001#32,
      0x91000021#32, 0x910e43e0#32, 0x9129c3e3#32, 0x912443e4#32, 0x528000e2#32,
      0xad000500#32, 0x3d800902#32, 0x94000000#32, 0xf941dff5#32, 0xf941d7e8#32,
      0xeb0802bf#32, 0x54000061#32, 0x910ea3e0#32, 0x94000000#32, 0x52800608#32,
      0xf941dbe1#32, 0x3dc01b62#32, 0x9b0806a9#32, 0xad420760#32, 0x394e33e8#32,
      0x910006a2#32, 0x7100091f#32, 0xad000520#32, 0x3d800922#32, 0xf901dfe2#32,
      0x54ff82e0#32, 0x71000d1f#32, 0x540059c1#32, 0x90000008#32, 0xf9400108#32,
      0xb4000568#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x24, kind := .adrpHi21, target := .atom bug07Lanon17Id 0, addend := 0 },
      { offset := 0x28, kind := .addLo12, target := .atom bug07Lanon17Id 0, addend := 0 },
      { offset := 0x44, kind := .call26, target := .atom bug07TryDecRecId 0, addend := 0 },
      { offset := 0x5c, kind := .call26,
        target := .sym "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorE8grow_oneBQ_" false, addend := 0 },
      { offset := 0x98, kind := .adrpHi21,
        target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 },
      { offset := 0x9c, kind := .ldst64Lo12,
        target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 }
    ] }

theorem b07Win2b10Atom_ok : checkSubCodeAtom bug07MdpAtom b07Win2b10Atom 0x2b10 = true := by
  rfl_kernel

@[expose] def b07Win2c5cAtom : CodeAtom :=
  { id := { unit := "__syn_opk_b07", idx := 0x2c5c }, align := 4
    bytes := [
      0x94000000#32, 0x52800220#32, 0x52800021#32, 0x94000000#32, 0xb4005a20#32,
      0x52800c89#32, 0x90000008#32, 0x91000108#32, 0x39004009#32, 0x52800229#32,
      0x3dc00100#32, 0x90000008#32, 0xf9013fe9#32, 0xd28000c9#32, 0x3dc00101#32,
      0x394e33e8#32, 0xf2f00009#32, 0x91004937#32, 0x3d800000#32, 0x3d801361#32,
      0xf9013be0#32, 0x390a03e8#32, 0x1400017b#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x0, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
      { offset := 0xc, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x18, kind := .adrpHi21, target := .atom bug07Lanon20Id 0, addend := 0 },
      { offset := 0x1c, kind := .addLo12, target := .atom bug07Lanon20Id 0, addend := 0 },
      { offset := 0x2c, kind := .adrpHi21, target := .atom bug07Cst16Off40Id 0, addend := 0 },
      { offset := 0x38, kind := .ldst128Lo12, target := .atom bug07Cst16Off40Id 0, addend := 0 }
    ] }

theorem b07Win2c5cAtom_ok : checkSubCodeAtom bug07MdpAtom b07Win2c5cAtom 0x2c5c = true := by
  rfl_kernel

@[expose] def b07Win32a0Atom : CodeAtom :=
  { id := { unit := "__syn_opk_b07", idx := 0x32a0 }, align := 4
    bytes := [
      0x9129c3e0#32, 0x94000000#32, 0xf941dff8#32, 0xf941dbf6#32, 0xb40000f8#32,
      0xaa1603f5#32, 0xaa1503e0#32, 0x94000000#32, 0xf1000718#32, 0x9100c2b5#32,
      0x54ffff81#32, 0xf941d7e8#32, 0xb40000c8#32, 0x8b080508#32, 0xaa1603e0#32,
      0x52800102#32, 0xd37ced01#32, 0x94000000#32, 0xb1000aff#32, 0x540000e1#32,
      0x3cc48360#32, 0xf9413fe9#32, 0x910a0268#32, 0x3d800100#32, 0xf9000909#32,
      0x14000007#32, 0x52800028#32, 0x910983e0#32, 0xf901427f#32, 0xf9014668#32,
      0xf9014a7f#32, 0x94000000#32, 0xa949a260#32, 0xaa1903e1#32, 0xf9403fe2#32,
      0xf9401508#32, 0xd63f0100#32, 0xf9016660#32, 0xf9016a61#32, 0xf9400c29#32,
      0x910f03e8#32, 0xaa1c03e1#32, 0xd63f0120#32, 0xf941e3f6#32, 0xb1000edf#32,
      0x540000c1#32, 0xf94073e9#32, 0x92800048#32, 0xf9000128#32, 0x528000a8#32,
      0x140000a5#32, 0xf9416a78#32, 0x3cc7c340#32, 0x3cc8c341#32, 0xb943efe9#32,
      0xb943cbf7#32, 0xf9416675#32, 0xf9400308#32, 0xad038760#32, 0xb902b3e9#32,
      0xb4000068#32, 0xaa1503e0#32, 0xd63f0100#32, 0xf9400701#32, 0xb4000081#32,
      0xf9400b02#32, 0xaa1503e0#32, 0x94000000#32, 0xb1000adf#32, 0x54001381#32,
      0xb9429a68#32, 0x7100091f#32, 0x54000380#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x4, kind := .call26, target := .atom bug07DropSsId 0, addend := 0 },
      { offset := 0x1c, kind := .call26, target := .atom bug07DropSpeId 0, addend := 0 },
      { offset := 0x44, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x7c, kind := .call26, target := .atom bug07DropSpeId 0, addend := 0 },
      { offset := 0x10c, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }
    ] }

theorem b07Win32a0Atom_ok : checkSubCodeAtom bug07MdpAtom b07Win32a0Atom 0x32a0 = true := by
  rfl_kernel

@[expose] def b07Win3430Atom : CodeAtom :=
  { id := { unit := "__syn_opk_b07", idx := 0x3430 }, align := 4
    bytes := [
      0xa948a260#32, 0x91038262#32, 0xf9403e61#32, 0xf9401108#32, 0xd63f0100#32,
      0xf9016660#32, 0xf9016a61#32, 0xf9400c29#32, 0x910f03e8#32, 0xaa1c03e1#32,
      0xd63f0120#32, 0xf941e3f6#32, 0xb1000edf#32, 0x540000c1#32, 0xf94073e9#32,
      0x92800048#32, 0xf9000128#32, 0x52800108#32, 0x14000061#32, 0xf9416a78#32,
      0x3cc7c340#32, 0x3cc8c341#32, 0xb943efe9#32, 0xb943cbf7#32, 0xf9416675#32,
      0xf9400308#32, 0xad080760#32, 0xb90343e9#32, 0xb4000068#32, 0xaa1503e0#32,
      0xd63f0100#32, 0xf9400701#32, 0xb4000081#32, 0xf9400b02#32, 0xaa1503e0#32,
      0x94000000#32, 0xb1000adf#32, 0x54000321#32, 0xaa1303e0#32, 0xf84f8c08#32,
      0x91063009#32, 0xb9419c0a#32, 0x3dc00120#32, 0xb9418817#32, 0xb100051f#32,
      0xb90363ea#32, 0x3d800340#32, 0x54000040#32, 0x94000000#32, 0xa94eda75#32,
      0xb4000616#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x8c, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0xc0, kind := .call26, target := .atom bug07DropSsId 0, addend := 0 }
    ] }

theorem b07Win3430Atom_ok : checkSubCodeAtom bug07MdpAtom b07Win3430Atom 0x3430 = true := by
  rfl_kernel

@[expose] def b07Win35b8Atom : CodeAtom :=
  { id := { unit := "__syn_opk_b07", idx := 0x35b8 }, align := 4
    bytes := [
      0xf9407268#32, 0xb40000c8#32, 0x8b080508#32, 0xaa1503e0#32, 0x52800102#32,
      0xd37df101#32, 0x94000000#32, 0x92800036#32, 0xad498760#32, 0x52800028#32,
      0xf94073ea#32, 0xb94373e9#32, 0xf9000156#32, 0xb9000957#32, 0x3c80c140#32,
      0x3c81c141#32, 0xb9002d49#32, 0x390b0268#32, 0x913143ff#32, 0xa9464ff4#32,
      0xa94557f6#32, 0xa9445ff8#32, 0xa94367fa#32, 0xa9426ffc#32, 0xa9417bfd#32,
      0x6cc723e9#32, 0xd65f03c0#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x18, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }
    ] }

theorem b07Win35b8Atom_ok : checkSubCodeAtom bug07MdpAtom b07Win35b8Atom 0x35b8 = true := by
  rfl_kernel

end BugInjection.Proofs.Computational.SynOpk.Bug07Atoms
