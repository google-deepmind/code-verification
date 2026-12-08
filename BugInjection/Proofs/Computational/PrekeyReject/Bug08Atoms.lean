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
# Literal Sub-Atom Windows & Outer Twin Remap for `Natural/Bug08` (`PrekeyReject.Bug08Atoms`)

Exports `bug08OuterAtom`, `bug08MdpAtom`, the 5-entry `PlRemap` (`bug08OuterRemap`) proving
`bug08OuterAtom` is a byte-identical twin of clean `handshakeDecryptPrekeyAtom`, the mutated
`.rodata` / `drop_glue` handles, and the 27 explicit literal sub-atom windows (`b08Win*Atom`)
with `rfl_kernel` `checkSubCodeAtom` proofs covering `Natural/Bug08`'s v3-accepting PQXDH path.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.PrekeyReject.Bug08Atoms

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64 (leBytes32)
open AtomSep.ObjLink (AtomId CodeAtom ObjDataAtom)
open LibsignalBinary.Proofs.Cli.AutoCliTransfer (PlRemap checkTwinCodeAtom)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (checkSubCodeAtom)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  handshakeDecryptPrekeyAtom messageDecryptPrekeyClosureAtom dropGlueProcessPrekeyImplAtom
)

abbrev bug08OuterAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekeyAtom

abbrev bug08MdpAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtom

abbrev bug08WakerVtId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_1AtomId

abbrev bug08TryDecryptId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtomId

abbrev bug08ChainCloneId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId

abbrev bug08DropSsId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId

abbrev bug08DropSpeAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom

abbrev bug08DropSpeId : AtomId := bug08DropSpeAtom.id

abbrev bug08DropSpeJtAtom : ObjDataAtom :=
  CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom

abbrev bug08DropPpiAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvNtCsaH01afIOROt_18libsignal_protocol7session19process_prekey_impl0ECsluRIhIFoUaA_23libsignal_cli_handshakeAtom

abbrev bug08DropPpiId : AtomId := bug08DropPpiAtom.id

abbrev bug08Cst16Off20Atom : ObjDataAtom :=
  CryptoVerification.BugInjection.MutantAtoms.cst16_off20Atom

abbrev bug08Cst16Off30Atom : ObjDataAtom :=
  CryptoVerification.BugInjection.MutantAtoms.cst16_off30Atom

abbrev bug08Lanon89Atom : ObjDataAtom :=
  CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_89Atom

abbrev cleanHsDropSsId : AtomId :=
  LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId

abbrev cleanHsWakerVtId : AtomId :=
  LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_1AtomId

@[expose] def bug08OuterRemap : PlRemap :=
  { atoms := [
      (handshakeDecryptPrekeyAtom.id, .atom bug08OuterAtom.id 0),
      (cleanHsWakerVtId, .atom bug08WakerVtId 0),
      (messageDecryptPrekeyClosureAtom.id, .atom bug08MdpAtom.id 0),
      (cleanHsDropSsId, .atom bug08DropSsId 0),
      (dropGlueProcessPrekeyImplAtom.id, .atom bug08DropPpiId 0)
    ] }

theorem bug08OuterAtom_twin_ok :
    checkTwinCodeAtom bug08OuterRemap bug08OuterAtom handshakeDecryptPrekeyAtom = true := by
  rfl_kernel

@[expose] def b08Win0000Atom : CodeAtom :=
  { id := { unit := "__prekey_reject_b08", idx := 0x0000 }, align := 4
    bytes := [
      0x6db923e9#32, 0xa9017bfd#32, 0xa9026ffc#32, 0xa90367fa#32, 0xa9045ff8#32,
      0xa90557f6#32, 0xa9064ff4#32, 0x910043fd#32, 0xd13203ff#32, 0xf90003ff#32,
      0xaa0203fc#32, 0xaa0103f3#32, 0x394b0028#32, 0xaa0003f4#32, 0x910e03fa#32,
      0x910883fb#32, 0x7100111f#32, 0x5400024d#32, 0x7100191f#32, 0x5400030c#32,
      0x7100151f#32, 0x54000821#32, 0xf9416660#32, 0xf9416a61#32, 0xf9400c29#32,
      0x910fc3e8#32, 0xaa1c03e1#32, 0xd63f0120#32, 0xf941fbf7#32, 0xb1000eff#32,
      0x540011c1#32, 0x92800048#32, 0xf9000288#32, 0x528000a8#32, 0x14000d55#32,
      0x7100091f#32, 0x910b2278#32, 0x540002ad#32, 0x71000d1f#32, 0x540007e1#32,
      0xf9416660#32, 0xf9416a61#32, 0x14000020#32, 0x71001d1f#32, 0x540006e1#32,
      0xf9416660#32, 0xf9416a61#32, 0xf9400c29#32, 0x910fc3e8#32, 0xaa1c03e1#32,
      0xd63f0120#32, 0xf941fbf7#32, 0xb1000eff#32, 0x54000c41#32, 0x92800048#32,
      0xf9000288#32, 0x528000e8#32, 0x14000d3e#32, 0x3501b1a8#32, 0xad400660#32,
      0x3dc01a63#32, 0xf9400661#32, 0xf9400e60#32, 0x3d803663#32, 0xad038660#32,
      0xad410a60#32, 0xad048a60#32, 0xad420a61#32, 0x9e660008#32, 0xad058a61#32,
      0xf9400d08#32, 0xd63f0100#32, 0xf9016660#32, 0xf9016a61#32, 0xf9400c29#32,
      0x910fc3e8#32, 0xaa1c03e1#32, 0x910fc3f5#32, 0xd63f0120#32, 0xf941fbf9#32,
      0xb1000f3f#32, 0x54000521#32, 0x92800048#32, 0xf9000288#32, 0x52800068#32,
      0x14000d22#32
    ].flatMap leBytes32
    relocs := [] }

theorem b08Win0000Atom_ok : checkSubCodeAtom bug08MdpAtom b08Win0000Atom 0x0000 = true := by
  rfl_kernel

@[expose] def b08Win0160Atom : CodeAtom :=
  { id := { unit := "__prekey_reject_b08", idx := 0x0160 }, align := 4
    bytes := [
      0xf9400c29#32, 0x910fc3e8#32, 0xaa1c03e1#32, 0xd63f0120#32, 0xf941fbf7#32,
      0xb1000eff#32, 0x54000ec1#32
    ].flatMap leBytes32
    relocs := [] }

theorem b08Win0160Atom_ok : checkSubCodeAtom bug08MdpAtom b08Win0160Atom 0x0160 = true := by
  rfl_kernel

@[expose] def b08Win01e8Atom : CodeAtom :=
  { id := { unit := "__prekey_reject_b08", idx := 0x01e8 }, align := 4
    bytes := [
      0x3cc84340#32, 0x3cc94341#32, 0x9103a3e0#32, 0xb94427e8#32, 0xb94403f6#32,
      0x9100e2a1#32, 0xf941fff7#32, 0x52802702#32, 0xad000760#32, 0xb90243e8#32,
      0x94000000#32, 0xf9416a78#32, 0xf9416675#32, 0xf9400308#32, 0xb4000068#32,
      0xaa1503e0#32, 0xd63f0100#32, 0xf9400701#32, 0xb4000081#32, 0xf9400b02#32,
      0xaa1503e0#32, 0x94000000#32, 0xb1000b3f#32, 0x54001381#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x28, kind := .call26,
        target := .sym "memcpy" false,
        addend := 0 },
      { offset := 0x54, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
        addend := 0 }
    ] }

theorem b08Win01e8Atom_ok : checkSubCodeAtom bug08MdpAtom b08Win01e8Atom 0x01e8 = true := by
  rfl_kernel

@[expose] def b08Win02b0Atom : CodeAtom :=
  { id := { unit := "__prekey_reject_b08", idx := 0x02b0 }, align := 4
    bytes := [
      0xf9416a78#32, 0x3cc7c340#32, 0x3cc8c341#32, 0xb9441fe9#32, 0xb943fbf6#32,
      0xf9416675#32, 0xf9400308#32, 0xad050760#32, 0xb902e3e9#32, 0xb4000068#32,
      0xaa1503e0#32, 0xd63f0100#32, 0xf9400701#32, 0xb4000081#32, 0xf9400b02#32,
      0xaa1503e0#32, 0x94000000#32, 0xb1000aff#32, 0x54001201#32, 0xb9429a68#32,
      0x7100091f#32, 0x540005e0#32, 0x910a6268#32, 0x910ab269#32, 0x3dc00100#32,
      0xb9401108#32, 0x3d800120#32, 0xb942b669#32, 0xb902be68#32, 0x360003c9#32,
      0xa94ca260#32, 0xf9403a69#32, 0xb942ba61#32, 0xb942be62#32, 0x9102a123#32,
      0xf9401508#32, 0xd63f0100#32, 0xf9016660#32, 0xf9016a61#32, 0x17ffff85#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x40, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
        addend := 0 }
    ] }

theorem b08Win02b0Atom_ok : checkSubCodeAtom bug08MdpAtom b08Win02b0Atom 0x02b0 = true := by
  rfl_kernel

@[expose] def b08Win0350Atom : CodeAtom :=
  { id := { unit := "__prekey_reject_b08", idx := 0x0350 }, align := 4
    bytes := [
      0xf9416a78#32, 0x3cc7c340#32, 0x3cc8c341#32, 0xb9441fe9#32, 0xb943fbf6#32,
      0xf9416675#32, 0xf9400308#32, 0xad068760#32, 0xb90313e9#32, 0xb4000068#32,
      0xaa1503e0#32, 0xd63f0100#32, 0xf9400701#32, 0xb4000081#32, 0xf9400b02#32,
      0xaa1503e0#32, 0x94000000#32, 0xb1000aff#32, 0x54000d41#32, 0xb942ae68#32,
      0x36000108#32, 0xa94aa260#32, 0xb942b261#32, 0xf9401508#32, 0xd63f0100#32,
      0xf9016660#32, 0xf9016a61#32, 0x17ffff40#32, 0xa948a260#32, 0x91038262#32,
      0xf9403e61#32, 0xf9401108#32, 0xd63f0100#32, 0xf9016660#32, 0xf9016a61#32,
      0xf9400c29#32, 0x910fc3e8#32, 0xaa1c03e1#32, 0xd63f0120#32, 0xf941fbf7#32,
      0xb1000eff#32, 0x540000a1#32, 0x92800048#32, 0xf9000288#32, 0x52800108#32,
      0x14000c76#32, 0xf9416a78#32, 0x3cc7c340#32, 0x3cc8c341#32, 0xb9441fe9#32,
      0xb943fbf6#32, 0xf9416675#32, 0xf9400308#32, 0xad098760#32, 0xb90373e9#32,
      0xb4000068#32, 0xaa1503e0#32, 0xd63f0100#32, 0xf9400701#32, 0xb4000081#32,
      0xf9400b02#32, 0xaa1503e0#32, 0x94000000#32, 0xb1000aff#32, 0x54000501#32,
      0xaa1303e0#32, 0xf84f8c08#32, 0x91063009#32, 0xb9419c0a#32, 0x3dc00120#32,
      0xb9418816#32, 0xb100051f#32, 0xb90393ea#32, 0x3d800340#32, 0x54000040#32,
      0x94000000#32, 0xa94ede75#32, 0xb40003b7#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x40, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
        addend := 0 },
      { offset := 0xf8, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
        addend := 0 },
      { offset := 0x12c, kind := .call26,
        target := .atom CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId 0,
        addend := 0 }
    ] }

theorem b08Win0350Atom_ok : checkSubCodeAtom bug08MdpAtom b08Win0350Atom 0x0350 = true := by
  rfl_kernel

@[expose] def b08Win04b4Atom : CodeAtom :=
  { id := { unit := "__prekey_reject_b08", idx := 0x04b4 }, align := 4
    bytes := [
      0xb100073f#32, 0x91038275#32, 0x54000580#32
    ].flatMap leBytes32
    relocs := [] }

theorem b08Win04b4Atom_ok : checkSubCodeAtom bug08MdpAtom b08Win04b4Atom 0x04b4 = true := by
  rfl_kernel

@[expose] def b08Win04f8Atom : CodeAtom :=
  { id := { unit := "__prekey_reject_b08", idx := 0x04f8 }, align := 4
    bytes := [
      0xf9407268#32, 0xb4001388#32
    ].flatMap leBytes32
    relocs := [] }

theorem b08Win04f8Atom_ok : checkSubCodeAtom bug08MdpAtom b08Win04f8Atom 0x04f8 = true := by
  rfl_kernel

@[expose] def b08Win056cAtom : CodeAtom :=
  { id := { unit := "__prekey_reject_b08", idx := 0x056c }, align := 4
    bytes := [
      0x90000008#32, 0xaa1f03f9#32, 0x52800117#32, 0x3dc00100#32, 0x3d803e60#32,
      0x3dc01e60#32, 0x910b2269#32, 0x3cca8261#32, 0xf9404268#32, 0x3ccb8262#32,
      0xa90e5e79#32, 0x3d800120#32, 0x3cc98260#32, 0xf9016e68#32, 0xad010520#32,
      0x3ccc8260#32, 0xf9017275#32, 0x910e4275#32, 0xad020122#32, 0x390e427f#32,
      0xad568660#32, 0x52800023#32, 0xf9416668#32, 0xf9419269#32, 0xf9417660#32,
      0xad198660#32, 0xad578662#32, 0xf9019668#32, 0x91032102#32, 0x9e660001#32,
      0xf901c269#32, 0xad1a8662#32, 0x3dc0c661#32, 0x9e660048#32, 0xf901c662#32,
      0x3d80de61#32, 0xf9401908#32, 0xd63f0100#32, 0xf901ce60#32, 0xf901d261#32,
      0xf9400c29#32, 0x910fc3e8#32, 0xaa1c03e1#32, 0xd63f0120#32, 0xf941fbf6#32,
      0xb1000edf#32, 0x54000061#32, 0x52800068#32, 0x140003fb#32, 0x910e03e8#32,
      0x7847d359#32, 0xf941d278#32, 0xb847911a#32, 0xb9440be8#32, 0xa90bf3f5#32,
      0xa90ca3f4#32, 0x394fe3f7#32, 0x394ffffc#32, 0xb9440fe8#32, 0xf94203f4#32,
      0xf9420bfb#32, 0xf9420fe9#32, 0xf941ce75#32, 0xa90aa7e8#32, 0xf9400308#32,
      0xb4000068#32, 0xaa1503e0#32, 0xd63f0100#32, 0xf9400701#32, 0xb4000081#32,
      0xf9400b02#32, 0xaa1503e0#32, 0x94000000#32, 0xb1000adf#32, 0x54000401#32,
      0x360006f7#32, 0xa94c53fc#32, 0x910e627b#32, 0xf941b676#32, 0xf941ba78#32,
      0x9113ca71#32, 0xf941be68#32, 0xf941c26a#32, 0xf941ae6b#32, 0xf941b26d#32,
      0xf941a66f#32, 0xf941aa70#32, 0xf9419669#32, 0xf9419a6c#32, 0xf9419e6e#32,
      0xf941a277#32, 0xf9021676#32, 0xf9021a78#32, 0xf9021e68#32, 0xf902226a#32,
      0xf902266b#32, 0xf9022a6d#32, 0xf9022e6f#32, 0xf9023270#32, 0xf9024a69#32,
      0xf9024e6c#32, 0xf902526e#32, 0xf9025677#32, 0xf90057f1#32, 0x3913ca7f#32,
      0x1400003c#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x0, kind := .adrpHi21,
        target := .atom CryptoVerification.BugInjection.MutantAtoms.cst16_off20AtomId 0,
        addend := 0 },
      { offset := 0xc, kind := .ldst128Lo12,
        target := .atom CryptoVerification.BugInjection.MutantAtoms.cst16_off20AtomId 0,
        addend := 0 },
      { offset := 0x120, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
        addend := 0 }
    ] }

theorem b08Win056cAtom_ok : checkSubCodeAtom bug08MdpAtom b08Win056cAtom 0x056c = true := by
  rfl_kernel

@[expose] def b08Win0748Atom : CodeAtom :=
  { id := { unit := "__prekey_reject_b08", idx := 0x0748 }, align := 4
    bytes := [
      0xf9400c29#32, 0x910fc3e8#32, 0xaa1c03e1#32, 0xd63f0120#32, 0x394fc3f6#32,
      0x71000adf#32, 0x54001641#32, 0x528000c8#32, 0x140001e8#32, 0x92800037#32,
      0x14000b93#32
    ].flatMap leBytes32
    relocs := [] }

theorem b08Win0748Atom_ok : checkSubCodeAtom bug08MdpAtom b08Win0748Atom 0x0748 = true := by
  rfl_kernel

@[expose] def b08Win0800Atom : CodeAtom :=
  { id := { unit := "__prekey_reject_b08", idx := 0x0800 }, align := 4
    bytes := [
      0x3913c67f#32, 0x9102a120#32, 0xf9023669#32, 0xf9023a6c#32, 0xf9023e6e#32,
      0xf9024277#32, 0xf901fe68#32, 0xf902026a#32, 0xf902066b#32, 0xf9020a6d#32,
      0xf9020e6f#32, 0xf9021270#32, 0x3943c139#32, 0x94000000#32, 0xaa0003f5#32,
      0xaa0103fa#32, 0x910fc3e8#32, 0xaa1703e0#32, 0x2a1903e1#32, 0xaa1503e2#32,
      0xaa1a03e3#32, 0x94000000#32, 0xf941fbf7#32, 0xf9004bfb#32, 0xb40002f7#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x34, kind := .call26,
        target := .sym "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serialize" false,
        addend := 0 },
      { offset := 0x54, kind := .call26,
        target := .sym "_RNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord24promote_matching_session" false,
        addend := 0 }
    ] }

theorem b08Win0800Atom_ok : checkSubCodeAtom bug08MdpAtom b08Win0800Atom 0x0800 = true := by
  rfl_kernel

@[expose] def b08Win08bcAtom : CodeAtom :=
  { id := { unit := "__prekey_reject_b08", idx := 0x08bc }, align := 4
    bytes := [
      0x394fe3e8#32, 0x360007c8#32
    ].flatMap leBytes32
    relocs := [] }

theorem b08Win08bcAtom_ok : checkSubCodeAtom bug08MdpAtom b08Win08bcAtom 0x08bc = true := by
  rfl_kernel

@[expose] def b08Win0934Atom : CodeAtom :=
  { id := { unit := "__prekey_reject_b08", idx := 0x0934 }, align := 4
    bytes := [
      0xf9400c29#32, 0x910fc3e8#32, 0xaa1c03e1#32, 0xaa1c03f4#32, 0xd63f0120#32,
      0xf941fbfc#32, 0xb1000b9f#32, 0x54001361#32
    ].flatMap leBytes32
    relocs := [] }

theorem b08Win0934Atom_ok : checkSubCodeAtom bug08MdpAtom b08Win0934Atom 0x0934 = true := by
  rfl_kernel

@[expose] def b08Win0994Atom : CodeAtom :=
  { id := { unit := "__prekey_reject_b08", idx := 0x0994 }, align := 4
    bytes := [
      0xf9400c29#32, 0x910fc3e8#32, 0xaa1c03e1#32, 0xd63f0120#32, 0xf941fbe8#32,
      0xb1000d1f#32, 0x540008c1#32, 0x528000e8#32, 0x14000155#32, 0xf94057f9#32,
      0xb40000ba#32, 0xaa1503e0#32, 0xaa1a03e1#32, 0x52800022#32, 0x94000000#32,
      0xf9423668#32, 0x3943c109#32, 0x71000d3f#32, 0x54002722#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x38, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
        addend := 0 }
    ] }

theorem b08Win0994Atom_ok : checkSubCodeAtom bug08MdpAtom b08Win0994Atom 0x0994 = true := by
  rfl_kernel

@[expose] def b08Win0a28Atom : CodeAtom :=
  { id := { unit := "__prekey_reject_b08", idx := 0x0a28 }, align := 4
    bytes := [
      0xb8471348#32, 0xb943f7e9#32, 0xf94217ea#32, 0xf90057f9#32, 0xf9428279#32,
      0xf94203f7#32, 0xb903dbe8#32, 0x3950c3e8#32, 0xb805b349#32, 0xf941ffe9#32,
      0x381783a8#32, 0xf94207e8#32, 0xf9003be9#32, 0xf94213e9#32, 0xa908efe8#32,
      0xf9420be8#32, 0xf9420ffb#32, 0xf81703aa#32, 0xf9006be8#32, 0xf9400328#32,
      0xa90b57e9#32, 0xf9427e75#32, 0xb4000068#32, 0xaa1503e0#32, 0xd63f0100#32,
      0xf9400721#32, 0xb4000081#32, 0xf9400b22#32, 0xaa1503e0#32, 0x94000000#32,
      0x36002f96#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x74, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
        addend := 0 }
    ] }

theorem b08Win0a28Atom_ok : checkSubCodeAtom bug08MdpAtom b08Win0a28Atom 0x0a28 = true := by
  rfl_kernel

@[expose] def b08Win0ac4Atom : CodeAtom :=
  { id := { unit := "__prekey_reject_b08", idx := 0x0ac4 }, align := 4
    bytes := [
      0xf9003be8#32, 0xf94203e8#32, 0xf943ca78#32, 0xf9420fe9#32, 0xb943fbf7#32,
      0xb943fff6#32, 0xa908efe8#32, 0xf94207e8#32, 0xf9420bfb#32, 0xa90b57e9#32,
      0xf943c675#32, 0xf9006be8#32, 0xf9400308#32, 0xb4000068#32, 0xaa1503e0#32,
      0xd63f0100#32, 0xf9400701#32, 0xb4000081#32, 0xf9400b02#32, 0xaa1503e0#32,
      0x94000000#32, 0xf9403be8#32, 0xb100091f#32, 0x54003cc1#32, 0xf9432a68#32,
      0x910fc3e0#32, 0x9113e261#32, 0x52802b02#32, 0xb9015517#32, 0xf9423668#32,
      0xf9424275#32, 0xb940e908#32, 0xb9064a68#32, 0x94000000#32, 0x910fc3e1#32,
      0xaa1503e0#32, 0x94000000#32, 0xf9423668#32, 0xf9439261#32, 0xf9404909#32,
      0xb940ed15#32, 0xb940a118#32, 0x294f5917#32, 0xf100013f#32, 0x1a9f07e8#32,
      0xf90047e8#32, 0xb4000081#32, 0xf9438e60#32, 0x52800022#32, 0x94000000#32,
      0xf9439a61#32, 0xf9006bf5#32, 0xb4000081#32, 0xf9439660#32, 0x52800022#32,
      0x94000000#32, 0xf94047ea#32, 0xaa1f03fb#32, 0xaa1f03f5#32, 0x3913c67f#32,
      0x9280002b#32, 0x14000292#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x50, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
        addend := 0 },
      { offset := 0x84, kind := .call26,
        target := .sym "memcpy" false,
        addend := 0 },
      { offset := 0x90, kind := .call26,
        target := .sym "_RNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord13promote_state" false,
        addend := 0 },
      { offset := 0xc4, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
        addend := 0 },
      { offset := 0xdc, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
        addend := 0 }
    ] }

theorem b08Win0ac4Atom_ok : checkSubCodeAtom bug08MdpAtom b08Win0ac4Atom 0x0ac4 = true := by
  rfl_kernel

@[expose] def b08Win0bbcAtom : CodeAtom :=
  { id := { unit := "__prekey_reject_b08", idx := 0x0bbc }, align := 4
    bytes := [
      0xf94207e8#32, 0xf9428278#32, 0xf94213e9#32, 0xf941fff7#32, 0xf94203f6#32,
      0xa908efe8#32, 0xf9420be8#32, 0xf9420ffb#32, 0xa90b57e9#32, 0xf94217e9#32,
      0xf9427e75#32, 0xf9006be8#32, 0xf9400308#32, 0xf9003be9#32, 0xb4000068#32,
      0xaa1503e0#32, 0xd63f0100#32, 0xf9400701#32, 0xb4000081#32, 0xf9400b02#32,
      0xaa1503e0#32, 0x94000000#32, 0xb100079f#32, 0x54003880#32, 0xf9406be2#32,
      0x912a83e8#32, 0xaa1703e0#32, 0xaa1603e1#32, 0xaa1b03e3#32, 0xf90057f9#32,
      0x94000000#32, 0xf94553f9#32, 0xf94557f6#32, 0xf9455be9#32, 0xf9455ff5#32,
      0xf94563fb#32, 0xb1000b3f#32, 0x54003fa1#32, 0x52800028#32, 0xf901ee76#32,
      0x3913c668#32, 0xf901f269#32, 0xf901f675#32, 0xf901fa7b#32, 0xb40000bc#32,
      0xaa1703e0#32, 0xaa1c03e1#32, 0x52800022#32, 0x94000000#32, 0xa948efe1#32,
      0x910b2278#32, 0xf9406be0#32, 0xf94057f9#32, 0xb4000061#32, 0x52800022#32,
      0x94000000#32, 0xf9405be1#32, 0xaa1403fc#32, 0xb4000081#32, 0xf9403be0#32,
      0x52800022#32, 0x94000000#32, 0xf9423675#32, 0xf8490eb6#32, 0x94000000#32,
      0x528002a0#32, 0x52800021#32, 0x94000000#32, 0xf94067f4#32, 0xb4015560#32,
      0x90000008#32, 0x91000108#32, 0x52800069#32, 0x3dc00100#32, 0xf840d108#32,
      0x391043e9#32, 0x90000009#32, 0xaa0003ea#32, 0xf90203e0#32, 0x3d800000#32,
      0x3dc00120#32, 0xf800d008#32, 0x528002a8#32, 0xf90207e8#32, 0x3d801f40#32,
      0xb4013a76#32, 0x910fc3e0#32, 0x94000000#32, 0xf9423668#32, 0xf9024675#32,
      0x9000000a#32, 0x294f5509#32, 0xf9400148#32, 0x7100053f#32, 0x54014681#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x54, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
        addend := 0 },
      { offset := 0x78, kind := .call26,
        target := .sym "_RNvXs6_NtNtCsaH01afIOROt_18libsignal_protocol5state13signed_prekeyNtNtB9_3kem7KeyPairNtB5_12KeyPairSerde23from_public_and_private" false,
        addend := 0 },
      { offset := 0xc0, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
        addend := 0 },
      { offset := 0xdc, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
        addend := 0 },
      { offset := 0xf4, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
        addend := 0 },
      { offset := 0x100, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
        addend := 0 },
      { offset := 0x10c, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false,
        addend := 0 },
      { offset := 0x118, kind := .adrpHi21,
        target := .atom CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_89AtomId 0,
        addend := 0 },
      { offset := 0x11c, kind := .addLo12,
        target := .atom CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_89AtomId 0,
        addend := 0 },
      { offset := 0x130, kind := .adrpHi21,
        target := .atom CryptoVerification.BugInjection.MutantAtoms.cst16_off30AtomId 0,
        addend := 0 },
      { offset := 0x140, kind := .ldst128Lo12,
        target := .atom CryptoVerification.BugInjection.MutantAtoms.cst16_off30AtomId 0,
        addend := 0 },
      { offset := 0x15c, kind := .call26,
        target := .atom CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId 0,
        addend := 0 },
      { offset := 0x168, kind := .adrpHi21,
        target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false,
        addend := 0 },
      { offset := 0x170, kind := .ldst64Lo12,
        target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false,
        addend := 0 }
    ] }

theorem b08Win0bbcAtom_ok : checkSubCodeAtom bug08MdpAtom b08Win0bbcAtom 0x0bbc = true := by
  rfl_kernel

@[expose] def b08Win0ec0Atom : CodeAtom :=
  { id := { unit := "__prekey_reject_b08", idx := 0x0ec0 }, align := 4
    bytes := [
      0xb940ed01#32, 0xf9400f08#32, 0xaa1603e0#32, 0xd63f0100#32, 0xf9405ff5#32,
      0xf9027e60#32, 0x910e03fa#32, 0xf9028261#32, 0xf9400c29#32, 0x910fc3e8#32,
      0xaa1c03e1#32, 0xaa1c03f9#32, 0xd63f0120#32, 0xf941fbfc#32, 0xb1000b9f#32,
      0x540000a1#32, 0xf94057f9#32, 0x52800068#32, 0x39000328#32, 0x140001c2#32,
      0xf94207e8#32, 0xf9428278#32, 0xf94213e9#32, 0xf941fff6#32, 0xf94203f7#32,
      0xa908efe8#32, 0xf9420be8#32, 0xf9420ffb#32, 0xa90b57e9#32, 0xf94217e9#32,
      0xf9427e75#32, 0xf9006be8#32, 0xf9400308#32, 0xf90037e9#32, 0xb4000068#32,
      0xaa1503e0#32, 0xd63f0100#32, 0xf9400701#32, 0xb4000081#32, 0xf9400b02#32,
      0xaa1503e0#32, 0x94000000#32, 0xb100079f#32, 0x54001ce0#32, 0xf9406be2#32,
      0x912a83e8#32, 0xaa1603e0#32, 0xaa1703e1#32, 0xaa1b03e3#32, 0x94000000#32,
      0x396a83e8#32, 0x7100051f#32, 0x54001d61#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0xa4, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
        addend := 0 },
      { offset := 0xc4, kind := .call26,
        target := .sym "_RNvXs5_NtNtCsaH01afIOROt_18libsignal_protocol5state13signed_prekeyNtNtCsam87zzszM7h_14libsignal_core5curve7KeyPairNtB5_12KeyPairSerde23from_public_and_private" false,
        addend := 0 }
    ] }

theorem b08Win0ec0Atom_ok : checkSubCodeAtom bug08MdpAtom b08Win0ec0Atom 0x0ec0 = true := by
  rfl_kernel

@[expose] def b08Win1090Atom : CodeAtom :=
  { id := { unit := "__prekey_reject_b08", idx := 0x1090 }, align := 4
    bytes := [
      0xb943dbe8#32, 0xf9403bea#32, 0x91135f09#32, 0xf94047eb#32, 0xf9405bec#32,
      0x912a83f6#32, 0xb9079a68#32, 0x91137f08#32, 0xf9423e61#32, 0xf900012a#32,
      0xb845b349#32, 0x911e626a#32, 0xf9000117#32, 0x91139f08#32, 0x912503f7#32,
      0xf900010b#32, 0xf9406beb#32, 0x9113df08#32, 0xb8003149#32, 0x9113bf09#32,
      0xf9423a63#32, 0xf900012b#32, 0x9113ff09#32, 0x385783ab#32, 0xf900011b#32,
      0xf85703a8#32, 0xf9404bf8#32, 0xad400540#32, 0x911e6260#32, 0xf900012c#32,
      0x911f3e69#32, 0xf9424675#32, 0x391f5e6b#32, 0xf9000128#32, 0x3953c268#32,
      0xf9423669#32, 0xad0006e0#32, 0xad410940#32, 0x91032122#32, 0xf90067f4#32,
      0xad010ae0#32, 0xad410301#32, 0xad400f02#32, 0x3910c3e8#32, 0x910f6268#32,
      0x3913c67f#32, 0xad0102c1#32, 0x3dc13260#32, 0x3dc13661#32, 0xad000ec2#32,
      0x3dc12e62#32, 0xad040740#32, 0x3dc13a60#32, 0x3d801f42#32, 0x3ccc8122#32,
      0x3d802b40#32, 0xad400500#32, 0xad0f8740#32, 0x3ccd8120#32, 0x3cca8121#32,
      0xad198342#32, 0x3ccb8122#32, 0x3d811f41#32, 0x3d812342#32, 0x94000000#32,
      0xad4006e0#32, 0x91196268#32, 0x911a6269#32, 0x3dc02b43#32, 0x391e0660#32,
      0x91196260#32, 0xaa1803e1#32, 0xf9039e75#32, 0xad000500#32, 0xad410ae0#32,
      0x3d81de63#32, 0xad010900#32, 0xad4006c0#32, 0x3950c3e8#32, 0xad000520#32,
      0xad4102c2#32, 0x391e0268#32, 0x911c6268#32, 0xad010122#32, 0xad440740#32,
      0x3dc01f42#32, 0x3d81d660#32, 0x3d81da61#32, 0xad4f8740#32, 0x3d81d262#32,
      0xad000500#32, 0xad598740#32, 0x911b6268#32, 0xad000500#32, 0x3dc12340#32,
      0x3dc11f41#32, 0x911be268#32, 0xad000101#32, 0x910fc3e8#32, 0x94000000#32,
      0xf941fbf5#32, 0xf941fff6#32, 0xf94203f7#32, 0xf94207f4#32, 0xf9420bf8#32,
      0xf9420ffb#32, 0xb10006bf#32, 0xf94213f9#32, 0x540018c0#32, 0x910fc3e8#32,
      0x912a83e0#32, 0x52802402#32, 0x9100e101#32, 0x94000000#32, 0x9114c260#32,
      0x912a83e1#32, 0x52802402#32, 0xf9027e75#32, 0xf9028276#32, 0xf9028677#32,
      0xf9028a74#32, 0xf9028e78#32, 0xf902927b#32, 0xf9029679#32, 0x94000000#32,
      0xf9421268#32, 0x9113e269#32, 0xf9420e60#32, 0xf9032a69#32, 0xf9401108#32,
      0xd63f0100#32, 0xf9405ff5#32, 0xf94057f9#32, 0xf9404bfb#32, 0xf94067f4#32,
      0xf903c660#32, 0xf903ca61#32, 0x17fffdb8#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x100, kind := .call26,
        target := .sym "_RNvMNtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB2_11IdentityKey15is_same_account" false,
        addend := 0 },
      { offset := 0x18c, kind := .call26,
        target := .sym "_RNvNtCsaH01afIOROt_18libsignal_protocol7ratchet22initialize_bob_session" false,
        addend := 0 },
      { offset := 0x1c4, kind := .call26,
        target := .sym "memcpy" false,
        addend := 0 },
      { offset := 0x1f0, kind := .call26,
        target := .sym "memcpy" false,
        addend := 0 }
    ] }

theorem b08Win1090Atom_ok : checkSubCodeAtom bug08MdpAtom b08Win1090Atom 0x1090 = true := by
  rfl_kernel

@[expose] def b08Win133cAtom : CodeAtom :=
  { id := { unit := "__prekey_reject_b08", idx := 0x133c }, align := 4
    bytes := [
      0xb94aa7e8#32, 0x912a83ec#32, 0x912503ed#32, 0xb8401189#32, 0xf9456fea#32,
      0xf9404bfb#32, 0xb80031a8#32, 0x396b83e8#32, 0xf94563eb#32, 0xb90943e9#32,
      0x2a0903e9#32, 0x3cc08180#32, 0x390fe3e8#32, 0xb84031a8#32, 0x3cc28181#32,
      0x910b226c#32, 0xf901fbea#32, 0xf9455fea#32, 0xb9000369#32, 0x910f3e69#32,
      0xf9405ff5#32, 0xb8003368#32, 0xf80e718a#32, 0xf941fbe8#32, 0x394fe3ea#32,
      0x3c8d7180#32, 0xf80ef18b#32, 0x3c8f7181#32, 0xf9000128#32, 0x390f5e6a#32,
      0xb40000bc#32, 0xaa1603e0#32, 0xaa1c03e1#32, 0x52800022#32, 0x94000000#32,
      0xf94047e1#32, 0xb4000081#32, 0xf9406be0#32, 0x52800022#32, 0x94000000#32,
      0xf9405be1#32, 0xaa1903fc#32, 0xf90067f4#32, 0xb4000081#32, 0xf94037e0#32,
      0x52800022#32, 0x94000000#32, 0xf9423668#32, 0xf94057f9#32, 0xf9404909#32,
      0xb40100a9#32, 0xf9420269#32, 0xb940a101#32, 0xf941fe60#32, 0xf9400d28#32,
      0xd63f0100#32, 0xf9027e60#32, 0xf9028261#32, 0x17fffd44#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x88, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
        addend := 0 },
      { offset := 0x9c, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
        addend := 0 },
      { offset := 0xb8, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
        addend := 0 }
    ] }

theorem b08Win133cAtom_ok : checkSubCodeAtom bug08MdpAtom b08Win133cAtom 0x133c = true := by
  rfl_kernel

@[expose] def b08Win1600Atom : CodeAtom :=
  { id := { unit := "__prekey_reject_b08", idx := 0x1600 }, align := 4
    bytes := [
      0x52800028#32, 0xb1000d7f#32, 0x39000328#32, 0x54000101#32, 0xf9405ff5#32,
      0x52800088#32, 0x390002a8#32, 0x92800048#32, 0xf9000288#32, 0x52800088#32,
      0x140007ed#32, 0x2a1803e9#32, 0xf9404be0#32, 0x2a1703e8#32, 0xb3607d2a#32,
      0xaa1403f9#32, 0xaa168118#32, 0xaa0b03f6#32, 0xaa0a03f4#32, 0x94000000#32,
      0xb1000adf#32, 0x540000e1#32, 0xf941c668#32, 0xf9419a7b#32, 0xf9406bea#32,
      0xf9005be8#32, 0xd348ff08#32, 0x14000005#32, 0xf9406bea#32, 0xb378debb#32,
      0xd348ff08#32, 0xd360fd4c#32, 0xb378dd17#32, 0x52800028#32, 0xb1000adf#32,
      0x390e4268#32, 0xf9405be8#32, 0xf9012a76#32, 0xf9012e77#32, 0xf9013274#32,
      0xb9026a6a#32, 0xb9026e6c#32, 0xf9013a7b#32, 0xf9013e68#32, 0x54000621#32,
      0x5280006a#32, 0x91096268#32, 0x910a626b#32, 0x390ef3ea#32, 0xa947266a#32,
      0x3dc00100#32, 0xb9401108#32, 0xaa1903f4#32, 0xf901efff#32, 0xf901dbe9#32,
      0x910ef3e9#32, 0x3d800160#32, 0xaa1303eb#32, 0xb902aa68#32, 0x910ec3e8#32,
      0xf901e3e9#32, 0xf9404269#32, 0xf901ebe8#32, 0xf84f8d68#32, 0xf901e7ea#32,
      0xf90057ea#32, 0x3941c14a#32, 0xb100051f#32, 0xf90047e9#32, 0x52800109#32,
      0xd1006168#32, 0xb900bbea#32, 0xf901f3e9#32, 0xa905efeb#32, 0xf90037e8#32,
      0xf901f7ff#32, 0xf90063fc#32, 0x540037a0#32, 0xf9408678#32, 0xb9424276#32,
      0xb900d3f6#32, 0xb4000ad8#32, 0xf9408275#32, 0x94000000#32, 0xaa1803e0#32,
      0x52800021#32, 0x94000000#32, 0xb400fec0#32, 0xaa1503e1#32, 0xaa1803e2#32,
      0xaa0003f9#32, 0x94000000#32, 0x1400004c#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x4c, kind := .call26,
        target := .atom CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvNtCsaH01afIOROt_18libsignal_protocol7session19process_prekey_impl0ECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId 0,
        addend := 0 },
      { offset := 0x14c, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
        addend := 0 },
      { offset := 0x158, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false,
        addend := 0 },
      { offset := 0x16c, kind := .call26,
        target := .sym "memcpy" false,
        addend := 0 }
    ] }

theorem b08Win1600Atom_ok : checkSubCodeAtom bug08MdpAtom b08Win1600Atom 0x1600 = true := by
  rfl_kernel

@[expose] def b08Win18a0Atom : CodeAtom :=
  { id := { unit := "__prekey_reject_b08", idx := 0x18a0 }, align := 4
    bytes := [
      0xf9409277#32, 0x910883fb#32, 0x912503f6#32, 0xb4000197#32, 0xf9408e75#32,
      0x94000000#32, 0xaa1703e0#32, 0x52800021#32, 0x94000000#32, 0xb400f320#32,
      0xaa1503e1#32, 0xaa1703e2#32, 0xf9004be0#32, 0x94000000#32, 0x14000003#32,
      0x52800028#32, 0xf9004be8#32, 0xf90067f7#32, 0xf9409e77#32, 0xb4000197#32,
      0xf9409a75#32, 0x94000000#32, 0xaa1703e0#32, 0x52800021#32, 0x94000000#32,
      0xb400f120#32, 0xaa1503e1#32, 0xaa1703e2#32, 0xf9001fe0#32, 0x94000000#32,
      0x14000003#32, 0x52800028#32, 0xf9001fe8#32, 0xf940c668#32, 0xb9424669#32,
      0xb100051f#32, 0xb90047e9#32, 0x54000200#32, 0x910fc3e0#32, 0x91062261#32,
      0x94000000#32, 0x3cc98340#32, 0x3cca8341#32, 0x3ccb8342#32, 0xf941fbe8#32,
      0xad0106c0#32, 0x3ccc8340#32, 0x3cc78341#32, 0xf9001be8#32, 0xad0202c2#32,
      0x3cc88340#32, 0xad0002c1#32, 0x14000002#32, 0xf9001be8#32, 0xf940aa7c#32,
      0xa904e7f7#32, 0xf9003bf8#32, 0xb40004bc#32, 0x52800d08#32, 0xf940a678#32,
      0x9b087f95#32, 0x94000000#32, 0xaa1503e0#32, 0x52800101#32, 0x94000000#32,
      0xb400ed40#32, 0x52800d08#32, 0xaa0003f9#32, 0xaa1f03f5#32, 0x9b087f96#32,
      0xaa1c03f7#32, 0xaa1803e1#32, 0xeb1502df#32, 0x540002c0#32, 0x910fc3e0#32,
      0xd10006f7#32, 0x9101a038#32, 0x8b15033a#32, 0x94000000#32, 0x910e03e8#32,
      0x9101a2b5#32, 0xaa1803e1#32, 0xad450500#32, 0x3dc03102#32, 0x3d801742#32,
      0xad018740#32, 0xad440d01#32, 0x3dc01d00#32, 0xf9422be8#32, 0xad000740#32,
      0xf9003348#32, 0x3d800b43#32, 0xb5fffd97#32, 0x14000002#32, 0x52800119#32,
      0xf940fa68#32, 0xb100051f#32, 0x54000260#32, 0xb9420a69#32, 0xb9420e68#32,
      0xf941027a#32, 0x290423e9#32, 0xb9421a68#32, 0xb9001fe8#32, 0xb40001da#32,
      0xf940fe75#32, 0x94000000#32, 0xaa1a03e0#32, 0x52800021#32, 0x94000000#32,
      0xb400e740#32, 0xaa1503e1#32, 0xaa1a03e2#32, 0xf9000be0#32, 0x94000000#32,
      0x14000005#32, 0x9280001a#32, 0x14000005#32, 0x52800028#32, 0xf9000be8#32,
      0xf9410a68#32, 0xf90007e8#32, 0xf9411268#32, 0xb100051f#32, 0x54000200#32,
      0xf9411a76#32, 0xb9423a68#32, 0xb9001be8#32, 0xb40001d6#32, 0xf9411675#32,
      0x94000000#32, 0xaa1603e0#32, 0x52800021#32, 0x94000000#32, 0xb400e500#32,
      0xaa1503e1#32, 0xaa1603e2#32, 0xf90003e0#32, 0x94000000#32, 0x14000005#32,
      0x92800016#32, 0x14000003#32, 0x52800028#32, 0xf90003e8#32, 0xf940b678#32,
      0xfd412668#32, 0xf90017fc#32, 0xb40001b8#32, 0xf940b275#32, 0x94000000#32,
      0xaa1803e0#32, 0x52800021#32, 0x94000000#32, 0xb400e180#32, 0xaa1503e1#32,
      0xaa1803e2#32, 0xaa0003f7#32, 0xaa1a03fc#32, 0x94000000#32, 0x14000003#32,
      0xaa1a03fc#32, 0x52800037#32, 0xf940c27a#32, 0xb40001ba#32, 0xf940be7b#32,
      0x94000000#32, 0xaa1a03e0#32, 0x52800021#32, 0x94000000#32, 0xb400dfe0#32,
      0xaa1b03e1#32, 0xaa1a03e2#32, 0xaa0003f5#32, 0x94000000#32, 0x910883fb#32,
      0x14000002#32, 0x52800035#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x14, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
        addend := 0 },
      { offset := 0x20, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false,
        addend := 0 },
      { offset := 0x34, kind := .call26,
        target := .sym "memcpy" false,
        addend := 0 },
      { offset := 0x54, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
        addend := 0 },
      { offset := 0x60, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false,
        addend := 0 },
      { offset := 0x74, kind := .call26,
        target := .sym "memcpy" false,
        addend := 0 },
      { offset := 0xa0, kind := .call26,
        target := .atom CryptoVerification.BugInjection.MutantAtoms.rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId 0,
        addend := 0 },
      { offset := 0xf4, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
        addend := 0 },
      { offset := 0x100, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false,
        addend := 0 },
      { offset := 0x138, kind := .call26,
        target := .atom CryptoVerification.BugInjection.MutantAtoms.rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId 0,
        addend := 0 },
      { offset := 0x1a8, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
        addend := 0 },
      { offset := 0x1b4, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false,
        addend := 0 },
      { offset := 0x1c8, kind := .call26,
        target := .sym "memcpy" false,
        addend := 0 },
      { offset := 0x208, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
        addend := 0 },
      { offset := 0x214, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false,
        addend := 0 },
      { offset := 0x228, kind := .call26,
        target := .sym "memcpy" false,
        addend := 0 },
      { offset := 0x254, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
        addend := 0 },
      { offset := 0x260, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false,
        addend := 0 },
      { offset := 0x278, kind := .call26,
        target := .sym "memcpy" false,
        addend := 0 },
      { offset := 0x294, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
        addend := 0 },
      { offset := 0x2a0, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false,
        addend := 0 },
      { offset := 0x2b4, kind := .call26,
        target := .sym "memcpy" false,
        addend := 0 }
    ] }

theorem b08Win18a0Atom_ok : checkSubCodeAtom bug08MdpAtom b08Win18a0Atom 0x18a0 = true := by
  rfl_kernel

@[expose] def b08Win1b64Atom : CodeAtom :=
  { id := { unit := "__prekey_reject_b08", idx := 0x1b64 }, align := 4
    bytes := [
      0x912503e9#32, 0x912a83e8#32, 0xf9057bf9#32, 0xad410520#32, 0xf90583f8#32,
      0xf90587f7#32, 0xf9058bf8#32, 0x3c8b8100#32, 0x3c8c8101#32, 0xad420520#32,
      0xf9058ffa#32, 0xf90593f5#32, 0x3c8d8100#32, 0x3c8e8101#32, 0xad400520#32,
      0xf9402be9#32, 0xf90597fa#32, 0xf905cffc#32, 0x3c898100#32, 0x3c8a8101#32,
      0xf9403be8#32, 0xf90557e9#32, 0xf9404be9#32, 0xf90553e8#32, 0xf9055be8#32,
      0xf94067e8#32, 0xf90563e9#32, 0xf9401fe9#32, 0xf9055fe8#32, 0xf90567e8#32,
      0xf94027e8#32, 0xf9056fe9#32, 0xf9056be8#32, 0xf90573e8#32, 0xa942a3e9#32,
      0xf905d7fc#32, 0xf905e7f6#32, 0xf9059be8#32, 0xf9400be8#32, 0xf90577e9#32,
      0xf9057fe9#32, 0xf905d3e8#32, 0x294423e9#32, 0xf905eff6#32, 0xfd05fbe8#32,
      0xb90bb7e8#32, 0xf94007e8#32, 0xb90bb3e9#32, 0xb940d3e9#32, 0xf905dfe8#32,
      0xb9401fe8#32, 0x7100013f#32, 0xb90bebe9#32, 0xb90bc3e8#32, 0xf94003e8#32,
      0xf905ebe8#32, 0xb9401be8#32, 0xb90be3e8#32, 0x52800048#32, 0x1a890108#32,
      0xb94047e9#32, 0xb90befe9#32, 0xb940bbe9#32, 0x6b09011f#32, 0x54000a81#32,
      0xf941dbe2#32, 0x394ef3e5#32, 0x910a03e0#32, 0xf94047e3#32, 0xf94057e4#32,
      0x912a83e1#32, 0x2a1f03e6#32, 0x94000000#32, 0xf94143e8#32, 0xf94063fc#32,
      0xb100091f#32, 0x540084e1#32, 0x90000008#32, 0x910e03fa#32, 0xf9400108#32,
      0xf1000d1f#32, 0x54000743#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x120, kind := .call26,
        target := .atom CryptoVerification.BugInjection.MutantAtoms.rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtomId 0,
        addend := 0 },
      { offset := 0x134, kind := .adrpHi21,
        target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false,
        addend := 0 },
      { offset := 0x13c, kind := .ldst64Lo12,
        target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false,
        addend := 0 }
    ] }

theorem b08Win1b64Atom_ok : checkSubCodeAtom bug08MdpAtom b08Win1b64Atom 0x1b64 = true := by
  rfl_kernel

@[expose] def b08Win1d90Atom : CodeAtom :=
  { id := { unit := "__prekey_reject_b08", idx := 0x1d90 }, align := 4
    bytes := [
      0x910fc3e0#32, 0x912a83e1#32, 0x52802b02#32, 0x94000000#32, 0xf94037e0#32,
      0x910fc3e1#32, 0x94000000#32, 0x92800037#32, 0x140005bf#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0xc, kind := .call26,
        target := .sym "memcpy" false,
        addend := 0 },
      { offset := 0x18, kind := .call26,
        target := .sym "_RNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord17set_session_state" false,
        addend := 0 }
    ] }

theorem b08Win1d90Atom_ok : checkSubCodeAtom bug08MdpAtom b08Win1d90Atom 0x1d90 = true := by
  rfl_kernel

@[expose] def b08Win34acAtom : CodeAtom :=
  { id := { unit := "__prekey_reject_b08", idx := 0x34ac }, align := 4
    bytes := [
      0xf941f7f8#32, 0xf941f3f6#32, 0xb40000f8#32, 0xaa1603f5#32, 0xaa1503e0#32,
      0x94000000#32, 0xf1000718#32, 0x9100c2b5#32, 0x54ffff81#32, 0xf941efe8#32,
      0xb40000c8#32, 0x8b080508#32, 0xaa1603e0#32, 0x52800102#32, 0xd37ced01#32,
      0x94000000#32, 0x3cc6c360#32, 0xb9429fe8#32, 0xb1000aff#32, 0xb9428bf6#32,
      0x3d801360#32, 0xb90273e8#32, 0x540001e1#32, 0xb94273e8#32, 0x3dc01360#32,
      0x910a1269#32, 0xa949aa60#32, 0xb9028276#32, 0xb9029668#32, 0xf94033e1#32,
      0xf9405be2#32, 0x3d800120#32, 0xf9401548#32, 0xd63f0100#32, 0xf9016660#32,
      0xf9016a61#32, 0x17fff2c9#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x14, kind := .call26,
        target := .atom CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId 0,
        addend := 0 },
      { offset := 0x3c, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
        addend := 0 }
    ] }

theorem b08Win34acAtom_ok : checkSubCodeAtom bug08MdpAtom b08Win34acAtom 0x34ac = true := by
  rfl_kernel

@[expose] def b08Win35bcAtom : CodeAtom :=
  { id := { unit := "__prekey_reject_b08", idx := 0x35bc }, align := 4
    bytes := [
      0xad4b0760#32, 0x52800028#32, 0xb943a3e9#32, 0xf9000297#32, 0xb9000a96#32,
      0x3c80c280#32, 0x3c81c281#32, 0xb9002e89#32, 0x390b0268#32, 0x913203ff#32,
      0xa9464ff4#32, 0xa94557f6#32, 0xa9445ff8#32, 0xa94367fa#32, 0xa9426ffc#32,
      0xa9417bfd#32, 0x6cc723e9#32, 0xd65f03c0#32
    ].flatMap leBytes32
    relocs := [] }

theorem b08Win35bcAtom_ok : checkSubCodeAtom bug08MdpAtom b08Win35bcAtom 0x35bc = true := by
  rfl_kernel

@[expose] def b08Win3604Atom : CodeAtom :=
  { id := { unit := "__prekey_reject_b08", idx := 0x3604 }, align := 4
    bytes := [
      0xf100051f#32, 0x540002c9#32
    ].flatMap leBytes32
    relocs := [] }

theorem b08Win3604Atom_ok : checkSubCodeAtom bug08MdpAtom b08Win3604Atom 0x3604 = true := by
  rfl_kernel

@[expose] def b08Win3660Atom : CodeAtom :=
  { id := { unit := "__prekey_reject_b08", idx := 0x3660 }, align := 4
    bytes := [
      0xf9405ff5#32, 0x3912c27f#32, 0xf9421268#32, 0xf9420e60#32, 0xf9400d08#32,
      0xd63f0100#32, 0xf9027e60#32, 0xf9028261#32, 0x17fff432#32
    ].flatMap leBytes32
    relocs := [] }

theorem b08Win3660Atom_ok : checkSubCodeAtom bug08MdpAtom b08Win3660Atom 0x3660 = true := by
  rfl_kernel

end BugInjection.Proofs.Computational.PrekeyReject.Bug08Atoms
