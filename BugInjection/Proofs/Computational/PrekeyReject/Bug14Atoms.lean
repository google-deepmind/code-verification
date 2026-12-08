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
# Literal Sub-Atom Windows & Outer Twin Remap for `Synthetic/Bug14` (`PrekeyReject.Bug14Atoms`)

Exports `bug14OuterAtom`, `bug14MdpAtom`, the 5-entry `PlRemap` (`bug14OuterRemap`) proving
`bug14OuterAtom` is a byte-identical twin of clean `handshakeDecryptPrekeyAtom`, the mutated
`.rodata` / `drop_glue` handles, and the 27 explicit literal sub-atom windows (`b14Win*Atom`)
with `rfl_kernel` `checkSubCodeAtom` proofs covering `Synthetic/Bug14`'s v3-accepting PQXDH path.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.PrekeyReject.Bug14Atoms

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64 (leBytes32)
open AtomSep.ObjLink (AtomId CodeAtom ObjDataAtom)
open LibsignalBinary.Proofs.Cli.AutoCliTransfer (PlRemap checkTwinCodeAtom)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (checkSubCodeAtom)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  handshakeDecryptPrekeyAtom messageDecryptPrekeyClosureAtom dropGlueProcessPrekeyImplAtom
)

abbrev bug14OuterAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekeyAtom

abbrev bug14MdpAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtom

abbrev bug14WakerVtId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_1AtomId

abbrev bug14TryDecryptId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtomId

abbrev bug14ChainCloneId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId

abbrev bug14DropSsId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId

abbrev bug14DropSpeAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom

abbrev bug14DropSpeId : AtomId := bug14DropSpeAtom.id

abbrev bug14DropSpeJtAtom : ObjDataAtom :=
  CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom

abbrev bug14DropPpiAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvNtCsaH01afIOROt_18libsignal_protocol7session19process_prekey_impl0ECsluRIhIFoUaA_23libsignal_cli_handshakeAtom

abbrev bug14DropPpiId : AtomId := bug14DropPpiAtom.id

abbrev bug14Cst16Off20Atom : ObjDataAtom :=
  CryptoVerification.BugInjection.MutantAtoms.cst16_off20Atom

abbrev bug14Cst16Off30Atom : ObjDataAtom :=
  CryptoVerification.BugInjection.MutantAtoms.cst16_off30Atom

abbrev bug14Lanon88Atom : ObjDataAtom :=
  CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_88Atom

abbrev cleanHsDropSsId : AtomId :=
  LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId

abbrev cleanHsWakerVtId : AtomId :=
  LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_1AtomId

@[expose] def bug14OuterRemap : PlRemap :=
  { atoms := [
      (handshakeDecryptPrekeyAtom.id, .atom bug14OuterAtom.id 0),
      (cleanHsWakerVtId, .atom bug14WakerVtId 0),
      (messageDecryptPrekeyClosureAtom.id, .atom bug14MdpAtom.id 0),
      (cleanHsDropSsId, .atom bug14DropSsId 0),
      (dropGlueProcessPrekeyImplAtom.id, .atom bug14DropPpiId 0)
    ] }

theorem bug14OuterAtom_twin_ok :
    checkTwinCodeAtom bug14OuterRemap bug14OuterAtom handshakeDecryptPrekeyAtom = true := by
  rfl_kernel

@[expose] def b14Win0000Atom : CodeAtom :=
  { id := { unit := "__prekey_reject_b14", idx := 0x0000 }, align := 4
    bytes := [
      0x6db923e9#32, 0xa9017bfd#32, 0xa9026ffc#32, 0xa90367fa#32, 0xa9045ff8#32,
      0xa90557f6#32, 0xa9064ff4#32, 0x910043fd#32, 0xd13243ff#32, 0xf90003ff#32,
      0xaa0203fa#32, 0xaa0103f3#32, 0x394b0028#32, 0xaa0003f4#32, 0x910e43f9#32,
      0x9108c3fb#32, 0x7100111f#32, 0x5400024d#32, 0x7100191f#32, 0x5400030c#32,
      0x7100151f#32, 0x54000821#32, 0xf9416660#32, 0xf9416a61#32, 0xf9400c29#32,
      0x911003e8#32, 0xaa1a03e1#32, 0xd63f0120#32, 0xf94203f7#32, 0xb1000eff#32,
      0x540011a1#32, 0x92800048#32, 0xf9000288#32, 0x528000a8#32, 0x14000d3b#32,
      0x7100091f#32, 0x910b227c#32, 0x540002ad#32, 0x71000d1f#32, 0x540007e1#32,
      0xf9416660#32, 0xf9416a61#32, 0x14000020#32, 0x71001d1f#32, 0x540006e1#32,
      0xf9416660#32, 0xf9416a61#32, 0xf9400c29#32, 0x911003e8#32, 0xaa1a03e1#32,
      0xd63f0120#32, 0xf94203f7#32, 0xb1000eff#32, 0x54000c21#32, 0x92800048#32,
      0xf9000288#32, 0x528000e8#32, 0x14000d24#32, 0x3501ae48#32, 0xad400660#32,
      0x3dc01a63#32, 0xf9400661#32, 0xf9400e60#32, 0x3d803663#32, 0xad038660#32,
      0xad410a60#32, 0xad048a60#32, 0xad420a61#32, 0x9e660008#32, 0xad058a61#32,
      0xf9400d08#32, 0xd63f0100#32, 0xf9016660#32, 0xf9016a61#32, 0xf9400c29#32,
      0x911003e8#32, 0xaa1a03e1#32, 0x911003f5#32, 0xd63f0120#32, 0xf94203f8#32,
      0xb1000f1f#32, 0x54000501#32, 0x92800048#32, 0xf9000288#32, 0x52800068#32,
      0x14000d08#32
    ].flatMap leBytes32
    relocs := [] }

theorem b14Win0000Atom_ok : checkSubCodeAtom bug14MdpAtom b14Win0000Atom 0x0000 = true := by
  rfl_kernel

@[expose] def b14Win0160Atom : CodeAtom :=
  { id := { unit := "__prekey_reject_b14", idx := 0x0160 }, align := 4
    bytes := [
      0xf9400c29#32, 0x911003e8#32, 0xaa1a03e1#32, 0xd63f0120#32, 0xf94203f7#32,
      0xb1000eff#32, 0x54000ea1#32
    ].flatMap leBytes32
    relocs := [] }

theorem b14Win0160Atom_ok : checkSubCodeAtom bug14MdpAtom b14Win0160Atom 0x0160 = true := by
  rfl_kernel

@[expose] def b14Win01e4Atom : CodeAtom :=
  { id := { unit := "__prekey_reject_b14", idx := 0x01e4 }, align := 4
    bytes := [
      0x3cc84320#32, 0x3cc94321#32, 0x9103e3e0#32, 0xb94437e8#32, 0xb94413f6#32,
      0x9100e2a1#32, 0xf94207f7#32, 0x52802702#32, 0xad000760#32, 0xb90253e8#32,
      0x94000000#32, 0xf9416a79#32, 0xf9416675#32, 0xf9400328#32, 0xb4000068#32,
      0xaa1503e0#32, 0xd63f0100#32, 0xf9400721#32, 0xb4000081#32, 0xf9400b22#32,
      0xaa1503e0#32, 0x94000000#32, 0xb1000b1f#32, 0x54001381#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x28, kind := .call26,
        target := .sym "memcpy" false,
        addend := 0 },
      { offset := 0x54, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
        addend := 0 }
    ] }

theorem b14Win01e4Atom_ok : checkSubCodeAtom bug14MdpAtom b14Win01e4Atom 0x01e4 = true := by
  rfl_kernel

@[expose] def b14Win02acAtom : CodeAtom :=
  { id := { unit := "__prekey_reject_b14", idx := 0x02ac }, align := 4
    bytes := [
      0xf9416a78#32, 0x3cc7c320#32, 0x3cc8c321#32, 0xb9442fe9#32, 0xb9440bf6#32,
      0xf9416675#32, 0xf9400308#32, 0xad050760#32, 0xb902f3e9#32, 0xb4000068#32,
      0xaa1503e0#32, 0xd63f0100#32, 0xf9400701#32, 0xb4000081#32, 0xf9400b02#32,
      0xaa1503e0#32, 0x94000000#32, 0xb1000aff#32, 0x54001201#32, 0xb9429a68#32,
      0x7100091f#32, 0x540005e0#32, 0x910a6268#32, 0x910ab269#32, 0x3dc00100#32,
      0xb9401108#32, 0x3d800120#32, 0xb942b669#32, 0xb902be68#32, 0x360003c9#32,
      0xa94ca260#32, 0xf9403a69#32, 0xb942ba61#32, 0xb942be62#32, 0x9102a123#32,
      0xf9401508#32, 0xd63f0100#32, 0xf9016660#32, 0xf9016a61#32, 0x17ffff86#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x40, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
        addend := 0 }
    ] }

theorem b14Win02acAtom_ok : checkSubCodeAtom bug14MdpAtom b14Win02acAtom 0x02ac = true := by
  rfl_kernel

@[expose] def b14Win034cAtom : CodeAtom :=
  { id := { unit := "__prekey_reject_b14", idx := 0x034c }, align := 4
    bytes := [
      0xf9416a78#32, 0x3cc7c320#32, 0x3cc8c321#32, 0xb9442fe9#32, 0xb9440bf6#32,
      0xf9416675#32, 0xf9400308#32, 0xad068760#32, 0xb90323e9#32, 0xb4000068#32,
      0xaa1503e0#32, 0xd63f0100#32, 0xf9400701#32, 0xb4000081#32, 0xf9400b02#32,
      0xaa1503e0#32, 0x94000000#32, 0xb1000aff#32, 0x54000d41#32, 0xb942ae68#32,
      0x36000108#32, 0xa94aa260#32, 0xb942b261#32, 0xf9401508#32, 0xd63f0100#32,
      0xf9016660#32, 0xf9016a61#32, 0x17ffff41#32, 0xa948a260#32, 0x91038262#32,
      0xf9403e61#32, 0xf9401108#32, 0xd63f0100#32, 0xf9016660#32, 0xf9016a61#32,
      0xf9400c29#32, 0x911003e8#32, 0xaa1a03e1#32, 0xd63f0120#32, 0xf94203f7#32,
      0xb1000eff#32, 0x540000a1#32, 0x92800048#32, 0xf9000288#32, 0x52800108#32,
      0x14000c5d#32, 0xf9416a78#32, 0x3cc7c320#32, 0x3cc8c321#32, 0xb9442fe9#32,
      0xb9440bf6#32, 0xf9416675#32, 0xf9400308#32, 0xad098760#32, 0xb90383e9#32,
      0xb4000068#32, 0xaa1503e0#32, 0xd63f0100#32, 0xf9400701#32, 0xb4000081#32,
      0xf9400b02#32, 0xaa1503e0#32, 0x94000000#32, 0xb1000aff#32, 0x54000501#32,
      0xaa1303e0#32, 0xf84f8c08#32, 0x91063009#32, 0xb9419c0a#32, 0x3dc00120#32,
      0xb9418816#32, 0xb100051f#32, 0xb903a3ea#32, 0x3d800320#32, 0x54000040#32,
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

theorem b14Win034cAtom_ok : checkSubCodeAtom bug14MdpAtom b14Win034cAtom 0x034c = true := by
  rfl_kernel

@[expose] def b14Win04b0Atom : CodeAtom :=
  { id := { unit := "__prekey_reject_b14", idx := 0x04b0 }, align := 4
    bytes := [
      0xb100071f#32, 0x91038275#32, 0x54000580#32
    ].flatMap leBytes32
    relocs := [] }

theorem b14Win04b0Atom_ok : checkSubCodeAtom bug14MdpAtom b14Win04b0Atom 0x04b0 = true := by
  rfl_kernel

@[expose] def b14Win04f4Atom : CodeAtom :=
  { id := { unit := "__prekey_reject_b14", idx := 0x04f4 }, align := 4
    bytes := [
      0xf9407268#32, 0xb40013a8#32
    ].flatMap leBytes32
    relocs := [] }

theorem b14Win04f4Atom_ok : checkSubCodeAtom bug14MdpAtom b14Win04f4Atom 0x04f4 = true := by
  rfl_kernel

@[expose] def b14Win0568Atom : CodeAtom :=
  { id := { unit := "__prekey_reject_b14", idx := 0x0568 }, align := 4
    bytes := [
      0x90000008#32, 0xaa1f03f8#32, 0x52800117#32, 0x3dc00100#32, 0x3d803e60#32,
      0x3dc01e60#32, 0x3cca8261#32, 0x910e427b#32, 0xf9404268#32, 0x3ccb8262#32,
      0xa90e5e78#32, 0x3d800380#32, 0x3cc98260#32, 0xf9016e68#32, 0xad010780#32,
      0x3ccc8260#32, 0xf9017275#32, 0xad020382#32, 0x390e427f#32, 0xad568660#32,
      0x52800023#32, 0xf9416668#32, 0xf9419269#32, 0xf9417660#32, 0xad198660#32,
      0xad578662#32, 0xf9019668#32, 0x91032102#32, 0x9e660001#32, 0xf901c269#32,
      0xad1a8662#32, 0x3dc0c661#32, 0x9e660048#32, 0xf901c662#32, 0x3d80de61#32,
      0xf9401908#32, 0xd63f0100#32, 0xf901ce60#32, 0xf901d261#32, 0xf9400c29#32,
      0x911003e8#32, 0xaa1a03e1#32, 0xd63f0120#32, 0xf94203f6#32, 0xb1000edf#32,
      0x54000061#32, 0x52800068#32, 0x140003d8#32, 0x910e43e8#32, 0xf90063fa#32,
      0xf941d27a#32, 0x7847d119#32, 0xb8479117#32, 0xb9441be8#32, 0xa90d53fb#32,
      0x395023fc#32, 0x39503ff8#32, 0xf90073e8#32, 0xb9441fe8#32, 0xf9420bfb#32,
      0xf94213f4#32, 0xf94217e9#32, 0xf941ce75#32, 0xf9005fe8#32, 0xf9400348#32,
      0xf90067e9#32, 0xb4000068#32, 0xaa1503e0#32, 0xd63f0100#32, 0xf9400741#32,
      0xb4000081#32, 0xf9400b42#32, 0xaa1503e0#32, 0x94000000#32, 0xb1000adf#32,
      0x54000421#32, 0x360006fc#32, 0xf941b67c#32, 0xf941ba76#32, 0x910e6271#32,
      0xf941be68#32, 0xf941c26a#32, 0xf941ae6b#32, 0xf941b26d#32, 0xf941a66f#32,
      0xf941aa70#32, 0xf9419669#32, 0xf9419a6c#32, 0xf9419e6e#32, 0xf941a277#32,
      0xf9406ff4#32, 0xf9005ff1#32, 0x9113ca71#32, 0xf902167c#32, 0xf9021a76#32,
      0xf9021e68#32, 0xf902226a#32, 0xf902266b#32, 0xf9022a6d#32, 0xf9022e6f#32,
      0xf9023270#32, 0xf9024a69#32, 0xf9024e6c#32, 0xf902526e#32, 0xf9025677#32,
      0xf90053f1#32, 0x3913ca7f#32, 0x1400003b#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x0, kind := .adrpHi21,
        target := .atom CryptoVerification.BugInjection.MutantAtoms.cst16_off20AtomId 0,
        addend := 0 },
      { offset := 0xc, kind := .ldst128Lo12,
        target := .atom CryptoVerification.BugInjection.MutantAtoms.cst16_off20AtomId 0,
        addend := 0 },
      { offset := 0x124, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
        addend := 0 }
    ] }

theorem b14Win0568Atom_ok : checkSubCodeAtom bug14MdpAtom b14Win0568Atom 0x0568 = true := by
  rfl_kernel

@[expose] def b14Win0748Atom : CodeAtom :=
  { id := { unit := "__prekey_reject_b14", idx := 0x0748 }, align := 4
    bytes := [
      0xf9400c29#32, 0x911003e8#32, 0xaa1a03e1#32, 0xd63f0120#32, 0x395003f6#32,
      0x71000adf#32, 0x54001d21#32, 0x528000c8#32, 0x140000a6#32, 0x92800037#32,
      0x14000b79#32
    ].flatMap leBytes32
    relocs := [] }

theorem b14Win0748Atom_ok : checkSubCodeAtom bug14MdpAtom b14Win0748Atom 0x0748 = true := by
  rfl_kernel

@[expose] def b14Win0800Atom : CodeAtom :=
  { id := { unit := "__prekey_reject_b14", idx := 0x0800 }, align := 4
    bytes := [
      0x3913c67f#32, 0x9102a120#32, 0xf9023669#32, 0xf9023a6c#32, 0xf9023e6e#32,
      0xf9024277#32, 0xf901fe68#32, 0xf902026a#32, 0xf902066b#32, 0xf9020a6d#32,
      0xf9020e6f#32, 0xf9021270#32, 0x3943c139#32, 0x94000000#32, 0xaa0003f5#32,
      0xaa0103f8#32, 0x911003e8#32, 0xaa1703e0#32, 0x2a1903e1#32, 0xaa1503e2#32,
      0xaa1803e3#32, 0x94000000#32, 0xf94203fb#32, 0xb400027b#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x34, kind := .call26,
        target := .sym "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serialize" false,
        addend := 0 },
      { offset := 0x54, kind := .call26,
        target := .sym "_RNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord24promote_matching_session" false,
        addend := 0 }
    ] }

theorem b14Win0800Atom_ok : checkSubCodeAtom bug14MdpAtom b14Win0800Atom 0x0800 = true := by
  rfl_kernel

@[expose] def b14Win08a8Atom : CodeAtom :=
  { id := { unit := "__prekey_reject_b14", idx := 0x08a8 }, align := 4
    bytes := [
      0x395023e8#32, 0xf9406bfb#32, 0x360007c8#32
    ].flatMap leBytes32
    relocs := [] }

theorem b14Win08a8Atom_ok : checkSubCodeAtom bug14MdpAtom b14Win08a8Atom 0x08a8 = true := by
  rfl_kernel

@[expose] def b14Win0928Atom : CodeAtom :=
  { id := { unit := "__prekey_reject_b14", idx := 0x0928 }, align := 4
    bytes := [
      0xf9400c29#32, 0x911003e8#32, 0xaa1a03e1#32, 0xd63f0120#32, 0xf94203f8#32,
      0xb1000b1f#32, 0x54001aa1#32
    ].flatMap leBytes32
    relocs := [] }

theorem b14Win0928Atom_ok : checkSubCodeAtom bug14MdpAtom b14Win0928Atom 0x0928 = true := by
  rfl_kernel

@[expose] def b14Win0984Atom : CodeAtom :=
  { id := { unit := "__prekey_reject_b14", idx := 0x0984 }, align := 4
    bytes := [
      0xf9400c29#32, 0x911003e8#32, 0xaa1a03e1#32, 0xd63f0120#32, 0xf94203e8#32,
      0xb1000d1f#32, 0x54001041#32
    ].flatMap leBytes32
    relocs := [] }

theorem b14Win0984Atom_ok : checkSubCodeAtom bug14MdpAtom b14Win0984Atom 0x0984 = true := by
  rfl_kernel

@[expose] def b14Win09a8Atom : CodeAtom :=
  { id := { unit := "__prekey_reject_b14", idx := 0x09a8 }, align := 4
    bytes := [
      0xf94063fa#32, 0xb40000b8#32, 0xaa1503e0#32, 0xaa1803e1#32, 0x52800022#32,
      0x94000000#32, 0xf9423668#32, 0xaa1c03e0#32, 0xb940ed01#32, 0xf9400ec8#32,
      0xd63f0100#32, 0xf94053f8#32, 0xf9027e60#32, 0xf9028261#32, 0xf9400c29#32,
      0x911003e8#32, 0xaa1a03e1#32, 0xd63f0120#32, 0xf94203fc#32, 0xb1000b9f#32,
      0x54000081#32, 0x52800068#32, 0x39000308#32, 0x140002df#32, 0xf94207e9#32,
      0xf94213e8#32, 0xf9428277#32, 0xf90053f8#32, 0xf9420bf8#32, 0xf9420ff6#32,
      0xa90da3e9#32, 0xf9421be9#32, 0xf94002e8#32, 0xf94217f9#32, 0xf9427e75#32,
      0xf90067e9#32, 0xf9421fe9#32, 0xf9004fe9#32, 0xb4000068#32, 0xaa1503e0#32,
      0xd63f0100#32, 0xf94006e1#32, 0xb4000081#32, 0xf9400ae2#32, 0xaa1503e0#32,
      0x94000000#32, 0xb100079f#32, 0x54002ce0#32, 0xa94dd7e0#32, 0x912ac3e8#32,
      0xaa1803e1#32, 0xaa1903e3#32, 0xaa1503e2#32, 0x94000000#32, 0x396ac3e8#32,
      0xaa1603f7#32, 0x7100051f#32, 0x54003ee1#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x14, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
        addend := 0 },
      { offset := 0xb4, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
        addend := 0 },
      { offset := 0xd4, kind := .call26,
        target := .sym "_RNvXs5_NtNtCsaH01afIOROt_18libsignal_protocol5state13signed_prekeyNtNtCsam87zzszM7h_14libsignal_core5curve7KeyPairNtB5_12KeyPairSerde23from_public_and_private" false,
        addend := 0 }
    ] }

theorem b14Win09a8Atom_ok : checkSubCodeAtom bug14MdpAtom b14Win09a8Atom 0x09a8 = true := by
  rfl_kernel

@[expose] def b14Win0b04Atom : CodeAtom :=
  { id := { unit := "__prekey_reject_b14", idx := 0x0b04 }, align := 4
    bytes := [
      0xb8471328#32, 0xb94407e9#32, 0xf9421fea#32, 0xf9428277#32, 0xf9420bfc#32,
      0xf9427e75#32, 0xb903ebe8#32, 0x395103e8#32, 0xb805b329#32, 0xf94207e9#32,
      0xf94217f9#32, 0x381783a8#32, 0xf9420fe8#32, 0xf81703aa#32, 0xf9004fe8#32,
      0xf94213e8#32, 0xa90da3e9#32, 0xf94002e8#32, 0xf9421be9#32, 0xf90067e9#32,
      0xb4000068#32, 0xaa1503e0#32, 0xd63f0100#32, 0xf94006e1#32, 0xb4000081#32,
      0xf9400ae2#32, 0xaa1503e0#32, 0x94000000#32, 0x360025b6#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x6c, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
        addend := 0 }
    ] }

theorem b14Win0b04Atom_ok : checkSubCodeAtom bug14MdpAtom b14Win0b04Atom 0x0b04 = true := by
  rfl_kernel

@[expose] def b14Win0ba4Atom : CodeAtom :=
  { id := { unit := "__prekey_reject_b14", idx := 0x0ba4 }, align := 4
    bytes := [
      0xa90d23fb#32, 0xf943ca76#32, 0xf9420fe8#32, 0xb9440bfb#32, 0xb9440ffc#32,
      0xf9420bf7#32, 0xf90073e8#32, 0xf94002c8#32, 0xf94213f9#32, 0xf94217e9#32,
      0xf943c675#32, 0xf90067e9#32, 0xb4000068#32, 0xaa1503e0#32, 0xd63f0100#32,
      0xf94006c1#32, 0xb4000081#32, 0xf9400ac2#32, 0xaa1503e0#32, 0x94000000#32,
      0xf9406fe8#32, 0xb100091f#32, 0x54003301#32, 0xf9432a68#32, 0x911003e0#32,
      0x9113e261#32, 0x52802b02#32, 0xf90063fa#32, 0xb901551b#32, 0xf9423668#32,
      0xf9424275#32, 0xb940e908#32, 0xb9064a68#32, 0x94000000#32, 0x911003e1#32,
      0xaa1503e0#32, 0x94000000#32, 0xf9423668#32, 0xf9439261#32, 0xf9404909#32,
      0xb940ed15#32, 0xb940a11a#32, 0x294f711b#32, 0xf100013f#32, 0x1a9f07f7#32,
      0xb4000081#32, 0xf9438e60#32, 0x52800022#32, 0x94000000#32, 0xf9439a61#32,
      0xf90073f5#32, 0xb4000081#32, 0xf9439660#32, 0x52800022#32, 0x94000000#32,
      0xaa1f03f9#32, 0xaa1f03f5#32, 0x3913c67f#32, 0x9280002a#32, 0x14000237#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x4c, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
        addend := 0 },
      { offset := 0x84, kind := .call26,
        target := .sym "memcpy" false,
        addend := 0 },
      { offset := 0x90, kind := .call26,
        target := .sym "_RNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord13promote_state" false,
        addend := 0 },
      { offset := 0xc0, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
        addend := 0 },
      { offset := 0xd8, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
        addend := 0 }
    ] }

theorem b14Win0ba4Atom_ok : checkSubCodeAtom bug14MdpAtom b14Win0ba4Atom 0x0ba4 = true := by
  rfl_kernel

@[expose] def b14Win0c94Atom : CodeAtom :=
  { id := { unit := "__prekey_reject_b14", idx := 0x0c94 }, align := 4
    bytes := [
      0xf94207e8#32, 0xf9428277#32, 0xf9421be9#32, 0xf9420bf6#32, 0xf9420ffc#32,
      0xf94217f9#32, 0xf9004fe8#32, 0xf94213e8#32, 0xf9427e75#32, 0xf90067e9#32,
      0xf9421fe9#32, 0xf90073e8#32, 0xf94002e8#32, 0xf90043e9#32, 0xb4000068#32,
      0xaa1503e0#32, 0xd63f0100#32, 0xf94006e1#32, 0xb4000081#32, 0xf9400ae2#32,
      0xaa1503e0#32, 0x94000000#32, 0xb100071f#32, 0x540034c0#32, 0xf9404fe0#32,
      0xf94073e2#32, 0x912ac3e8#32, 0xaa1603e1#32, 0xaa1903e3#32, 0x94000000#32,
      0xf9455be8#32, 0xf9455ff6#32, 0xaa1c03f7#32, 0xf94563e9#32, 0xf94567f5#32,
      0xf9456bf9#32, 0xb100091f#32, 0x54003501#32, 0x52800028#32, 0xf901ee76#32,
      0x3913c668#32, 0xf901f269#32, 0xf901f675#32, 0xf901fa79#32, 0xb40000b8#32,
      0xf9404fe0#32, 0xaa1803e1#32, 0x52800022#32, 0x94000000#32, 0xf94073e0#32,
      0xb4000097#32, 0xaa1703e1#32, 0x52800022#32, 0x94000000#32, 0xf94067e1#32,
      0xf94053f8#32, 0x910e43f9#32, 0xb4000081#32, 0xf94043e0#32, 0x52800022#32,
      0x94000000#32, 0xf9423675#32, 0xf8490eb6#32, 0x94000000#32, 0x528002a0#32,
      0x52800021#32, 0x94000000#32, 0xb4014b80#32, 0x90000008#32, 0x91000108#32,
      0x52800069#32, 0x3dc00100#32, 0xf840d108#32, 0x391083e9#32, 0x90000009#32,
      0xaa0003f7#32, 0xf9020be0#32, 0x3d800000#32, 0x3dc00120#32, 0xf800d008#32,
      0x528002a8#32, 0xf9020fe8#32, 0x3d801f20#32, 0xb4013056#32, 0x911003e0#32,
      0x94000000#32, 0xf9423668#32, 0xf9024675#32, 0x9000000a#32, 0x294f5509#32,
      0xf9400148#32, 0x7100053f#32, 0x54013cc1#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x54, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
        addend := 0 },
      { offset := 0x74, kind := .call26,
        target := .sym "_RNvXs6_NtNtCsaH01afIOROt_18libsignal_protocol5state13signed_prekeyNtNtB9_3kem7KeyPairNtB5_12KeyPairSerde23from_public_and_private" false,
        addend := 0 },
      { offset := 0xc0, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
        addend := 0 },
      { offset := 0xd4, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
        addend := 0 },
      { offset := 0xf0, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
        addend := 0 },
      { offset := 0xfc, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
        addend := 0 },
      { offset := 0x108, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false,
        addend := 0 },
      { offset := 0x110, kind := .adrpHi21,
        target := .atom CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_88AtomId 0,
        addend := 0 },
      { offset := 0x114, kind := .addLo12,
        target := .atom CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_88AtomId 0,
        addend := 0 },
      { offset := 0x128, kind := .adrpHi21,
        target := .atom CryptoVerification.BugInjection.MutantAtoms.cst16_off30AtomId 0,
        addend := 0 },
      { offset := 0x138, kind := .ldst128Lo12,
        target := .atom CryptoVerification.BugInjection.MutantAtoms.cst16_off30AtomId 0,
        addend := 0 },
      { offset := 0x154, kind := .call26,
        target := .atom CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId 0,
        addend := 0 },
      { offset := 0x160, kind := .adrpHi21,
        target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false,
        addend := 0 },
      { offset := 0x168, kind := .ldst64Lo12,
        target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false,
        addend := 0 }
    ] }

theorem b14Win0c94Atom_ok : checkSubCodeAtom bug14MdpAtom b14Win0c94Atom 0x0c94 = true := by
  rfl_kernel

@[expose] def b14Win1028Atom : CodeAtom :=
  { id := { unit := "__prekey_reject_b14", idx := 0x1028 }, align := 4
    bytes := [
      0xb943ebe8#32, 0x910b226b#32, 0xf9406fea#32, 0x91135d69#32, 0x910e43f6#32,
      0xf9404fec#32, 0xb9079a68#32, 0x91137d68#32, 0x912ac3f7#32, 0xf900012a#32,
      0xb845b2c9#32, 0x911e626a#32, 0xf900011c#32, 0x91139d68#32, 0xf9423e61#32,
      0xf900010c#32, 0xf94073ec#32, 0x9113dd68#32, 0xb8003149#32, 0x9113bd69#32,
      0xf9423a63#32, 0xf900012c#32, 0xf94067ec#32, 0x9113fd69#32, 0x385783ab#32,
      0xf9000119#32, 0xf85703a8#32, 0xad400540#32, 0xf900012c#32, 0x911f3e69#32,
      0xf90053f8#32, 0x912543f8#32, 0x391f5e6b#32, 0xf9405ff9#32, 0xf9424675#32,
      0xf9000128#32, 0x3953c268#32, 0x911e6260#32, 0xad000700#32, 0xad410940#32,
      0xf9423669#32, 0xad010b00#32, 0x91032122#32, 0xad410321#32, 0xad400f22#32,
      0x391103e8#32, 0x910f6268#32, 0x3913c67f#32, 0xad0102e1#32, 0x3dc13260#32,
      0x3dc13661#32, 0xad000ee2#32, 0x3dc12e62#32, 0xad0406c0#32, 0x3dc13a60#32,
      0x3d801ec2#32, 0x3ccc8122#32, 0x3d802ac0#32, 0xad400500#32, 0xad0f86c0#32,
      0x3ccd8120#32, 0x3cca8121#32, 0xad1982c2#32, 0x3ccb8122#32, 0x3d811ec1#32,
      0x3d8122c2#32, 0x94000000#32, 0xad400700#32, 0x91196268#32, 0x911a6269#32,
      0x3dc02ac3#32, 0x391e0660#32, 0x91196260#32, 0xaa1903e1#32, 0xf9039e75#32,
      0xad000500#32, 0xad410b00#32, 0x3d81de63#32, 0xad010900#32, 0xad4006e0#32,
      0x395103e8#32, 0xad000520#32, 0xad4102e2#32, 0x391e0268#32, 0x911c6268#32,
      0xad010122#32, 0xad4406c0#32, 0x3dc01ec2#32, 0x3d81d660#32, 0x3d81da61#32,
      0xad4f86c0#32, 0x3d81d262#32, 0xad000500#32, 0xad5986c0#32, 0x911b6268#32,
      0xad000500#32, 0x3dc122c0#32, 0x3dc11ec1#32, 0x911be268#32, 0x911003f6#32,
      0xad000101#32, 0x911003e8#32, 0x94000000#32, 0xf94203f5#32, 0xf94207e8#32,
      0xf9420bfc#32, 0xf9420ff7#32, 0xf94213ea#32, 0xf94217f9#32, 0xb10006bf#32,
      0xf9421bf8#32, 0x540017e0#32, 0x912ac3e0#32, 0x9100e2c1#32, 0x52802402#32,
      0xf9004ff7#32, 0xaa0803f6#32, 0xaa0a03f7#32, 0x94000000#32, 0xf9404fe8#32,
      0x9114c260#32, 0x912ac3e1#32, 0x52802402#32, 0xf9027e75#32, 0xf9028276#32,
      0xf902867c#32, 0xf9028a68#32, 0xf9028e77#32, 0xf9029279#32, 0xf9029678#32,
      0x94000000#32, 0xf9421268#32, 0x9113e269#32, 0xf9420e60#32, 0xf9032a69#32,
      0xf9401108#32, 0xd63f0100#32, 0xf94053f8#32, 0xf903c660#32, 0xf903ca61#32,
      0x17fffdcb#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x108, kind := .call26,
        target := .sym "_RNvMNtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB2_11IdentityKey15is_same_account" false,
        addend := 0 },
      { offset := 0x198, kind := .call26,
        target := .sym "_RNvNtCsaH01afIOROt_18libsignal_protocol7ratchet22initialize_bob_session" false,
        addend := 0 },
      { offset := 0x1d8, kind := .call26,
        target := .sym "memcpy" false,
        addend := 0 },
      { offset := 0x208, kind := .call26,
        target := .sym "memcpy" false,
        addend := 0 }
    ] }

theorem b14Win1028Atom_ok : checkSubCodeAtom bug14MdpAtom b14Win1028Atom 0x1028 = true := by
  rfl_kernel

@[expose] def b14Win1268Atom : CodeAtom :=
  { id := { unit := "__prekey_reject_b14", idx := 0x1268 }, align := 4
    bytes := [
      0xb94ab7e8#32, 0x912ac3ec#32, 0x912543ed#32, 0xb8401189#32, 0xf94577ea#32,
      0x3cc08180#32, 0xb80031a8#32, 0x396bc3e8#32, 0x3cc28181#32, 0xb90953e9#32,
      0x2a0903e9#32, 0xf9405fec#32, 0x391023e8#32, 0xb84031a8#32, 0xf9456beb#32,
      0xf90203ea#32, 0xf94567ea#32, 0xb9000189#32, 0x910f3e69#32, 0xb8003188#32,
      0x910b226c#32, 0xf80e718a#32, 0xf94203e8#32, 0x395023ea#32, 0x3c8d7180#32,
      0xf80ef18b#32, 0x3c8f7181#32, 0xf9000128#32, 0x390f5e6a#32, 0xb40000bc#32,
      0xf9406fe0#32, 0xaa1c03e1#32, 0x52800022#32, 0x94000000#32, 0xb40000b7#32,
      0xaa1503e0#32, 0xaa1703e1#32, 0x52800022#32, 0x94000000#32, 0xf94067e1#32,
      0xb4000081#32, 0xf9404fe0#32, 0x52800022#32, 0x94000000#32, 0xf9423668#32,
      0xf9404909#32, 0xb40103e9#32, 0xf9420269#32, 0xb940a101#32, 0xf941fe60#32,
      0xf9400d28#32, 0xd63f0100#32, 0xf9027e60#32, 0xf9028261#32, 0x17fffd7a#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x84, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
        addend := 0 },
      { offset := 0x98, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
        addend := 0 },
      { offset := 0xac, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
        addend := 0 }
    ] }

theorem b14Win1268Atom_ok : checkSubCodeAtom bug14MdpAtom b14Win1268Atom 0x1268 = true := by
  rfl_kernel

@[expose] def b14Win156cAtom : CodeAtom :=
  { id := { unit := "__prekey_reject_b14", idx := 0x156c }, align := 4
    bytes := [
      0x52800028#32, 0xb1000d5f#32, 0x39000308#32, 0x54000101#32, 0xf9406bfb#32,
      0x52800088#32, 0x39000368#32, 0x92800048#32, 0xf9000288#32, 0x52800088#32,
      0x140007f8#32, 0xf9405fe0#32, 0x2a1c03e8#32, 0x2a1b03e9#32, 0xaa1703f8#32,
      0xaa088137#32, 0xaa0a03f6#32, 0xb3607f58#32, 0x94000000#32, 0xb1000adf#32,
      0x54000121#32, 0xf941c668#32, 0xf9419a79#32, 0x2a1b03fc#32, 0xf94073ea#32,
      0xaa1803fb#32, 0xf90067e8#32, 0xd348fee8#32, 0x14000007#32, 0xf94073ea#32,
      0xb378deb9#32, 0xd348fee8#32, 0x2a1b03fc#32, 0xaa1803fb#32, 0xd360fd4c#32,
      0xb378dd1c#32, 0x52800028#32, 0xb1000adf#32, 0x390e4268#32, 0xf94067e8#32,
      0xf9012a76#32, 0xf9012e7c#32, 0xf901327b#32, 0xb9026a6a#32, 0xb9026e6c#32,
      0xf9013a79#32, 0xf9013e68#32, 0x54000641#32, 0x5280006a#32, 0x91096268#32,
      0x910a626b#32, 0x390f33ea#32, 0xa947266a#32, 0x3dc00100#32, 0xb9401108#32,
      0x910e43f6#32, 0xf901f7ff#32, 0xf901e3e9#32, 0x910f33e9#32, 0x3d800160#32,
      0xaa1303eb#32, 0xb902aa68#32, 0x910f03e8#32, 0xf901ebe9#32, 0xf9404269#32,
      0xf901f3e8#32, 0xf84f8d68#32, 0xf901efea#32, 0xf9005fea#32, 0x3941c14a#32,
      0xb100051f#32, 0xf9004fe9#32, 0x52800109#32, 0xd1006168#32, 0xb900d3ea#32,
      0xf901fbe9#32, 0xf9001feb#32, 0xa90723f9#32, 0xf901ffff#32, 0x540037e0#32,
      0xf940867a#32, 0xb9424268#32, 0xb900e3e8#32, 0xb4000afa#32, 0xf9408275#32,
      0x94000000#32, 0xaa1a03e0#32, 0x52800021#32, 0x94000000#32, 0x912543f7#32,
      0xb400ff40#32, 0xaa1503e1#32, 0xaa1a03e2#32, 0xaa0003fc#32, 0x94000000#32,
      0x9108c3fb#32, 0x1400004d#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x48, kind := .call26,
        target := .atom CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvNtCsaH01afIOROt_18libsignal_protocol7session19process_prekey_impl0ECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId 0,
        addend := 0 },
      { offset := 0x154, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
        addend := 0 },
      { offset := 0x160, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false,
        addend := 0 },
      { offset := 0x178, kind := .call26,
        target := .sym "memcpy" false,
        addend := 0 }
    ] }

theorem b14Win156cAtom_ok : checkSubCodeAtom bug14MdpAtom b14Win156cAtom 0x156c = true := by
  rfl_kernel

@[expose] def b14Win1820Atom : CodeAtom :=
  { id := { unit := "__prekey_reject_b14", idx := 0x1820 }, align := 4
    bytes := [
      0xf9409279#32, 0xb4000199#32, 0xf9408e75#32, 0x94000000#32, 0xaa1903e0#32,
      0x52800021#32, 0x94000000#32, 0xb400f460#32, 0xaa1503e1#32, 0xaa1903e2#32,
      0xf90053e0#32, 0x94000000#32, 0x14000003#32, 0x52800028#32, 0xf90053e8#32,
      0xf9006ff9#32, 0xf9409e79#32, 0xb4000199#32, 0xf9409a75#32, 0x94000000#32,
      0xaa1903e0#32, 0x52800021#32, 0x94000000#32, 0xb400f260#32, 0xaa1503e1#32,
      0xaa1903e2#32, 0xf9002be0#32, 0x94000000#32, 0x14000003#32, 0x52800028#32,
      0xf9002be8#32, 0xf940c668#32, 0xb9424669#32, 0xf90043fa#32, 0xf90037fc#32,
      0xb100051f#32, 0xb9005fe9#32, 0x54000200#32, 0x911003e0#32, 0x91062261#32,
      0x94000000#32, 0x3cc982c0#32, 0x3cca82c1#32, 0x3ccb82c2#32, 0xf94203e8#32,
      0xad0106e0#32, 0x3ccc82c0#32, 0x3cc782c1#32, 0xf90027e8#32, 0xad0202e2#32,
      0x3cc882c0#32, 0xad0002e1#32, 0x14000002#32, 0xf90027e8#32, 0xf940aa7c#32,
      0xf90033f9#32, 0xb40004bc#32, 0x52800d08#32, 0xf940a678#32, 0x9b087f95#32,
      0x94000000#32, 0xaa1503e0#32, 0x52800101#32, 0x94000000#32, 0xb400eda0#32,
      0x52800d08#32, 0xaa0003f9#32, 0xaa1f03f5#32, 0x9b087f96#32, 0xaa1c03f7#32,
      0xaa1803e1#32, 0xeb1502df#32, 0x540002c0#32, 0x911003e0#32, 0xd10006f7#32,
      0x9101a038#32, 0x8b15033a#32, 0x94000000#32, 0x910e43e8#32, 0x9101a2b5#32,
      0xaa1803e1#32, 0xad450500#32, 0x3dc03102#32, 0x3d801742#32, 0xad018740#32,
      0xad440d01#32, 0x3dc01d00#32, 0xf94233e8#32, 0xad000740#32, 0xf9003348#32,
      0x3d800b43#32, 0xb5fffd97#32, 0x14000002#32, 0x52800119#32, 0xf940fa68#32,
      0xb100051f#32, 0x54000260#32, 0xb9420a69#32, 0xb9420e68#32, 0xf941027a#32,
      0x290623e9#32, 0xb9421a68#32, 0xb9002fe8#32, 0xb40001da#32, 0xf940fe75#32,
      0x94000000#32, 0xaa1a03e0#32, 0x52800021#32, 0x94000000#32, 0xb400e740#32,
      0xaa1503e1#32, 0xaa1a03e2#32, 0xf90013e0#32, 0x94000000#32, 0x14000005#32,
      0x9280001a#32, 0x14000005#32, 0x52800028#32, 0xf90013e8#32, 0xf9410a68#32,
      0xf9000fe8#32, 0xf9411268#32, 0xb100051f#32, 0x54000200#32, 0xf9411a76#32,
      0xb9423a68#32, 0xb90017e8#32, 0xb40001d6#32, 0xf9411675#32, 0x94000000#32,
      0xaa1603e0#32, 0x52800021#32, 0x94000000#32, 0xb400e5c0#32, 0xaa1503e1#32,
      0xaa1603e2#32, 0xf90007e0#32, 0x94000000#32, 0x14000005#32, 0x92800016#32,
      0x14000003#32, 0x52800028#32, 0xf90007e8#32, 0xf940b678#32, 0xfd412668#32,
      0xf90023fc#32, 0xb40001b8#32, 0xf940b275#32, 0x94000000#32, 0xaa1803e0#32,
      0x52800021#32, 0x94000000#32, 0xb400e300#32, 0xaa1503e1#32, 0xaa1803e2#32,
      0xaa0003f7#32, 0xaa1a03fc#32, 0x94000000#32, 0x14000003#32, 0xaa1a03fc#32,
      0x52800037#32, 0xf940c27a#32, 0xb40001ba#32, 0xf940be7b#32, 0x94000000#32,
      0xaa1a03e0#32, 0x52800021#32, 0x94000000#32, 0xb400dfe0#32, 0xaa1b03e1#32,
      0xaa1a03e2#32, 0xaa0003f5#32, 0x94000000#32, 0x9108c3fb#32, 0x14000002#32,
      0x52800035#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0xc, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
        addend := 0 },
      { offset := 0x18, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false,
        addend := 0 },
      { offset := 0x2c, kind := .call26,
        target := .sym "memcpy" false,
        addend := 0 },
      { offset := 0x4c, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
        addend := 0 },
      { offset := 0x58, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false,
        addend := 0 },
      { offset := 0x6c, kind := .call26,
        target := .sym "memcpy" false,
        addend := 0 },
      { offset := 0xa0, kind := .call26,
        target := .atom CryptoVerification.BugInjection.MutantAtoms.rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId 0,
        addend := 0 },
      { offset := 0xf0, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
        addend := 0 },
      { offset := 0xfc, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false,
        addend := 0 },
      { offset := 0x134, kind := .call26,
        target := .atom CryptoVerification.BugInjection.MutantAtoms.rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId 0,
        addend := 0 },
      { offset := 0x1a4, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
        addend := 0 },
      { offset := 0x1b0, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false,
        addend := 0 },
      { offset := 0x1c4, kind := .call26,
        target := .sym "memcpy" false,
        addend := 0 },
      { offset := 0x204, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
        addend := 0 },
      { offset := 0x210, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false,
        addend := 0 },
      { offset := 0x224, kind := .call26,
        target := .sym "memcpy" false,
        addend := 0 },
      { offset := 0x250, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
        addend := 0 },
      { offset := 0x25c, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false,
        addend := 0 },
      { offset := 0x274, kind := .call26,
        target := .sym "memcpy" false,
        addend := 0 },
      { offset := 0x290, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
        addend := 0 },
      { offset := 0x29c, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false,
        addend := 0 },
      { offset := 0x2b0, kind := .call26,
        target := .sym "memcpy" false,
        addend := 0 }
    ] }

theorem b14Win1820Atom_ok : checkSubCodeAtom bug14MdpAtom b14Win1820Atom 0x1820 = true := by
  rfl_kernel

@[expose] def b14Win1ae0Atom : CodeAtom :=
  { id := { unit := "__prekey_reject_b14", idx := 0x1ae0 }, align := 4
    bytes := [
      0x912543e9#32, 0x912ac3e8#32, 0xf90583f9#32, 0xad410520#32, 0xf9058bf8#32,
      0xf9058ff7#32, 0xf90593f8#32, 0x3c8b8100#32, 0x3c8c8101#32, 0xad420520#32,
      0xf90597fa#32, 0xf9059bf5#32, 0x3c8d8100#32, 0x3c8e8101#32, 0xad400520#32,
      0xf94037e9#32, 0xf9059ffa#32, 0xf905d7fc#32, 0x3c898100#32, 0x3c8a8101#32,
      0xf94043e8#32, 0xf9055fe9#32, 0xf94053e9#32, 0xf9055be8#32, 0xf90563e8#32,
      0xf9406fe8#32, 0xf9056be9#32, 0xf9402be9#32, 0xf90567e8#32, 0xf9056fe8#32,
      0xf94033e8#32, 0xf90577e9#32, 0xf90573e8#32, 0xf9057be8#32, 0xa94423e9#32,
      0xf905dffc#32, 0xf905eff6#32, 0xf905a3e8#32, 0xf94013e8#32, 0xf9057fe9#32,
      0xf90587e9#32, 0xf905dbe8#32, 0x294623e9#32, 0xf905f7f6#32, 0xfd0603e8#32,
      0xb90bc7e8#32, 0xf9400fe8#32, 0xb90bc3e9#32, 0xb940e3e9#32, 0xf905e7e8#32,
      0xb9402fe8#32, 0x7100013f#32, 0xb90bfbe9#32, 0xb90bd3e8#32, 0xf94007e8#32,
      0xf905f3e8#32, 0xb94017e8#32, 0xb90bf3e8#32, 0x52800048#32, 0x1a890108#32,
      0xb9405fe9#32, 0xb90bffe9#32, 0xb940d3e9#32, 0x6b09011f#32, 0x54000a81#32,
      0xf941e3e2#32, 0x394f33e5#32, 0x910a43e0#32, 0xf9404fe3#32, 0xf9405fe4#32,
      0x912ac3e1#32, 0x2a1f03e6#32, 0x94000000#32, 0xf9414be8#32, 0xf94063fa#32,
      0xb100091f#32, 0x54008561#32, 0x90000008#32, 0x910e43f9#32, 0xf9400108#32,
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

theorem b14Win1ae0Atom_ok : checkSubCodeAtom bug14MdpAtom b14Win1ae0Atom 0x1ae0 = true := by
  rfl_kernel

@[expose] def b14Win1d0cAtom : CodeAtom :=
  { id := { unit := "__prekey_reject_b14", idx := 0x1d0c }, align := 4
    bytes := [
      0x911003e0#32, 0x912ac3e1#32, 0x52802b02#32, 0x94000000#32, 0xf9403fe0#32,
      0x911003e1#32, 0x94000000#32, 0x92800037#32, 0x140005c6#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0xc, kind := .call26,
        target := .sym "memcpy" false,
        addend := 0 },
      { offset := 0x18, kind := .call26,
        target := .sym "_RNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord17set_session_state" false,
        addend := 0 }
    ] }

theorem b14Win1d0cAtom_ok : checkSubCodeAtom bug14MdpAtom b14Win1d0cAtom 0x1d0c = true := by
  rfl_kernel

@[expose] def b14Win3444Atom : CodeAtom :=
  { id := { unit := "__prekey_reject_b14", idx := 0x3444 }, align := 4
    bytes := [
      0xf941fff8#32, 0xf941fbf6#32, 0xb40000f8#32, 0xaa1603f5#32, 0xaa1503e0#32,
      0x94000000#32, 0xf1000718#32, 0x9100c2b5#32, 0x54ffff81#32, 0xf941f7e8#32,
      0xb40000c8#32, 0x8b080508#32, 0xaa1603e0#32, 0x52800102#32, 0xd37ced01#32,
      0x94000000#32, 0x3cc6c360#32, 0xb942afe8#32, 0xb1000aff#32, 0xb9429bf6#32,
      0x3d801360#32, 0xb90283e8#32, 0x540001e1#32, 0xb94283e8#32, 0x3dc01360#32,
      0x910a1269#32, 0xa949aa60#32, 0xb9028276#32, 0xb9029668#32, 0xf9403be1#32,
      0xf94067e2#32, 0x3d800120#32, 0xf9401548#32, 0xd63f0100#32, 0xf9016660#32,
      0xf9016a61#32, 0x17fff2e3#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x14, kind := .call26,
        target := .atom CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId 0,
        addend := 0 },
      { offset := 0x3c, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
        addend := 0 }
    ] }

theorem b14Win3444Atom_ok : checkSubCodeAtom bug14MdpAtom b14Win3444Atom 0x3444 = true := by
  rfl_kernel

@[expose] def b14Win3554Atom : CodeAtom :=
  { id := { unit := "__prekey_reject_b14", idx := 0x3554 }, align := 4
    bytes := [
      0xad4b0760#32, 0x52800028#32, 0xb943b3e9#32, 0xf9000297#32, 0xb9000a96#32,
      0x3c80c280#32, 0x3c81c281#32, 0xb9002e89#32, 0x390b0268#32, 0x913243ff#32,
      0xa9464ff4#32, 0xa94557f6#32, 0xa9445ff8#32, 0xa94367fa#32, 0xa9426ffc#32,
      0xa9417bfd#32, 0x6cc723e9#32, 0xd65f03c0#32
    ].flatMap leBytes32
    relocs := [] }

theorem b14Win3554Atom_ok : checkSubCodeAtom bug14MdpAtom b14Win3554Atom 0x3554 = true := by
  rfl_kernel

@[expose] def b14Win359cAtom : CodeAtom :=
  { id := { unit := "__prekey_reject_b14", idx := 0x359c }, align := 4
    bytes := [
      0xf100051f#32, 0x540002c9#32
    ].flatMap leBytes32
    relocs := [] }

theorem b14Win359cAtom_ok : checkSubCodeAtom bug14MdpAtom b14Win359cAtom 0x359c = true := by
  rfl_kernel

@[expose] def b14Win35f8Atom : CodeAtom :=
  { id := { unit := "__prekey_reject_b14", idx := 0x35f8 }, align := 4
    bytes := [
      0x3912c27f#32, 0xf9421268#32, 0xf9420e60#32, 0xf9400d08#32, 0xd63f0100#32,
      0xf9027e60#32, 0xf9028261#32, 0x17fff44d#32
    ].flatMap leBytes32
    relocs := [] }

theorem b14Win35f8Atom_ok : checkSubCodeAtom bug14MdpAtom b14Win35f8Atom 0x35f8 = true := by
  rfl_kernel

end BugInjection.Proofs.Computational.PrekeyReject.Bug14Atoms
