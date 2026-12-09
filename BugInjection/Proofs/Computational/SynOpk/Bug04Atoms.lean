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
# Literal Sub-Atom Windows & Twin Proofs for `Synthetic/Bug04` (`SynOpk.Bug04Atoms`)

Exports `bug04OuterAtom` (536 B), `bug04MdpAtom`, twin proofs for `drop_glue<process_prekey_impl>`
and `drop_glue<SignalProtocolError>` (+ jump table), the 3 `.rodata` atoms touched on the fresh Bob
PQXDH path (`cst16+0x20`, `cst16+0x30`, `lanon.89`), and the 25 explicit literal sub-atom windows
(`b04Win*Atom`) with `rfl_kernel` `checkSubCodeAtom` proofs covering `Synthetic/Bug04`'s OPK-keep
path.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.SynOpk.Bug04Atoms

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64 (leBytes32)
open AtomSep.ObjLink (AtomId CodeAtom ObjDataAtom)
open LibsignalBinary.Proofs.Cli.AutoCliTransfer (PlRemap checkTwinCodeAtom checkTwinDataAtom)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (checkSubCodeAtom)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  dropGlueProcessPrekeyImplAtom handshakeDropGlueSpeAtom handshakeDropGlueSpeJtAtom
)

abbrev bug04OuterAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekeyAtom

abbrev bug04MdpAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtom

abbrev bug04WakerVtId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_1AtomId

abbrev bug04TryDecryptId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtomId

abbrev bug04ChainCloneId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId

abbrev bug04DropSsId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId

abbrev bug04DropSpeAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom

abbrev bug04DropSpeId : AtomId := bug04DropSpeAtom.id

abbrev bug04DropSpeJtAtom : ObjDataAtom :=
  CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom

abbrev bug04DropPpiAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvNtCsaH01afIOROt_18libsignal_protocol7session19process_prekey_impl0ECsluRIhIFoUaA_23libsignal_cli_handshakeAtom

abbrev bug04DropPpiId : AtomId := bug04DropPpiAtom.id

abbrev bug04Cst16Off20Atom : ObjDataAtom :=
  CryptoVerification.BugInjection.MutantAtoms.cst16_off20Atom

abbrev bug04Cst16Off20Id : AtomId := bug04Cst16Off20Atom.id

abbrev bug04Cst16Off30Atom : ObjDataAtom :=
  CryptoVerification.BugInjection.MutantAtoms.cst16_off30Atom

abbrev bug04Cst16Off30Id : AtomId := bug04Cst16Off30Atom.id

abbrev bug04Lanon89Atom : ObjDataAtom :=
  CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_89Atom

abbrev bug04Lanon89Id : AtomId := bug04Lanon89Atom.id

@[expose] def bug04DropSpeRemap : PlRemap :=
  { atoms := [
      (handshakeDropGlueSpeAtom.id, .atom bug04DropSpeId 0),
      (handshakeDropGlueSpeJtAtom.id, .atom bug04DropSpeJtAtom.id 0)
    ] }

theorem bug04DropSpeAtom_twin_ok :
    checkTwinCodeAtom bug04DropSpeRemap bug04DropSpeAtom handshakeDropGlueSpeAtom = true := by
  rfl_kernel

theorem bug04DropSpeJtAtom_twin_ok :
    checkTwinDataAtom bug04DropSpeRemap bug04DropSpeJtAtom handshakeDropGlueSpeJtAtom = true := by
  rfl_kernel

@[expose] def b04Win0000Atom : CodeAtom :=
  { id := { unit := "__syn_opk_b04", idx := 0x0000 }, align := 4
    bytes := [
      0x6db923e9#32, 0xa9017bfd#32, 0xa9026ffc#32, 0xa90367fa#32, 0xa9045ff8#32,
      0xa90557f6#32, 0xa9064ff4#32, 0x910043fd#32, 0xd13183ff#32, 0xf90003ff#32,
      0xaa0203fc#32, 0xaa0103f3#32, 0x394ab028#32, 0xaa0003f9#32, 0x910d83f8#32,
      0x9108c3fa#32, 0x7100111f#32, 0x5400012c#32, 0x7100091f#32, 0x912483fb#32,
      0x540002ed#32, 0x71000d1f#32, 0x54000621#32, 0xf9415a60#32, 0xf9415e61#32,
      0x14000022#32, 0x7100151f#32, 0x54000b60#32, 0x7100191f#32, 0x54000cc1#32,
      0xf9416660#32, 0xf9416a61#32, 0xf9400c29#32, 0x910f43e8#32, 0xaa1c03e1#32,
      0xd63f0120#32, 0xf941ebf7#32, 0xb1000eff#32, 0x54001101#32, 0x92800048#32,
      0xf9000328#32, 0x528000c8#32, 0x14000cf6#32, 0x3501a8a8#32, 0xad400660#32,
      0x3dc01a63#32, 0xf9400661#32, 0xf9400e60#32, 0x3d803663#32, 0xad038660#32,
      0xad410a60#32, 0xad048a60#32, 0xad420a61#32, 0x9e660008#32, 0xad058a61#32,
      0xf9400d08#32, 0xd63f0100#32, 0xf9015a60#32, 0xf9015e61#32, 0xf9400c29#32,
      0x910f43e8#32, 0xaa1c03e1#32, 0x910f43f5#32, 0xd63f0120#32, 0xf941ebf4#32,
      0xb1000e9f#32, 0x540002e1#32, 0x92800048#32, 0xf9000328#32, 0x52800068#32,
      0x14000cda#32
    ].flatMap leBytes32
    relocs := [] }

theorem b04Win0000Atom_ok : checkSubCodeAtom bug04MdpAtom b04Win0000Atom 0x0000 = true := by
  rfl_kernel

@[expose] def b04Win0164Atom : CodeAtom :=
  { id := { unit := "__syn_opk_b04", idx := 0x0164 }, align := 4
    bytes := [
      0x3cc84300#32, 0x3cc94301#32, 0x9103e3e0#32, 0xb94407e8#32, 0xb943e3f6#32,
      0x9100e2a1#32, 0xf941eff7#32, 0x52802702#32, 0xad000740#32, 0xb90253e8#32,
      0x94000000#32, 0xf9415e78#32, 0xf9415a75#32, 0xf9400308#32, 0xb4000068#32,
      0xaa1503e0#32, 0xd63f0100#32, 0xf9400701#32, 0xb4000081#32, 0xf9400b02#32,
      0xaa1503e0#32, 0x94000000#32, 0xb1000a9f#32, 0x540011c1#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x28, kind := .call26, target := .sym "memcpy" false, addend := 0 },
      { offset := 0x54, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }
    ] }

theorem b04Win0164Atom_ok : checkSubCodeAtom bug04MdpAtom b04Win0164Atom 0x0164 = true := by
  rfl_kernel

@[expose] def b04Win01e0Atom : CodeAtom :=
  { id := { unit := "__syn_opk_b04", idx := 0x01e0 }, align := 4
    bytes := [
      0xf9400c29#32, 0x910f43e8#32, 0xaa1c03e1#32, 0xd63f0120#32, 0xf941ebf7#32,
      0xb1000eff#32, 0x54000101#32, 0x92800048#32, 0xf9000328#32, 0x528000a8#32,
      0x14000c9e#32, 0xf9415a60#32, 0xf9415e61#32, 0x14000043#32, 0xf9415e74#32,
      0x3cc7c300#32, 0x3cc8c301#32, 0xb943ffe9#32, 0xb943dbf6#32, 0xf9415a75#32,
      0xf9400288#32, 0xad050740#32, 0xb902f3e9#32, 0xb4000068#32, 0xaa1503e0#32,
      0xd63f0100#32, 0xf9400681#32, 0xb4000081#32, 0xf9400a82#32, 0xaa1503e0#32,
      0x94000000#32, 0xb1000aff#32, 0x540010e1#32, 0xb9429a68#32, 0x7100091f#32,
      0x540004c0#32, 0x910a6268#32, 0x910ac269#32, 0x3dc00100#32, 0xb9401108#32,
      0x3d800120#32, 0xb9001128#32, 0xb942ba68#32, 0x360003c8#32, 0xa94ca260#32,
      0xf9403a69#32, 0xb942be61#32, 0xb942c262#32, 0x9102a123#32, 0xf9401508#32,
      0xd63f0100#32, 0xf9016660#32, 0xf9016a61#32, 0x17ffff73#32, 0xf9416a74#32,
      0x3cc7c300#32, 0x3cc8c301#32, 0xb943ffe9#32, 0xb943dbf6#32, 0xf9416675#32,
      0xf9400288#32, 0xad068740#32, 0xb90323e9#32, 0xb4000068#32, 0xaa1503e0#32,
      0xd63f0100#32, 0xf9400681#32, 0xb4000081#32, 0xf9400a82#32, 0xaa1503e0#32,
      0x94000000#32, 0xb1000aff#32, 0x54000c21#32, 0xa948a260#32, 0x91038262#32,
      0xf9403e61#32, 0xf9401108#32, 0xd63f0100#32, 0xf9015a60#32, 0xf9015e61#32,
      0xf9400c29#32, 0x910f43e8#32, 0xaa1c03e1#32, 0xd63f0120#32, 0xf941ebf7#32,
      0xb1000eff#32, 0x540000a1#32, 0x92800048#32, 0xf9000328#32, 0x528000e8#32,
      0x14000c4e#32, 0xf9415e74#32, 0x3cc7c300#32, 0x3cc8c301#32, 0xb943ffe9#32,
      0xb943dbf6#32, 0xf9415a75#32, 0xf9400288#32, 0xad080740#32, 0xb90353e9#32,
      0xb4000068#32, 0xaa1503e0#32, 0xd63f0100#32, 0xf9400681#32, 0xb4000081#32,
      0xf9400a82#32, 0xaa1503e0#32, 0x94000000#32, 0xb1000aff#32, 0x54000501#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x78, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x118, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x1ac, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }
    ] }

theorem b04Win01e0Atom_ok : checkSubCodeAtom bug04MdpAtom b04Win01e0Atom 0x01e0 = true := by
  rfl_kernel

@[expose] def b04Win0398Atom : CodeAtom :=
  { id := { unit := "__syn_opk_b04", idx := 0x0398 }, align := 4
    bytes := [
      0xaa1303e0#32, 0xf84f8c08#32, 0x91063009#32, 0xb9419c0a#32, 0x3dc00120#32,
      0xb9418816#32, 0xb100051f#32, 0xb90373ea#32, 0x3d800300#32, 0x54000040#32,
      0x94000000#32, 0xa94ed275#32, 0xb40003b4#32, 0x910022b7#32, 0x14000004#32,
      0xf1000694#32, 0x910062f7#32, 0x54000300#32, 0xf85f82e1#32, 0xb4ffff81#32,
      0xf94002e0#32, 0x52800022#32, 0x94000000#32, 0x17fffff8#32, 0xb100069f#32,
      0x91038275#32, 0x54000580#32, 0xad400740#32, 0x9103d269#32, 0xb94253e8#32,
      0x91046260#32, 0x9103e3e1#32, 0x52802702#32, 0xb900f276#32, 0x3c8f4260#32,
      0xb9011668#32, 0x3d800521#32, 0x94000000#32, 0x14000025#32, 0x910cc3e8#32,
      0x14000014#32, 0xf9407268#32, 0xb4001548#32, 0x8b080508#32, 0xaa1503e0#32,
      0x52800102#32, 0xd37df101#32, 0x94000000#32, 0x92800037#32, 0x14000c01#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x28, kind := .call26, target := .atom bug04DropSsId 0, addend := 0 },
      { offset := 0x58, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x94, kind := .call26, target := .sym "memcpy" false, addend := 0 },
      { offset := 0xbc, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }
    ] }

theorem b04Win0398Atom_ok : checkSubCodeAtom bug04MdpAtom b04Win0398Atom 0x0398 = true := by
  rfl_kernel

@[expose] def b04Win04b0Atom : CodeAtom :=
  { id := { unit := "__syn_opk_b04", idx := 0x04b0 }, align := 4
    bytes := [
      0x90000008#32, 0xaa1f03f4#32, 0x52800117#32, 0x3dc00100#32, 0x3d803e60#32,
      0x3dc01e60#32, 0x3cca8261#32, 0x910de27a#32, 0xf9404268#32, 0x3ccb8262#32,
      0xa90e5e74#32, 0x3d80ae60#32, 0x3cc98260#32, 0xf9016268#32, 0xad168660#32,
      0x3ccc8260#32, 0xf9016675#32, 0xad178262#32, 0x390de27f#32, 0x3dc0b260#32,
      0xf9415a68#32, 0x52800023#32, 0xf9415e61#32, 0xf9416a60#32, 0xf9416e69#32,
      0x3d80ca60#32, 0x91032102#32, 0xad570660#32, 0xf9018a68#32, 0xf9018e61#32,
      0xf9019a60#32, 0xad1a0660#32, 0x3dc0c260#32, 0xf9019e69#32, 0x3d80da60#32,
      0xf901ba62#32, 0xf9401928#32, 0xd63f0100#32, 0xf901c260#32, 0xf901c661#32,
      0xf9400c29#32, 0x910f43e8#32, 0xaa1c03e1#32, 0xd63f0120#32, 0xf941ebf4#32,
      0xb1000e9f#32, 0x54000061#32, 0x52800068#32, 0x140003cc#32, 0x910d83e8#32,
      0xa90bf3fa#32, 0xf941c67a#32, 0x7847d118#32, 0xb8479117#32, 0xf941f3e8#32,
      0x394f63fc#32, 0x394f7ff6#32, 0xf941fbfb#32, 0xa90d23f9#32, 0xb943ebe8#32,
      0xf941fff9#32, 0xf941c275#32, 0xf90073e8#32, 0xb943efe8#32, 0xf90067e8#32,
      0xf9400348#32, 0xb4000068#32, 0xaa1503e0#32, 0xd63f0100#32, 0xf9400741#32,
      0xb4000081#32, 0xf9400b42#32, 0xaa1503e0#32, 0x94000000#32, 0xb1000a9f#32,
      0x54000341#32, 0x3600063c#32, 0xad598662#32, 0x910e026b#32, 0xf941aa76#32,
      0xf941ae74#32, 0x912483fb#32, 0x3dc0da60#32, 0xf9418a68#32, 0xf9418e69#32,
      0xf941926a#32, 0xf9419675#32, 0xf90067eb#32, 0x91136a6b#32, 0xf9020a76#32,
      0xf9020e74#32, 0x3d810a60#32, 0x3d810e61#32, 0x3d811262#32, 0xf9023e68#32,
      0xf9024269#32, 0xf902466a#32, 0xf9024a75#32, 0xf90053eb#32, 0x39136a7f#32,
      0x1400003c#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x0, kind := .adrpHi21, target := .atom bug04Cst16Off20Id 0, addend := 0 },
      { offset := 0xc, kind := .ldst128Lo12, target := .atom bug04Cst16Off20Id 0, addend := 0 },
      { offset := 0x124, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }
    ] }

theorem b04Win04b0Atom_ok : checkSubCodeAtom bug04MdpAtom b04Win04b0Atom 0x04b0 = true := by
  rfl_kernel

@[expose] def b04Win0680Atom : CodeAtom :=
  { id := { unit := "__syn_opk_b04", idx := 0x0680 }, align := 4
    bytes := [
      0xf9400c29#32, 0x910f43e8#32, 0xaa1c03e1#32, 0xd63f0120#32, 0x394f43f4#32,
      0x71000a9f#32, 0x54001481#32, 0x528000c8#32, 0x140001d1#32, 0xf9418e75#32,
      0x910f43e8#32, 0xaa1503e0#32, 0x94000000#32, 0x394062a8#32, 0xf941ebfc#32,
      0xd28000c9#32, 0xf941effb#32, 0xb943e3ea#32, 0xf2f00009#32, 0x390fa3e8#32,
      0xb943e7ec#32, 0xd348ff88#32, 0xf941f7f8#32, 0x91001934#32, 0x912a03e9#32,
      0x14000386#32, 0x92800037#32, 0x14000b5d#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x30, kind := .call26,
        target := .sym "_RNvXs4_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core5clone5Clone5clone" false, addend := 0 }
    ] }

theorem b04Win0680Atom_ok : checkSubCodeAtom bug04MdpAtom b04Win0680Atom 0x0680 = true := by
  rfl_kernel

@[expose] def b04Win0730Atom : CodeAtom :=
  { id := { unit := "__syn_opk_b04", idx := 0x0730 }, align := 4
    bytes := [
      0x3913667f#32, 0x9102a100#32, 0xf9022a68#32, 0xf9022e69#32, 0xf902326a#32,
      0xf9023675#32, 0xad1f0660#32, 0x3d810262#32, 0x3943c119#32, 0x94000000#32,
      0xaa0003fa#32, 0xaa0103f7#32, 0x910f43e8#32, 0xaa1503e0#32, 0x2a1903e1#32,
      0xaa1a03e2#32, 0xaa1703e3#32, 0x94000000#32, 0xf941ebfc#32, 0xb400027c#32,
      0xf941effb#32, 0xd28000c8#32, 0xd360ff96#32, 0xf2f00008#32, 0xd360ff74#32,
      0x91003909#32, 0xb40000f7#32, 0xaa1a03e0#32, 0xaa1703e1#32, 0x52800022#32,
      0xaa0903f5#32, 0x94000000#32, 0xaa1503e9#32, 0xaa1f03f8#32, 0xaa1f03f5#32,
      0xf9405ffa#32, 0xf94053f7#32, 0x14000331#32, 0x394f63e8#32, 0x360007a8#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x24, kind := .call26,
        target := .sym "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serialize" false, addend := 0 },
      { offset := 0x44, kind := .call26,
        target := .sym "_RNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord24promote_matching_session" false, addend := 0 },
      { offset := 0x7c, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }
    ] }

theorem b04Win0730Atom_ok : checkSubCodeAtom bug04MdpAtom b04Win0730Atom 0x0730 = true := by
  rfl_kernel

@[expose] def b04Win0840Atom : CodeAtom :=
  { id := { unit := "__syn_opk_b04", idx := 0x0840 }, align := 4
    bytes := [
      0xf9400c29#32, 0x910f43e8#32, 0xaa1c03e1#32, 0xf90063fc#32, 0xd63f0120#32,
      0xf941ebfc#32, 0xb1000b9f#32, 0x54001221#32, 0x52800088#32, 0x14000160#32,
      0xf9427260#32, 0xf9427661#32, 0xf9400c29#32, 0x912a03e8#32, 0xaa1c03e1#32,
      0xd63f0120#32, 0xf94543f6#32, 0xb1000adf#32, 0x540020a1#32, 0x528000a8#32,
      0x14000155#32, 0xf943ba60#32, 0xf943be61#32, 0xf9400c29#32, 0x910f43e8#32,
      0xaa1c03e1#32, 0xd63f0120#32, 0xf941ebe8#32, 0xb1000d1f#32, 0x54000801#32,
      0x528000e8#32, 0x1400014a#32
    ].flatMap leBytes32
    relocs := [] }

theorem b04Win0840Atom_ok : checkSubCodeAtom bug04MdpAtom b04Win0840Atom 0x0840 = true := by
  rfl_kernel

@[expose] def b04Win08c0Atom : CodeAtom :=
  { id := { unit := "__syn_opk_b04", idx := 0x08c0 }, align := 4
    bytes := [
      0xb40000b7#32, 0xaa1a03e0#32, 0xaa1703e1#32, 0x52800022#32, 0x94000000#32,
      0xf9422a68#32, 0x3943c109#32, 0x71000d3f#32, 0x540025e1#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x10, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }
    ] }

theorem b04Win08c0Atom_ok : checkSubCodeAtom bug04MdpAtom b04Win08c0Atom 0x08c0 = true := by
  rfl_kernel

@[expose] def b04Win0928Atom : CodeAtom :=
  { id := { unit := "__syn_opk_b04", idx := 0x0928 }, align := 4
    bytes := [
      0xb8471308#32, 0xb943d7e9#32, 0xf94207ea#32, 0xf9427676#32, 0xf9006bf9#32,
      0xf941f7fb#32, 0xb903bbe8#32, 0x395043e8#32, 0xf94203f9#32, 0xb805b309#32,
      0xf941efe9#32, 0xf941fff8#32, 0x381783a8#32, 0xf941fbe8#32, 0xf9427275#32,
      0xf81703aa#32, 0xa90bf3e9#32, 0xf941f3fc#32, 0xf90073e8#32, 0xf94002c8#32,
      0xb4000068#32, 0xaa1503e0#32, 0xd63f0100#32, 0xf94006c1#32, 0xb4000081#32,
      0xf9400ac2#32, 0xaa1503e0#32, 0x94000000#32, 0x36002eb4#32, 0xd360ff96#32,
      0xf9405fe9#32, 0x39536668#32, 0xd348ff15#32, 0x360056a8#32, 0x140002a8#32,
      0xa90bf3e8#32, 0xf941f7e8#32, 0xb943dbfc#32, 0xa90ce7f4#32, 0xf943be74#32,
      0xb943dff6#32, 0xf941f3fb#32, 0xf90073e8#32, 0xf941fbf8#32, 0xf9400288#32,
      0xf941fff9#32, 0xf943ba75#32, 0xb4000068#32, 0xaa1503e0#32, 0xd63f0100#32,
      0xf9400681#32, 0xb4000081#32, 0xf9400a82#32, 0xaa1503e0#32, 0x94000000#32,
      0xf9405fe8#32, 0xb100091f#32, 0x54003b81#32, 0xf9431e68#32, 0x910f43e0#32,
      0x91138261#32, 0x52802b02#32, 0xb901551c#32, 0xf9422a68#32, 0xf9423675#32,
      0xb940e908#32, 0xb9063268#32, 0x94000000#32, 0x910f43e1#32, 0xaa1503e0#32,
      0x94000000#32, 0xf9422a68#32, 0xf9438661#32, 0xf9404909#32, 0xb940ed15#32,
      0xb940a114#32, 0x294f591c#32, 0xf100013f#32, 0x1a9f07fb#32, 0xb4000081#32,
      0xf9438260#32, 0x52800022#32, 0x94000000#32, 0xf9438e61#32, 0xf90073f5#32,
      0xb4000081#32, 0xf9438a60#32, 0x52800022#32, 0x94000000#32, 0xaa1f03f8#32,
      0xaa1f03f5#32, 0x3913667f#32, 0x92800029#32, 0x1400027b#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x6c, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0xd8, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x10c, kind := .call26, target := .sym "memcpy" false, addend := 0 },
      { offset := 0x118, kind := .call26,
        target := .sym "_RNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord13promote_state" false, addend := 0 },
      { offset := 0x148, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x160, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }
    ] }

theorem b04Win0928Atom_ok : checkSubCodeAtom bug04MdpAtom b04Win0928Atom 0x0928 = true := by
  rfl_kernel

@[expose] def b04Win0aa0Atom : CodeAtom :=
  { id := { unit := "__syn_opk_b04", idx := 0x0aa0 }, align := 4
    bytes := [
      0xa90ce7f4#32, 0xf9427674#32, 0xf941f7e9#32, 0xf941fbe8#32, 0xf941eff5#32,
      0xf941f3f6#32, 0xf941fff8#32, 0xf94203f9#32, 0xf942727b#32, 0xa90da3e9#32,
      0xf9400288#32, 0xf94207e9#32, 0xf9004fe9#32, 0xb4000068#32, 0xaa1b03e0#32,
      0xd63f0100#32, 0xf9400681#32, 0xb4000081#32, 0xf9400a82#32, 0xaa1b03e0#32,
      0x94000000#32, 0xb100079f#32, 0x540037c0#32, 0xf94073e2#32, 0x912a03e8#32,
      0xaa1503e0#32, 0xaa1603e1#32, 0xaa1803e3#32, 0xf90053f7#32, 0xaa1a03fb#32,
      0x94000000#32, 0xf94543e8#32, 0xf94547f6#32, 0xf9454bf4#32, 0xf9454ff7#32,
      0xf94553fa#32, 0xb100091f#32, 0x54003de1#32, 0x52800028#32, 0xf901e276#32,
      0x39136668#32, 0xf901e674#32, 0xf901ea77#32, 0xf901ee7a#32, 0xb40000bc#32,
      0xaa1503e0#32, 0xaa1c03e1#32, 0x52800022#32, 0x94000000#32, 0xf94053f7#32,
      0xf9406fe1#32, 0xaa1b03fa#32, 0xb4000081#32, 0xf94073e0#32, 0x52800022#32,
      0x94000000#32, 0xf94063fc#32, 0x910d83f8#32, 0xb40000b9#32, 0xf9404fe0#32,
      0xaa1903e1#32, 0x52800022#32, 0x94000000#32, 0xf9422a74#32, 0xf8490e95#32,
      0x94000000#32, 0x528002a0#32, 0x52800021#32, 0x94000000#32, 0xb40153c0#32,
      0x90000008#32, 0x91000108#32, 0x52800069#32, 0x3dc00100#32, 0xf840d108#32,
      0x390fc3e9#32, 0x90000009#32, 0xaa0003fb#32, 0xf901f3e0#32, 0x3d800000#32,
      0x3dc00120#32, 0xf800d008#32, 0x528002a8#32, 0xf901f7e8#32, 0x3d801f00#32,
      0xb4013875#32, 0x910f43e0#32, 0x94000000#32, 0xf9422a68#32, 0xf9023a74#32,
      0x9000000a#32, 0x294f5509#32, 0xf9400148#32, 0x7100053f#32, 0x54014481#32,
      0xa94ce7f4#32, 0xf100091f#32, 0x540002c9#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x50, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x78, kind := .call26,
        target := .sym "_RNvXs6_NtNtCsaH01afIOROt_18libsignal_protocol5state13signed_prekeyNtNtB9_3kem7KeyPairNtB5_12KeyPairSerde23from_public_and_private" false, addend := 0 },
      { offset := 0xc0, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0xdc, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0xf8, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x104, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
      { offset := 0x110, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x118, kind := .adrpHi21, target := .atom bug04Lanon89Id 0, addend := 0 },
      { offset := 0x11c, kind := .addLo12, target := .atom bug04Lanon89Id 0, addend := 0 },
      { offset := 0x130, kind := .adrpHi21, target := .atom bug04Cst16Off30Id 0, addend := 0 },
      { offset := 0x140, kind := .ldst128Lo12, target := .atom bug04Cst16Off30Id 0, addend := 0 },
      { offset := 0x15c, kind := .call26, target := .atom bug04DropSpeId 0, addend := 0 },
      { offset := 0x168, kind := .adrpHi21,
        target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 },
      { offset := 0x170, kind := .ldst64Lo12,
        target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 }
    ] }

theorem b04Win0aa0Atom_ok : checkSubCodeAtom bug04MdpAtom b04Win0aa0Atom 0x0aa0 = true := by
  rfl_kernel

@[expose] def b04Win0c7cAtom : CodeAtom :=
  { id := { unit := "__syn_opk_b04", idx := 0x0c7c }, align := 4
    bytes := [
      0xf941fe68#32, 0xf941fa60#32, 0x2a1503e1#32, 0xf9400d08#32, 0xd63f0100#32,
      0xf9027260#32, 0xf9027661#32, 0x17fffef6#32
    ].flatMap leBytes32
    relocs := [] }

theorem b04Win0c7cAtom_ok : checkSubCodeAtom bug04MdpAtom b04Win0c7cAtom 0x0c7c = true := by
  rfl_kernel

@[expose] def b04Win0c9cAtom : CodeAtom :=
  { id := { unit := "__syn_opk_b04", idx := 0x0c9c }, align := 4
    bytes := [
      0xf94547e8#32, 0xa90c53fc#32, 0xf9427674#32, 0xf9006bf9#32, 0xf9454bfc#32,
      0xf9454ffb#32, 0xf9005fe8#32, 0xf94553e8#32, 0xf94557f8#32, 0xf9455bf9#32,
      0xf9427275#32, 0xf90073e8#32, 0xf9400288#32, 0xb4000068#32, 0xaa1503e0#32,
      0xd63f0100#32, 0xf9400681#32, 0xb4000081#32, 0xf9400a82#32, 0xaa1503e0#32,
      0x94000000#32, 0xb10006df#32, 0x54002f20#32, 0xf9405fe8#32, 0xf94073f4#32,
      0x912483e0#32, 0xf90493f6#32, 0xf90497e8#32, 0x910f43e8#32, 0xf9049bfc#32,
      0xf9049ffb#32, 0xf904a3f4#32, 0xf904a7f8#32, 0xf904abf9#32, 0x94000000#32,
      0x394f43e8#32, 0x7100051f#32, 0x540031a1#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x50, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x88, kind := .call26,
        target := .sym "_RNvMs_NtNtCsaH01afIOROt_18libsignal_protocol5state6prekeyNtB4_12PreKeyRecord8key_pair" false, addend := 0 }
    ] }

theorem b04Win0c9cAtom_ok : checkSubCodeAtom bug04MdpAtom b04Win0c9cAtom 0x0c9c = true := by
  rfl_kernel

@[expose] def b04Win0d9cAtom : CodeAtom :=
  { id := { unit := "__syn_opk_b04", idx := 0x0d9c }, align := 4
    bytes := [
      0xb940ed01#32, 0xf9400e88#32, 0xaa1603e0#32, 0xd63f0100#32, 0xa94ce7f4#32,
      0xf94053f7#32, 0xa94bf3fa#32, 0xf9027260#32, 0xf9027661#32, 0xf9400c29#32,
      0x910f43e8#32, 0xaa1c03e1#32, 0xf90063fc#32, 0xd63f0120#32, 0xf941ebfc#32,
      0xb1000b9f#32, 0x54000081#32, 0x52800068#32, 0x390002e8#32, 0x140001ad#32,
      0xa90ce7f4#32, 0xf9427674#32, 0xf941f7e9#32, 0xf941fbe8#32, 0xf90053f7#32,
      0xf941eff6#32, 0xf941f3f7#32, 0xf941fff8#32, 0xf94203f9#32, 0xa90da3e9#32,
      0xf9400288#32, 0xf94207e9#32, 0xf9427275#32, 0xf9004fe9#32, 0xb4000068#32,
      0xaa1503e0#32, 0xd63f0100#32, 0xf9400681#32, 0xb4000081#32, 0xf9400a82#32,
      0xaa1503e0#32, 0x94000000#32, 0xb100079f#32, 0x54001c20#32, 0xf94073f5#32,
      0x912a03e8#32, 0xaa1603e0#32, 0xaa1703e1#32, 0xaa1803e3#32, 0xaa1503e2#32,
      0x94000000#32, 0x396a03e8#32, 0x7100051f#32, 0x54001c41#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0xa4, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0xc8, kind := .call26,
        target := .sym "_RNvXs5_NtNtCsaH01afIOROt_18libsignal_protocol5state13signed_prekeyNtNtCsam87zzszM7h_14libsignal_core5curve7KeyPairNtB5_12KeyPairSerde23from_public_and_private" false, addend := 0 }
    ] }

theorem b04Win0d9cAtom_ok : checkSubCodeAtom bug04MdpAtom b04Win0d9cAtom 0x0d9c = true := by
  rfl_kernel

@[expose] def b04Win0f6cAtom : CodeAtom :=
  { id := { unit := "__syn_opk_b04", idx := 0x0f6c }, align := 4
    bytes := [
      0xb943bbe8#32, 0x910d83f5#32, 0xf9405fea#32, 0xb845b2a9#32, 0x910e1e6b#32,
      0xf90053f7#32, 0xb9078268#32, 0xf94073e8#32, 0x912483f7#32, 0xf902016a#32,
      0x911e026a#32, 0x912a03f6#32, 0xb8003149#32, 0xf85703a9#32, 0x911ede6a#32,
      0xf902057c#32, 0xf9423261#32, 0xf9422e63#32, 0xf902097b#32, 0x3dc1e260#32,
      0x911e0260#32, 0xf9020d68#32, 0x385783a8#32, 0xf9423a74#32, 0x3dc1e661#32,
      0xf9021178#32, 0xf94067f8#32, 0xf9021579#32, 0x391efe68#32, 0x91126268#32,
      0x3dc1ea62#32, 0xf9000149#32, 0xad0006e0#32, 0x3dc1ee60#32, 0xad0102e2#32,
      0xad410301#32, 0xad400f02#32, 0x3913667f#32, 0xad0102c1#32, 0xad408500#32,
      0xad000ec2#32, 0x3dc00102#32, 0xad0406a0#32, 0x3dc00d00#32, 0x39536268#32,
      0x3d801ea2#32, 0x3d802aa0#32, 0xad5e0660#32, 0x391043e8#32, 0xf9422a68#32,
      0x3ccc8102#32, 0xad0f86a0#32, 0x3ccd8100#32, 0x3cca8101#32, 0x91032102#32,
      0xad1982a2#32, 0x3ccb8102#32, 0x3d811ea1#32, 0x3d8122a2#32, 0x94000000#32,
      0xad4006e0#32, 0x911ca268#32, 0x391da660#32, 0x91190260#32, 0xaa1803e1#32,
      0xf9039274#32, 0x3d819260#32, 0xad410ae0#32, 0x3d819661#32, 0x3d819a60#32,
      0xad4006c0#32, 0x3d819e62#32, 0x3d81a260#32, 0x3d81a661#32, 0xad4106c0#32,
      0x3d81aa60#32, 0x3d81ae61#32, 0xad4486a0#32, 0xad010500#32, 0xad438aa0#32,
      0xad000900#32, 0xad4f82a1#32, 0x395043e8#32, 0x3d81c261#32, 0x3d81c660#32,
      0xad5982a1#32, 0x391da268#32, 0x910f43e8#32, 0x3d81b261#32, 0x3dc122a1#32,
      0x3d81b660#32, 0x3dc11ea0#32, 0x910f43f5#32, 0x3d81be61#32, 0x3d81ba60#32,
      0x94000000#32, 0xf941ebf4#32, 0xf941eff6#32, 0xf941f3fc#32, 0xf941f7fb#32,
      0xf941fbf7#32, 0xf941fff8#32, 0xb100069f#32, 0xf94203f9#32, 0x540017e0#32,
      0x912a03e0#32, 0x9100e2a1#32, 0x52802402#32, 0x94000000#32, 0x91146260#32,
      0x912a03e1#32, 0x52802402#32, 0xf9027274#32, 0xf9027676#32, 0xf9027a7c#32,
      0xf9027e7b#32, 0xf9028277#32, 0xf9028678#32, 0xf9028a79#32, 0x94000000#32,
      0xf9420668#32, 0x91138269#32, 0xf9420260#32, 0xf9031e69#32, 0xf9401108#32,
      0xd63f0100#32, 0xa94ce7f4#32, 0xf94063fc#32, 0xf94053f7#32, 0xf903ba60#32,
      0xf903be61#32, 0x17fffdc9#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0xec, kind := .call26,
        target := .sym "_RNvMNtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB2_11IdentityKey15is_same_account" false, addend := 0 },
      { offset := 0x17c, kind := .call26,
        target := .sym "_RNvNtCsaH01afIOROt_18libsignal_protocol7ratchet22initialize_bob_session" false, addend := 0 },
      { offset := 0x1b0, kind := .call26, target := .sym "memcpy" false, addend := 0 },
      { offset := 0x1dc, kind := .call26, target := .sym "memcpy" false, addend := 0 }
    ] }

theorem b04Win0f6cAtom_ok : checkSubCodeAtom bug04MdpAtom b04Win0f6cAtom 0x0f6c = true := by
  rfl_kernel

@[expose] def b04Win11f8Atom : CodeAtom :=
  { id := { unit := "__syn_opk_b04", idx := 0x11f8 }, align := 4
    bytes := [
      0xb94a87e8#32, 0x912a03ec#32, 0xf9455fea#32, 0xb8401189#32, 0xf94067f4#32,
      0xf94553eb#32, 0xb8003368#32, 0x396b03e8#32, 0x3cc08180#32, 0xb90923e9#32,
      0x2a0903e9#32, 0x3cc28181#32, 0x910e1e6c#32, 0x390f63e8#32, 0xb8403368#32,
      0xf901ebea#32, 0xf9454fea#32, 0xb9000289#32, 0x910ede69#32, 0xb8003288#32,
      0xa9012d8a#32, 0xf941ebe8#32, 0x394f63ea#32, 0x3d800180#32, 0x3d800981#32,
      0xf9000128#32, 0x390efe6a#32, 0xb40000bc#32, 0xaa1603e0#32, 0xaa1c03e1#32,
      0x52800022#32, 0x94000000#32, 0xf94053f7#32, 0xf9406fe1#32, 0xb4000081#32,
      0xaa1503e0#32, 0x52800022#32, 0x94000000#32, 0xf94063fc#32, 0xb40000b9#32,
      0xf9404fe0#32, 0xaa1903e1#32, 0x52800022#32, 0x94000000#32, 0xf9422a68#32,
      0xf9406bf9#32, 0xf9404909#32, 0xb4010069#32, 0xf941f669#32, 0xb940a101#32,
      0xf941f260#32, 0xf9400d28#32, 0xd63f0100#32, 0xf9027260#32, 0xf9027661#32,
      0x17fffd5b#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x7c, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x94, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0xac, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }
    ] }

theorem b04Win11f8Atom_ok : checkSubCodeAtom bug04MdpAtom b04Win11f8Atom 0x11f8 = true := by
  rfl_kernel

@[expose] def b04Win1364Atom : CodeAtom :=
  { id := { unit := "__syn_opk_b04", idx := 0x1364 }, align := 4
    bytes := [
      0xb943d7e8#32, 0x910d83f8#32, 0xf94207ea#32, 0xb8471309#32, 0x3cc78300#32,
      0xb8043308#32, 0x395043e8#32, 0xb903a3e9#32, 0x2a0903e9#32, 0x390a63e8#32,
      0xb8443308#32, 0xf9014bea#32, 0x9112666a#32, 0xb9000149#32, 0xf941fbe9#32,
      0xb9049e68#32, 0xf941f7e8#32, 0x3d812a60#32, 0x3cc98300#32, 0xf9025a68#32,
      0xf9414be8#32, 0xf9025e69#32, 0x394a63e9#32, 0xf9026a68#32, 0x52800028#32,
      0x3d813260#32, 0x39136269#32, 0x39126268#32, 0xb40000b6#32, 0xf9405fe0#32,
      0xaa1603e1#32, 0x52800022#32, 0x94000000#32, 0xf94063fc#32, 0xb40000bb#32,
      0xaa1403e0#32, 0xaa1b03e1#32, 0x52800022#32, 0x94000000#32, 0xf9406bf9#32,
      0x14000842#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x80, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x98, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }
    ] }

theorem b04Win1364Atom_ok : checkSubCodeAtom bug04MdpAtom b04Win1364Atom 0x1364 = true := by
  rfl_kernel

@[expose] def b04Win1488Atom : CodeAtom :=
  { id := { unit := "__syn_opk_b04", idx := 0x1488 }, align := 4
    bytes := [
      0x52800028#32, 0xb1000d3f#32, 0x390002e8#32, 0x54000101#32, 0xf9406bf9#32,
      0x52800088#32, 0x39000348#32, 0x92800048#32, 0xf9000328#32, 0x52800088#32,
      0x140007f4#32, 0xf94067e0#32, 0x2a1c03e8#32, 0xb3607e9b#32, 0xaa168116#32,
      0xaa0903f4#32, 0x94000000#32, 0xd348fec8#32, 0xb1000a9f#32, 0x540000c1#32,
      0xf9418e78#32, 0xf941ba79#32, 0x912a03e9#32, 0xf94073ea#32, 0x14000005#32,
      0xf94073ea#32, 0xb378deb8#32, 0x912a03e9#32, 0xd360fd4c#32, 0xb378dd1c#32,
      0x52800028#32, 0xb1000a9f#32, 0xf9012a74#32, 0x390de268#32, 0xf9012e7c#32,
      0xf901327b#32, 0xb9026a6a#32, 0xb9026e6c#32, 0xf9013a78#32, 0xf9013e79#32,
      0x54000641#32, 0x5280006a#32, 0x91096268#32, 0x910a626b#32, 0x390e73ea#32,
      0xa947266a#32, 0x3dc00100#32, 0xb9401108#32, 0xf90037f9#32, 0xf9406bf9#32,
      0x910d83fb#32, 0xf901dfff#32, 0xf901cbe9#32, 0x910e73e9#32, 0x3d800160#32,
      0xaa1303eb#32, 0xb902aa68#32, 0x910e43e8#32, 0xf901d3e9#32, 0xf9404269#32,
      0xf901dbe8#32, 0xf84f8d68#32, 0xf901d7ea#32, 0xf9005fea#32, 0x3941c14a#32,
      0xb100051f#32, 0xf9004fe9#32, 0x52800109#32, 0xd1006168#32, 0xb900cbea#32,
      0xf901e3e9#32, 0xf90033eb#32, 0xa90723f8#32, 0xf901e7ff#32, 0xf9006bf9#32,
      0x54003780#32, 0xf9408674#32, 0xb942427a#32, 0xb4000ad4#32, 0xf9408275#32,
      0x94000000#32, 0xaa1403e0#32, 0x52800021#32, 0x94000000#32, 0xb4010060#32,
      0xaa1503e1#32, 0xaa1403e2#32, 0xf90073e0#32, 0x94000000#32, 0x1400004d#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x40, kind := .call26, target := .atom bug04DropPpiId 0, addend := 0 },
      { offset := 0x140, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
      { offset := 0x14c, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x160, kind := .call26, target := .sym "memcpy" false, addend := 0 }
    ] }

theorem b04Win1488Atom_ok : checkSubCodeAtom bug04MdpAtom b04Win1488Atom 0x1488 = true := by
  rfl_kernel

@[expose] def b04Win1720Atom : CodeAtom :=
  { id := { unit := "__syn_opk_b04", idx := 0x1720 }, align := 4
    bytes := [
      0xf9409277#32, 0xb4000197#32, 0xf9408e75#32, 0x94000000#32, 0xaa1703e0#32,
      0x52800021#32, 0x94000000#32, 0xb400f4e0#32, 0xaa1503e1#32, 0xaa1703e2#32,
      0xaa0003f6#32, 0x94000000#32, 0x14000002#32, 0x52800036#32, 0xf9409e78#32,
      0xb4000198#32, 0xf9409a75#32, 0x94000000#32, 0xaa1803e0#32, 0x52800021#32,
      0x94000000#32, 0xb400f2c0#32, 0xaa1503e1#32, 0xaa1803e2#32, 0xf90027e0#32,
      0x94000000#32, 0x14000003#32, 0x52800028#32, 0xf90027e8#32, 0xf940c668#32,
      0xb9424669#32, 0xf90053f4#32, 0xb100051f#32, 0xb90057e9#32, 0x54000220#32,
      0x910f43e0#32, 0x91062261#32, 0x94000000#32, 0x3cc98360#32, 0x3cca8361#32,
      0x912483e8#32, 0x3ccb8362#32, 0xf941ebe9#32, 0xad010500#32, 0x3ccc8360#32,
      0x3cc78361#32, 0xf90023e9#32, 0xad020102#32, 0x3cc88360#32, 0xad000101#32,
      0x14000002#32, 0xf90023e8#32, 0xf940aa74#32, 0xf9002ff8#32, 0xf90043f6#32,
      0xb900dbfa#32, 0xb40004d4#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0xc, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
      { offset := 0x18, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x2c, kind := .call26, target := .sym "memcpy" false, addend := 0 },
      { offset := 0x44, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
      { offset := 0x50, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x64, kind := .call26, target := .sym "memcpy" false, addend := 0 },
      { offset := 0x94, kind := .call26, target := .atom bug04ChainCloneId 0, addend := 0 }
    ] }

theorem b04Win1720Atom_ok : checkSubCodeAtom bug04MdpAtom b04Win1720Atom 0x1720 = true := by
  rfl_kernel

@[expose] def b04Win1898Atom : CodeAtom :=
  { id := { unit := "__syn_opk_b04", idx := 0x1898 }, align := 4
    bytes := [
      0x52800119#32, 0xf940fa68#32, 0xb100051f#32, 0x54000260#32, 0xb9420a69#32,
      0xb9420e68#32, 0xf941027c#32, 0x290623e9#32, 0xb9421a68#32, 0xb9002fe8#32,
      0xb40001dc#32, 0xf940fe75#32, 0x94000000#32, 0xaa1c03e0#32, 0x52800021#32,
      0x94000000#32, 0xb400e920#32, 0xaa1503e1#32, 0xaa1c03e2#32, 0xf9000be0#32,
      0x94000000#32, 0x14000005#32, 0x9280001c#32, 0x14000005#32, 0x52800028#32,
      0xf9000be8#32, 0xf9410a68#32, 0xf90013e8#32, 0xf9411268#32, 0xf9001ff7#32,
      0xb100051f#32, 0x54000200#32, 0xf9411a76#32, 0xb9423a68#32, 0xb9001fe8#32,
      0xb40001d6#32, 0xf9411675#32, 0x94000000#32, 0xaa1603e0#32, 0x52800021#32,
      0x94000000#32, 0xb400e660#32, 0xaa1503e1#32, 0xaa1603e2#32, 0xf90007e0#32,
      0x94000000#32, 0x14000005#32, 0x92800016#32, 0x14000003#32, 0x52800028#32,
      0xf90007e8#32, 0xf940b678#32, 0xfd412668#32, 0xb4000198#32, 0xf940b277#32,
      0x94000000#32, 0xaa1803e0#32, 0x52800021#32, 0x94000000#32, 0xb400e240#32,
      0xaa1703e1#32, 0xaa1803e2#32, 0xaa0003f5#32, 0x94000000#32, 0x14000002#32,
      0x52800035#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x30, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
      { offset := 0x3c, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x50, kind := .call26, target := .sym "memcpy" false, addend := 0 },
      { offset := 0x94, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
      { offset := 0xa0, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0xb4, kind := .call26, target := .sym "memcpy" false, addend := 0 },
      { offset := 0xdc, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
      { offset := 0xe8, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0xfc, kind := .call26, target := .sym "memcpy" false, addend := 0 }
    ] }

theorem b04Win1898Atom_ok : checkSubCodeAtom bug04MdpAtom b04Win1898Atom 0x1898 = true := by
  rfl_kernel

@[expose] def b04Win19a0Atom : CodeAtom :=
  { id := { unit := "__syn_opk_b04", idx := 0x19a0 }, align := 4
    bytes := [
      0xf940c277#32, 0xb4000197#32, 0xf940be7b#32, 0x94000000#32, 0xaa1703e0#32,
      0x52800021#32, 0x94000000#32, 0xb400e0e0#32, 0xaa1b03e1#32, 0xaa1703e2#32,
      0xaa0003fa#32, 0x94000000#32, 0x14000002#32, 0x5280003a#32, 0x912483fb#32,
      0x912a03e8#32, 0xf94073e9#32, 0xad410760#32, 0xf90567f4#32, 0xf90547e9#32,
      0xf94043e9#32, 0xf9056bf9#32, 0x3c8b8100#32, 0x3c8c8101#32, 0xad420760#32,
      0xf90553e9#32, 0xf94027e9#32, 0xf9056ff4#32, 0x3c8d8100#32, 0x3c8e8101#32,
      0xad400760#32, 0xf9055fe9#32, 0xf90573f8#32, 0x3c898100#32, 0x3c8a8101#32,
      0xf94053e8#32, 0xf90577f5#32, 0xf90543e8#32, 0xf9054be8#32, 0xf9401fe8#32,
      0xf9057bf8#32, 0xf9054fe8#32, 0xf90557e8#32, 0xf9402fe8#32, 0xf9057ff7#32,
      0xf9055be8#32, 0xf90563e8#32, 0xf94023e8#32, 0xf90583fa#32, 0xf9058be8#32,
      0xf9400be8#32, 0xf90587f7#32, 0xf905c3e8#32, 0x294623e9#32, 0xf905bffc#32,
      0xf905c7fc#32, 0xb90b97e8#32, 0xf94013e8#32, 0xb90b93e9#32, 0xb940dbe9#32,
      0xf905cfe8#32, 0xb9402fe8#32, 0x7100013f#32, 0xb90bcbe9#32, 0xb90ba3e8#32,
      0xf94007e8#32, 0xf905d7f6#32, 0xf905dbe8#32, 0xb9401fe8#32, 0xf905dff6#32,
      0xb90bc3e8#32, 0x52800048#32, 0x1a890108#32, 0xb94057e9#32, 0xfd05ebe8#32,
      0xb90bcfe9#32, 0xb940cbe9#32, 0x6b09011f#32, 0x54000ac1#32, 0xf941cbe2#32,
      0x394e73e5#32, 0x910a43e0#32, 0xf9404fe3#32, 0xf9405fe4#32, 0x912a03e1#32,
      0x2a1f03e6#32, 0x94000000#32, 0xf9414be8#32, 0xf9406bf9#32, 0x9108c3fa#32,
      0xf94063fc#32, 0xb100091f#32, 0x540085e1#32, 0x90000008#32, 0x910d83f8#32,
      0xf9400108#32, 0xf1000d1f#32, 0x54000743#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0xc, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
      { offset := 0x18, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x2c, kind := .call26, target := .sym "memcpy" false, addend := 0 },
      { offset := 0x158, kind := .call26, target := .atom bug04TryDecryptId 0, addend := 0 },
      { offset := 0x174, kind := .adrpHi21,
        target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 },
      { offset := 0x17c, kind := .ldst64Lo12,
        target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 }
    ] }

theorem b04Win19a0Atom_ok : checkSubCodeAtom bug04MdpAtom b04Win19a0Atom 0x19a0 = true := by
  rfl_kernel

@[expose] def b04Win1c0cAtom : CodeAtom :=
  { id := { unit := "__syn_opk_b04", idx := 0x1c0c }, align := 4
    bytes := [
      0x910f43e0#32, 0x912a03e1#32, 0x52802b02#32, 0x94000000#32, 0xf9403fe0#32,
      0x910f43e1#32, 0x94000000#32, 0x92800037#32, 0x140005ca#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0xc, kind := .call26, target := .sym "memcpy" false, addend := 0 },
      { offset := 0x18, kind := .call26,
        target := .sym "_RNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord17set_session_state" false, addend := 0 }
    ] }

theorem b04Win1c0cAtom_ok : checkSubCodeAtom bug04MdpAtom b04Win1c0cAtom 0x1c0c = true := by
  rfl_kernel

@[expose] def b04Win3354Atom : CodeAtom :=
  { id := { unit := "__syn_opk_b04", idx := 0x3354 }, align := 4
    bytes := [
      0xf941e7f4#32, 0xf941e3f5#32, 0xb40000f4#32, 0xaa1503f6#32, 0xaa1603e0#32,
      0x94000000#32, 0xf1000694#32, 0x9100c2d6#32, 0x54ffff81#32, 0xf941dfe8#32,
      0xb40000c8#32, 0x8b080508#32, 0xaa1503e0#32, 0x52800102#32, 0xd37ced01#32,
      0x94000000#32, 0x3cc6c340#32, 0xb942afe8#32, 0xb1000aff#32, 0xb9429bf6#32,
      0x3d801340#32, 0xb90283e8#32, 0x540001c1#32, 0xb94283e8#32, 0x3dc01340#32,
      0x910a1269#32, 0xa949aa60#32, 0xb9028276#32, 0xb9029668#32, 0xa94687e2#32,
      0x3d800120#32, 0xf9401548#32, 0xd63f0100#32, 0xf9015a60#32, 0xf9015e61#32,
      0x17fff380#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x14, kind := .call26, target := .atom bug04DropSpeId 0, addend := 0 },
      { offset := 0x3c, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }
    ] }

theorem b04Win3354Atom_ok : checkSubCodeAtom bug04MdpAtom b04Win3354Atom 0x3354 = true := by
  rfl_kernel

@[expose] def b04Win3460Atom : CodeAtom :=
  { id := { unit := "__syn_opk_b04", idx := 0x3460 }, align := 4
    bytes := [
      0xad498740#32, 0x52800028#32, 0xb94383e9#32, 0xf9000337#32, 0xb9000b36#32,
      0x3c80c320#32, 0x3c81c321#32, 0xb9002f29#32, 0x390ab268#32, 0x913183ff#32,
      0xa9464ff4#32, 0xa94557f6#32, 0xa9445ff8#32, 0xa94367fa#32, 0xa9426ffc#32,
      0xa9417bfd#32, 0x6cc723e9#32, 0xd65f03c0#32
    ].flatMap leBytes32
    relocs := [] }

theorem b04Win3460Atom_ok : checkSubCodeAtom bug04MdpAtom b04Win3460Atom 0x3460 = true := by
  rfl_kernel

@[expose] def b04Win350cAtom : CodeAtom :=
  { id := { unit := "__syn_opk_b04", idx := 0x350c }, align := 4
    bytes := [
      0xf9420668#32, 0xf9420260#32, 0xf9400d08#32, 0xd63f0100#32, 0xf9027260#32,
      0xf9027661#32, 0x17fff457#32
    ].flatMap leBytes32
    relocs := [] }

theorem b04Win350cAtom_ok : checkSubCodeAtom bug04MdpAtom b04Win350cAtom 0x350c = true := by
  rfl_kernel

@[expose] def b04OuterWin0000Atom : CodeAtom :=
  { id := { unit := "__syn_opk_b04", idx := 0x9000 }, align := 4
    bytes := [
      0xa9bd7bfd#32, 0xa90157fc#32, 0xa9024ff4#32, 0x910003fd#32, 0xd12083ff#32,
      0xaa0803f3#32, 0xad4187a0#32, 0xf9402ba8#32, 0xd10007a9#32, 0xf90003ff#32,
      0xa90087e0#32, 0xd100e3a0#32, 0x910023e1#32, 0xa9018fe2#32, 0xd10163a2#32,
      0xa906a7e8#32, 0x90000008#32, 0x91000108#32, 0xa90297e4#32, 0xa9039fe6#32,
      0x3c8483e0#32, 0x3c8583e1#32, 0x390ad3ff#32, 0xa93aa3a8#32, 0xf81b83bf#32,
      0x94000000#32, 0xf85c83a8#32, 0xb1000d1f#32, 0x54000741#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x40, kind := .adrpHi21, target := .atom bug04WakerVtId 0, addend := 0 },
      { offset := 0x44, kind := .addLo12, target := .atom bug04WakerVtId 0, addend := 0 },
      { offset := 0x64, kind := .call26, target := .atom bug04MdpAtom.id 0, addend := 0 }
    ] }

theorem b04OuterWin0000Atom_ok : checkSubCodeAtom bug04OuterAtom b04OuterWin0000Atom 0x0000 = true := by
  rfl_kernel

@[expose] def b04OuterWin0144Atom : CodeAtom :=
  { id := { unit := "__syn_opk_b04", idx := 0x9144 }, align := 4
    bytes := [
      0x912083ff#32, 0xa9424ff4#32, 0xa94157fc#32, 0xa8c37bfd#32, 0xd65f03c0#32,
      0x3cdc83a0#32, 0x3cdd83a1#32, 0x3cde83a2#32, 0xad000660#32, 0x3d800a62#32,
      0x394ad3e8#32, 0x7100111f#32, 0x54fff88c#32, 0x71000d1f#32, 0x54000300#32,
      0x7100111f#32, 0x54fffe01#32
    ].flatMap leBytes32
    relocs := [] }

theorem b04OuterWin0144Atom_ok : checkSubCodeAtom bug04OuterAtom b04OuterWin0144Atom 0x0144 = true := by
  rfl_kernel

end BugInjection.Proofs.Computational.SynOpk.Bug04Atoms
