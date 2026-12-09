/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Cli.HandshakeBase
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
public import BugInjection.Proofs.Computational.Tier1a.SubAtomTransfer

/-!
# `Historical/WeakState` Executed Sub-Atom Windows (`WeakStateDecryptPrekeyAtoms`)

Contiguous executed sub-atom windows (`45` windows) for `WeakState`'s mutated
`message_decrypt_prekey<Coins>` along the `bobStSkipped + splicedMsgWeak`
old-session fallback path, anchored to canonical clean `Cli` atom IDs.
(`handshakeDecryptPrekeyAtom` and all helper atoms are 100% identical to clean.)
-/

@[expose] public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyAtoms

open Arm64 (leBytes32)
open AtomSep (SepProp ptsTo)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement RODataAtomLoaded)
open LibsignalBinary.Generated.Cli (
  cst8_off10Atom
  cst8_off18Atom
  lanon_f338034f43cf1bed19add95adef97012_1Atom
  lanon_f338034f43cf1bed19add95adef97012_5Atom
  lanon_f338034f43cf1bed19add95adef97012_17Atom
  lanon_f338034f43cf1bed19add95adef97012_89Atom
  libsignal_cli_handshake_cst16_off0Atom
  libsignal_cli_handshake_cst16_off10Atom
  libsignal_cli_handshake_cst16_off20Atom
  libsignal_cli_handshake_cst16_off30Atom
  libsignal_cli_handshake_cst16_off50Atom
  libsignal_cli_handshake_cst16_off70Atom
  rINvNtCslxaXlBbp2xk_5prost8encoding10skip_fieldQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId
)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  dropGlueProcessPrekeyImplAtom
  handshakeBytesMergeAtom
  handshakeChainCloneAtom
  handshakeDecodeVarintAtom
  handshakeDecryptPrekeyAtom
  handshakeDoReserveAtom
  handshakeDropGlueChainAtom
  handshakeDropGlueSessionStructureAtom
  handshakeDropGlueSpeAtom
  handshakeDropGlueSpeJtAtom
  handshakeFinishGrowAtom
  handshakeMessageMergeChainAtom
  messageDecryptPrekeyClosureAtom
  messageDecryptPrekeyJtAtom
  tryDecryptFromRecordClosureAtom
  tryDecryptWithStateAtom
)
open BugInjection.Proofs.Computational.Tier1a.SubAtomTransfer (subAtomsLoaded)

/-! ## 1. `message_decrypt_prekey<Coins>` Executed Windows -/

def wsMdpWin_0000 : CodeAtom :=
  { id := { unit := "__ws_mdp", idx := 0x0 }, align := 4,
    bytes := [
    0x6db923e9#32, 0xa9017bfd#32, 0xa9026ffc#32, 0xa90367fa#32,
    0xa9045ff8#32, 0xa90557f6#32, 0xa9064ff4#32, 0x910043fd#32,
    0xd131c3ff#32, 0xf90003ff#32, 0xaa0203fc#32, 0xaa0103f3#32,
    0x394b0028#32, 0x910dc3fa#32, 0x910843fb#32, 0xf9006be0#32,
    0x7100111f#32, 0x5400026d#32
    ].flatMap leBytes32,
    relocs := [] }

def wsMdpWin_0060 : CodeAtom :=
  { id := { unit := "__ws_mdp", idx := 0x60 }, align := 4,
    bytes := [
    0xf9400c29#32, 0x910f83e8#32, 0xaa1c03e1#32, 0xd63f0120#32,
    0xf941f3f7#32, 0xb1000eff#32, 0x540011e1#32
    ].flatMap leBytes32,
    relocs := [] }

def wsMdpWin_0090 : CodeAtom :=
  { id := { unit := "__ws_mdp", idx := 0x90 }, align := 4,
    bytes := [
    0x7100091f#32, 0x540002cd#32
    ].flatMap leBytes32,
    relocs := [] }

def wsMdpWin_00ec : CodeAtom :=
  { id := { unit := "__ws_mdp", idx := 0xec }, align := 4,
    bytes := [
    0x3501a448#32, 0xad400660#32, 0x3dc01a63#32, 0xf9400661#32,
    0xf9400e60#32, 0x3d803663#32, 0xad038660#32, 0xad410a60#32,
    0xad048a60#32, 0xad420a61#32, 0x9e660008#32, 0xad058a61#32,
    0xf9400d08#32, 0xd63f0100#32, 0xf9016660#32, 0xf9016a61#32,
    0xf9400c29#32, 0x910f83e8#32, 0xaa1c03e1#32, 0x910f83f5#32,
    0xd63f0120#32, 0xf941f3f9#32, 0xb1000f3f#32, 0x54000521#32
    ].flatMap leBytes32,
    relocs := [] }

def wsMdpWin_0168 : CodeAtom :=
  { id := { unit := "__ws_mdp", idx := 0x168 }, align := 4,
    bytes := [
    0xf9400c29#32, 0x910f83e8#32, 0xaa1c03e1#32, 0xd63f0120#32,
    0xf941f3f7#32, 0xb1000eff#32, 0x54000ea1#32
    ].flatMap leBytes32,
    relocs := [] }

def wsMdpWin_01ec : CodeAtom :=
  { id := { unit := "__ws_mdp", idx := 0x1ec }, align := 4,
    bytes := [
    0x3cc84340#32, 0x3cc94341#32, 0x910363e0#32, 0xb94417e8#32,
    0xb943f3f6#32, 0x9100e2a1#32, 0xf941f7f7#32, 0x52802702#32,
    0xad000760#32, 0xb90233e8#32, 0x94000000#32, 0xf9416a78#32,
    0xf9416675#32, 0xf9400308#32, 0xb4000068#32, 0xaa1503e0#32,
    0xd63f0100#32, 0xf9400701#32, 0xb4000081#32, 0xf9400b02#32,
    0xaa1503e0#32, 0x94000000#32, 0xb1000b3f#32, 0x540013a1#32
    ].flatMap leBytes32,
    relocs := [
    { offset := 0x28, kind := .call26,
      target := .sym "memcpy" false,
      addend := 0 },
    { offset := 0x54, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
      addend := 0 }
  ] }

def wsMdpWin_02b4 : CodeAtom :=
  { id := { unit := "__ws_mdp", idx := 0x2b4 }, align := 4,
    bytes := [
    0xf9416a78#32, 0x3cc7c340#32, 0x3cc8c341#32, 0xb9440fe9#32,
    0xb943ebf6#32, 0xf9416675#32, 0xf9400308#32, 0xad050760#32,
    0xb902d3e9#32, 0xb4000068#32, 0xaa1503e0#32, 0xd63f0100#32,
    0xf9400701#32, 0xb4000081#32, 0xf9400b02#32, 0xaa1503e0#32,
    0x94000000#32, 0xb1000aff#32, 0x54001221#32, 0xb9429a68#32,
    0x7100091f#32, 0x540005e0#32, 0x910a6268#32, 0x910ab269#32,
    0x3dc00100#32, 0xb9401108#32, 0x3d800120#32, 0xb942b669#32,
    0xb902be68#32, 0x360003c9#32, 0xa94ca260#32, 0xf9403a69#32,
    0xb942ba61#32, 0xb942be62#32, 0x9102a123#32, 0xf9401508#32,
    0xd63f0100#32, 0xf9016660#32, 0xf9016a61#32, 0x17ffff86#32
    ].flatMap leBytes32,
    relocs := [
    { offset := 0x40, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
      addend := 0 }
  ] }

def wsMdpWin_0354 : CodeAtom :=
  { id := { unit := "__ws_mdp", idx := 0x354 }, align := 4,
    bytes := [
    0xf9416a78#32, 0x3cc7c340#32, 0x3cc8c341#32, 0xb9440fe9#32,
    0xb943ebf6#32, 0xf9416675#32, 0xf9400308#32, 0xad068760#32,
    0xb90303e9#32, 0xb4000068#32, 0xaa1503e0#32, 0xd63f0100#32,
    0xf9400701#32, 0xb4000081#32, 0xf9400b02#32, 0xaa1503e0#32,
    0x94000000#32, 0xb1000aff#32, 0x54000d61#32, 0xb942ae68#32,
    0x36000108#32
    ].flatMap leBytes32,
    relocs := [
    { offset := 0x40, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
      addend := 0 }
  ] }

def wsMdpWin_03c4 : CodeAtom :=
  { id := { unit := "__ws_mdp", idx := 0x3c4 }, align := 4,
    bytes := [
    0xa948a260#32, 0x91038262#32, 0xf9403e61#32, 0xf9401108#32,
    0xd63f0100#32, 0xf9016660#32, 0xf9016a61#32, 0xf9400c29#32,
    0x910f83e8#32, 0xaa1c03e1#32, 0xd63f0120#32, 0xf941f3f7#32,
    0xb1000eff#32, 0x540000c1#32, 0xf9406be9#32, 0x92800048#32,
    0xf9000128#32, 0x52800108#32, 0x14000bf5#32, 0xf9416a78#32,
    0x3cc7c340#32, 0x3cc8c341#32, 0xb9440fe9#32, 0xb943ebf6#32,
    0xf9416675#32, 0xf9400308#32, 0xad098760#32, 0xb90363e9#32,
    0xb4000068#32, 0xaa1503e0#32, 0xd63f0100#32, 0xf9400701#32,
    0xb4000081#32, 0xf9400b02#32, 0xaa1503e0#32, 0x94000000#32,
    0xb1000aff#32, 0x54000501#32, 0xaa1303e0#32, 0xf84f8c08#32,
    0x91063009#32, 0xb9419c0a#32, 0x3dc00120#32, 0xb9418816#32,
    0xb100051f#32, 0xb90383ea#32, 0x3d800340#32, 0x54000040#32,
    0x94000000#32, 0xa94ede75#32, 0xb40003b7#32, 0x910022b8#32,
    0x14000004#32, 0xf10006f7#32, 0x91006318#32, 0x54000300#32,
    0xf85f8301#32, 0xb4ffff81#32, 0xf9400300#32, 0x52800022#32,
    0x94000000#32, 0x17fffff8#32
    ].flatMap leBytes32,
    relocs := [
    { offset := 0x8c, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
      addend := 0 },
    { offset := 0xc0, kind := .call26,
      target := .atom handshakeDropGlueSessionStructureAtom.id 0,
      addend := 0 },
    { offset := 0xf0, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
      addend := 0 }
  ] }

def wsMdpWin_04bc : CodeAtom :=
  { id := { unit := "__ws_mdp", idx := 0x4bc }, align := 4,
    bytes := [
    0xb100073f#32, 0x91038275#32, 0x54000580#32, 0xad400760#32,
    0x9103d269#32, 0xb94233e8#32, 0x91046260#32, 0x910363e1#32,
    0x52802702#32, 0xb900f276#32, 0x3c8f4260#32, 0xb9011668#32,
    0x3d800521#32, 0x94000000#32, 0x14000025#32
    ].flatMap leBytes32,
    relocs := [
    { offset := 0x34, kind := .call26,
      target := .sym "memcpy" false,
      addend := 0 }
  ] }

def wsMdpWin_0500 : CodeAtom :=
  { id := { unit := "__ws_mdp", idx := 0x500 }, align := 4,
    bytes := [
    0xf9407268#32, 0xb40013e8#32, 0x8b080508#32, 0xaa1503e0#32,
    0x52800102#32, 0xd37df101#32, 0x94000000#32, 0x92800037#32,
    0x14000ba7#32
    ].flatMap leBytes32,
    relocs := [
    { offset := 0x18, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
      addend := 0 }
  ] }

def wsMdpWin_0588 : CodeAtom :=
  { id := { unit := "__ws_mdp", idx := 0x588 }, align := 4,
    bytes := [
    0x3dc01e60#32, 0x910b2269#32, 0x3cca8261#32, 0xf9404268#32,
    0x3ccb8262#32, 0xa90e5e79#32, 0x3d800120#32, 0x3cc98260#32,
    0xf9016e68#32, 0xad010520#32, 0x3ccc8260#32, 0xf9017275#32,
    0x910e4275#32, 0xad020122#32, 0x390e427f#32, 0xad568660#32,
    0x52800023#32, 0xf9416668#32, 0xf9419269#32, 0xf9417660#32,
    0xad198660#32, 0xad578662#32, 0xf9019668#32, 0x91032102#32,
    0x9e660001#32, 0xf901c269#32, 0xad1a8662#32, 0x3dc0c661#32,
    0x9e660048#32, 0xf901c662#32, 0x3d80de61#32, 0xf9401908#32,
    0xd63f0100#32, 0xf901ce60#32, 0xf901d261#32, 0xf9400c29#32,
    0x910f83e8#32, 0xaa1c03e1#32, 0xd63f0120#32, 0xf941f3f6#32,
    0xb1000edf#32, 0x54000061#32
    ].flatMap leBytes32,
    relocs := [] }

def wsMdpWin_0638 : CodeAtom :=
  { id := { unit := "__ws_mdp", idx := 0x638 }, align := 4,
    bytes := [
    0x910dc3e8#32, 0x7847d359#32, 0xf941fbe9#32, 0xb847911a#32,
    0xb943fbe8#32, 0xf941d278#32, 0xa90af3f5#32, 0x394fa3f7#32,
    0x394fbffc#32, 0xa90ba7e8#32, 0xb943ffe8#32, 0xf94203f4#32,
    0xf94207fb#32, 0xf941ce75#32, 0xf90053e8#32, 0xf9400308#32,
    0xb4000068#32, 0xaa1503e0#32, 0xd63f0100#32, 0xf9400701#32,
    0xb4000081#32, 0xf9400b02#32, 0xaa1503e0#32, 0x94000000#32,
    0xb1000adf#32, 0x54000401#32, 0x36000757#32, 0xf941b676#32,
    0xf941ba78#32, 0x910e6271#32, 0xf941be68#32, 0xf941c26a#32,
    0x9113ca7b#32, 0xf941ae6b#32, 0xf941b26d#32, 0xf941a66f#32,
    0xf941aa70#32, 0xf9419669#32, 0xf9419a6c#32, 0xf9419e6e#32,
    0xf941a277#32, 0xf9405bfc#32, 0xf9021676#32, 0xf9021a78#32,
    0xf9021e68#32, 0xf902226a#32, 0xf902266b#32, 0xf9022a6d#32,
    0xf9022e6f#32, 0xf9023270#32, 0xf9024a69#32, 0xf9024e6c#32,
    0xf902526e#32, 0xf9025677#32, 0xf9004bf1#32, 0x3913ca7f#32,
    0x14000040#32
    ].flatMap leBytes32,
    relocs := [
    { offset := 0x5c, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
      addend := 0 }
  ] }

def wsMdpWin_075c : CodeAtom :=
  { id := { unit := "__ws_mdp", idx := 0x75c }, align := 4,
    bytes := [
    0xf9400c29#32, 0x910f83e8#32, 0xaa1c03e1#32, 0xd63f0120#32,
    0x394f83f6#32, 0x71000adf#32, 0x540015a1#32
    ].flatMap leBytes32,
    relocs := [] }

def wsMdpWin_0818 : CodeAtom :=
  { id := { unit := "__ws_mdp", idx := 0x818 }, align := 4,
    bytes := [
    0x3913c67f#32, 0x9102a120#32, 0xf9023669#32, 0xf9023a6c#32,
    0xf9023e6e#32, 0xf9024277#32, 0xf901fe68#32, 0xf902026a#32,
    0xf902066b#32, 0xf9020a6d#32, 0xf9020e6f#32, 0xf9021270#32,
    0x3943c139#32, 0x94000000#32, 0xaa0003f5#32, 0xaa0103fa#32,
    0x910f83e8#32, 0xaa1703e0#32, 0x2a1903e1#32, 0xaa1503e2#32,
    0xaa1a03e3#32, 0x94000000#32, 0xf941f3f7#32, 0xf90053fb#32,
    0xb4000277#32
    ].flatMap leBytes32,
    relocs := [
    { offset := 0x34, kind := .call26,
      target := .sym "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serialize" false,
      addend := 0 },
    { offset := 0x54, kind := .call26,
      target := .sym "_RNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord24promote_matching_session" false,
      addend := 0 }
  ] }

def wsMdpWin_08c4 : CodeAtom :=
  { id := { unit := "__ws_mdp", idx := 0x8c4 }, align := 4,
    bytes := [
    0x394fa3e8#32, 0x36000788#32
    ].flatMap leBytes32,
    relocs := [] }

def wsMdpWin_0938 : CodeAtom :=
  { id := { unit := "__ws_mdp", idx := 0x938 }, align := 4,
    bytes := [
    0xf9400c29#32, 0x910f83e8#32, 0xaa1c03e1#32, 0xaa1c03f4#32,
    0xd63f0120#32, 0xf941f3fc#32, 0xb1000b9f#32, 0x54001301#32
    ].flatMap leBytes32,
    relocs := [] }

def wsMdpWin_0994 : CodeAtom :=
  { id := { unit := "__ws_mdp", idx := 0x994 }, align := 4,
    bytes := [
    0xf9400c29#32, 0x910f83e8#32, 0xaa1c03e1#32, 0xd63f0120#32,
    0xf941f3e8#32, 0xb1000d1f#32, 0x540008a1#32
    ].flatMap leBytes32,
    relocs := [] }

def wsMdpWin_09b8 : CodeAtom :=
  { id := { unit := "__ws_mdp", idx := 0x9b8 }, align := 4,
    bytes := [
    0xf9404bf7#32, 0xb40000ba#32, 0xaa1503e0#32, 0xaa1a03e1#32,
    0x52800022#32, 0x94000000#32, 0xf9423668#32, 0x3943c109#32,
    0x71000d3f#32, 0x54002661#32
    ].flatMap leBytes32,
    relocs := [
    { offset := 0x14, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
      addend := 0 }
  ] }

def wsMdpWin_0a28 : CodeAtom :=
  { id := { unit := "__ws_mdp", idx := 0xa28 }, align := 4,
    bytes := [
    0xb8471348#32, 0xb943e7e9#32, 0xf9420fea#32, 0xf9428279#32,
    0xf9004bf7#32, 0xf941fbf7#32, 0xb903cbe8#32, 0x395083e8#32,
    0xf941fff8#32, 0xb805b349#32, 0xf941f7e9#32, 0x381783a8#32,
    0xf94203e8#32, 0xf81703aa#32, 0xa90a57fb#32, 0xf9420bfb#32,
    0xf9427e75#32, 0xf90043e9#32, 0xf94207e9#32, 0xf9005fe8#32,
    0xf9400328#32, 0xf9003be9#32, 0xb4000068#32, 0xaa1503e0#32,
    0xd63f0100#32, 0xf9400721#32, 0xb4000081#32, 0xf9400b22#32,
    0xaa1503e0#32, 0x94000000#32, 0x36002e36#32
    ].flatMap leBytes32,
    relocs := [
    { offset := 0x74, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
      addend := 0 }
  ] }

def wsMdpWin_0ac0 : CodeAtom :=
  { id := { unit := "__ws_mdp", idx := 0xac0 }, align := 4,
    bytes := [
    0xf90043e8#32, 0xf943ca78#32, 0xf941fbe9#32, 0xf941ffe8#32,
    0xf9004bf7#32, 0xb943ebf7#32, 0xa90a57fb#32, 0xb943eff6#32,
    0xf94203f9#32, 0xa90ba7e8#32, 0xf9400308#32, 0xf94207fb#32,
    0xf943c675#32, 0xb4000068#32, 0xaa1503e0#32, 0xd63f0100#32,
    0xf9400701#32, 0xb4000081#32, 0xf9400b02#32, 0xaa1503e0#32,
    0x94000000#32, 0xf94043e8#32, 0xb100091f#32, 0x54003b21#32,
    0xf9432a68#32, 0x910f83e0#32, 0x9113e261#32, 0x52802b02#32,
    0xb9015517#32, 0xf9423668#32, 0xf9424275#32, 0xb940e908#32,
    0xb9064a68#32, 0x94000000#32, 0x910f83e1#32, 0xaa1503e0#32,
    0x94000000#32, 0xf9423668#32, 0xf9439261#32, 0xf9404909#32,
    0xb940ed15#32, 0xb940a118#32, 0x294f5917#32, 0xf100013f#32,
    0x1a9f07e8#32, 0xf90063e8#32, 0xb4000081#32, 0xf9438e60#32,
    0x52800022#32, 0x94000000#32, 0xf9439a61#32, 0xf9005ff5#32,
    0xb4000081#32, 0xf9439660#32, 0x52800022#32, 0x94000000#32,
    0xaa1f03f9#32, 0xaa1f03f5#32, 0x3913c67f#32, 0x9280002a#32,
    0x1400027e#32
    ].flatMap leBytes32,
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

def wsMdpWin_0bb4 : CodeAtom :=
  { id := { unit := "__ws_mdp", idx := 0xbb4 }, align := 4,
    bytes := [
    0xf9428278#32, 0xf941ffe9#32, 0xf94203e8#32, 0xf9004bf7#32,
    0xf941f7f7#32, 0xf941fbf6#32, 0xa90a57fb#32, 0xf94207f9#32,
    0xf9420bfb#32, 0xa90ba7e8#32, 0xf9400308#32, 0xf9420fe9#32,
    0xf9427e75#32, 0xf9003fe9#32, 0xb4000068#32, 0xaa1503e0#32,
    0xd63f0100#32, 0xf9400701#32, 0xb4000081#32, 0xf9400b02#32,
    0xaa1503e0#32, 0x94000000#32, 0xb100079f#32, 0x54003720#32,
    0xf9405fe2#32, 0x912a43e8#32, 0xaa1703e0#32, 0xaa1603e1#32,
    0xaa1903e3#32, 0x94000000#32, 0xf9454be8#32, 0xf9454ff6#32,
    0xf94553e9#32, 0xf94557f5#32, 0xf9455bf9#32, 0xb100091f#32,
    0x54003e41#32, 0xf901f675#32, 0xf94063f5#32, 0x52800028#32,
    0xf901ee76#32, 0x3913c668#32, 0xf901f269#32, 0xf901fa79#32,
    0xb40000bc#32, 0xaa1703e0#32, 0xaa1c03e1#32, 0x52800022#32,
    0x94000000#32, 0xf9404bf7#32, 0xb40000b5#32, 0xf9405fe0#32,
    0xaa1503e1#32, 0x52800022#32, 0x94000000#32, 0xaa1403fc#32,
    0xb40000bb#32, 0xf9403fe0#32, 0xaa1b03e1#32, 0x52800022#32,
    0x94000000#32, 0xf9423675#32, 0xf8490eb6#32, 0x94000000#32,
    0x528002a0#32, 0x52800021#32, 0x94000000#32, 0xb40148a0#32,
    0x90000008#32, 0x91000108#32, 0x52800069#32, 0x3dc00100#32,
    0xf840d108#32, 0x391003e9#32, 0x90000009#32, 0xf94053fb#32,
    0xaa0003f8#32, 0x3d800000#32, 0x3dc00120#32, 0xf800d008#32,
    0x528002a8#32, 0xf901fbe0#32, 0xf901ffe8#32, 0x3d801f40#32,
    0xb4013a36#32, 0x910f83e0#32, 0x94000000#32, 0xf9423668#32,
    0xf9024675#32, 0x9000000a#32, 0x294f5509#32, 0xf9400148#32,
    0x7100053f#32, 0x54013a61#32
    ].flatMap leBytes32,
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
    { offset := 0xd8, kind := .call26,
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
      target := .atom lanon_f338034f43cf1bed19add95adef97012_89Atom.id 0,
      addend := 0 },
    { offset := 0x114, kind := .addLo12,
      target := .atom lanon_f338034f43cf1bed19add95adef97012_89Atom.id 0,
      addend := 0 },
    { offset := 0x128, kind := .adrpHi21,
      target := .atom libsignal_cli_handshake_cst16_off30Atom.id 0,
      addend := 0 },
    { offset := 0x138, kind := .ldst128Lo12,
      target := .atom libsignal_cli_handshake_cst16_off30Atom.id 0,
      addend := 0 },
    { offset := 0x158, kind := .call26,
      target := .atom handshakeDropGlueSpeAtom.id 0,
      addend := 0 },
    { offset := 0x164, kind := .adrpHi21,
      target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false,
      addend := 0 },
    { offset := 0x16c, kind := .ldst64Lo12,
      target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false,
      addend := 0 }
  ] }

def wsMdpWin_0ea8 : CodeAtom :=
  { id := { unit := "__ws_mdp", idx := 0xea8 }, align := 4,
    bytes := [
    0xb940ed01#32, 0xf9400f08#32, 0xaa1603e0#32, 0xd63f0100#32,
    0xf94057f5#32, 0x910dc3fa#32, 0xf9027e60#32, 0xf9028261#32,
    0xf9400c29#32, 0x910f83e8#32, 0xaa1c03e1#32, 0xf9005bfc#32,
    0xd63f0120#32, 0xf941f3fc#32, 0xb1000b9f#32, 0x54000081#32,
    0x52800068#32, 0x39000368#32, 0x140001b4#32, 0xf9428278#32,
    0xf941ffe9#32, 0xf94203e8#32, 0xf9004bf7#32, 0xf941f7f6#32,
    0xf941fbf7#32, 0xa90a57fb#32, 0xf94207f9#32, 0xf9420bfb#32,
    0xa90ba7e8#32, 0xf9400308#32, 0xf9420ff4#32, 0xf9427e75#32,
    0xb4000068#32, 0xaa1503e0#32, 0xd63f0100#32, 0xf9400701#32,
    0xb4000081#32, 0xf9400b02#32, 0xaa1503e0#32, 0x94000000#32,
    0xb100079f#32, 0x54001c40#32, 0xf9405fe2#32, 0x912a43e8#32,
    0xaa1603e0#32, 0xaa1703e1#32, 0xaa1903e3#32, 0x94000000#32,
    0x396a43e8#32, 0x7100051f#32, 0x54001ca1#32
    ].flatMap leBytes32,
    relocs := [
    { offset := 0x9c, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
      addend := 0 },
    { offset := 0xbc, kind := .call26,
      target := .sym "_RNvXs5_NtNtCsaH01afIOROt_18libsignal_protocol5state13signed_prekeyNtNtCsam87zzszM7h_14libsignal_core5curve7KeyPairNtB5_12KeyPairSerde23from_public_and_private" false,
      addend := 0 }
  ] }

def wsMdpWin_1064 : CodeAtom :=
  { id := { unit := "__ws_mdp", idx := 0x1064 }, align := 4,
    bytes := [
    0x910b226b#32, 0xf94043ea#32, 0xb943cbe8#32, 0x91135d69#32,
    0xf9405fec#32, 0x9124c3f6#32, 0xf900012a#32, 0xb845b349#32,
    0x911e626a#32, 0xb9079a68#32, 0x91137d68#32, 0xf9423e61#32,
    0xb8003149#32, 0x9113bd69#32, 0xf9423a63#32, 0xf9000117#32,
    0x91139d68#32, 0x912a43f7#32, 0xf900012c#32, 0xf9403bec#32,
    0x9113fd69#32, 0xf9000118#32, 0x9113dd68#32, 0x385783ab#32,
    0xf900010c#32, 0xf85703a8#32, 0xf9404bf8#32, 0xad400540#32,
    0xf900013b#32, 0x911f3e69#32, 0x391f5e6b#32, 0xf9424675#32,
    0xf9000128#32, 0x3953c268#32, 0x911e6260#32, 0xad0006c0#32,
    0xad410940#32, 0xf9423669#32, 0xad010ac0#32, 0x91032122#32,
    0xad410301#32, 0xad400f02#32, 0x391083e8#32, 0x910f6268#32,
    0x3913c67f#32, 0xad0102e1#32, 0x3dc13260#32, 0x3dc13661#32,
    0xad000ee2#32, 0x3dc12e62#32, 0xad040740#32, 0x3dc13a60#32,
    0x3d801f42#32, 0x3ccc8122#32, 0x3d802b40#32, 0xad400500#32,
    0xad0f8740#32, 0x3ccd8120#32, 0x3cca8121#32, 0xad198342#32,
    0x3ccb8122#32, 0x3d811f41#32, 0x3d812342#32, 0x94000000#32,
    0xad4006c0#32, 0x91196268#32, 0x911a6269#32, 0x3dc02b43#32,
    0x391e0660#32, 0x91196260#32, 0xaa1803e1#32, 0xf9039e75#32,
    0xad000500#32, 0xad410ac0#32, 0x3d81de63#32, 0xad010900#32,
    0xad4006e0#32, 0x395083e8#32, 0xad000520#32, 0xad4102e2#32,
    0x391e0268#32, 0x911c6268#32, 0xad010122#32, 0xad440740#32,
    0x3dc01f42#32, 0x3d81d660#32, 0x3d81da61#32, 0xad4f8740#32,
    0x3d81d262#32, 0xad000500#32, 0xad598740#32, 0x911b6268#32,
    0xad000500#32, 0x3dc12340#32, 0x3dc11f41#32, 0x911be268#32,
    0xad000101#32, 0x910f83e8#32, 0x94000000#32, 0xf941f3f5#32,
    0xf941f7f7#32, 0xf941fbf4#32, 0xf941fff8#32, 0xf94203f6#32,
    0xf94207f9#32, 0xb10006bf#32, 0xf9420bfb#32, 0x540018a0#32,
    0x910f83e8#32, 0x912a43e0#32, 0x52802402#32, 0x9100e101#32,
    0x94000000#32, 0x9114c260#32, 0x912a43e1#32, 0x52802402#32,
    0xf9027e75#32, 0xf9028277#32, 0xf9028674#32, 0xf9028a78#32,
    0xf9028e76#32, 0xf9029279#32, 0xf902967b#32, 0x94000000#32,
    0xf9421268#32, 0x9113e269#32, 0xf9420e60#32, 0xf9032a69#32,
    0xf9401108#32, 0xd63f0100#32, 0xa94a57fb#32, 0xf9404bf7#32,
    0xf903c660#32, 0xf903ca61#32, 0x17fffdc6#32
    ].flatMap leBytes32,
    relocs := [
    { offset := 0xfc, kind := .call26,
      target := .sym "_RNvMNtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB2_11IdentityKey15is_same_account" false,
      addend := 0 },
    { offset := 0x188, kind := .call26,
      target := .sym "_RNvNtCsaH01afIOROt_18libsignal_protocol7ratchet22initialize_bob_session" false,
      addend := 0 },
    { offset := 0x1c0, kind := .call26,
      target := .sym "memcpy" false,
      addend := 0 },
    { offset := 0x1ec, kind := .call26,
      target := .sym "memcpy" false,
      addend := 0 }
  ] }

def wsMdpWin_1304 : CodeAtom :=
  { id := { unit := "__ws_mdp", idx := 0x1304 }, align := 4,
    bytes := [
    0xb94a97e8#32, 0x912a43ed#32, 0x9124c3ec#32, 0xb84011a9#32,
    0xf94567ea#32, 0xf9404bf7#32, 0xb8003188#32, 0x396b43e8#32,
    0xf9455beb#32, 0xb90933e9#32, 0x2a0903e9#32, 0x3cc081a0#32,
    0x390fa3e8#32, 0xb8403188#32, 0x910b226c#32, 0xf901f3ea#32,
    0xf94557ea#32, 0x3cc281a1#32, 0xb90002e9#32, 0x910f3e69#32,
    0xf94057f5#32, 0xb80032e8#32, 0xf94063f8#32, 0xf80e718a#32,
    0xf941f3e8#32, 0x394fa3ea#32, 0x3c8d7180#32, 0xf80ef18b#32,
    0x3c8f7181#32, 0xf9000128#32, 0x390f5e6a#32, 0xb40000bc#32,
    0xaa1603e0#32, 0xaa1c03e1#32, 0x52800022#32, 0x94000000#32,
    0xb40000b8#32, 0xf9405fe0#32, 0xaa1803e1#32, 0x52800022#32,
    0x94000000#32, 0xf9405bfc#32, 0xb40000bb#32, 0xaa1403e0#32,
    0xaa1b03e1#32, 0x52800022#32, 0x94000000#32, 0xf9423668#32,
    0xf9404909#32, 0xb4010209#32, 0xf9420269#32, 0xb940a101#32,
    0xf941fe60#32, 0xf9400d28#32, 0xd63f0100#32, 0xf94053fb#32,
    0xf9027e60#32, 0xf9028261#32, 0x17fffd53#32
    ].flatMap leBytes32,
    relocs := [
    { offset := 0x8c, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
      addend := 0 },
    { offset := 0xa0, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
      addend := 0 },
    { offset := 0xb8, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
      addend := 0 }
  ] }

def wsMdpWin_15a8 : CodeAtom :=
  { id := { unit := "__ws_mdp", idx := 0x15a8 }, align := 4,
    bytes := [
    0xf94053e9#32, 0x52800028#32, 0xb1000d5f#32, 0x39000128#32,
    0x54000121#32, 0xf94057f5#32, 0x52800088#32, 0xf9406be9#32,
    0x390002a8#32, 0x92800048#32, 0xf9000128#32, 0x52800088#32,
    0x14000782#32, 0x2a1703e8#32, 0xf9404be0#32, 0xaa1b03f4#32,
    0xaa168116#32, 0xf94063e8#32, 0xaa1503fb#32, 0xaa0a03f5#32,
    0xb3607f08#32, 0xaa0803f8#32, 0x94000000#32, 0xd348fec8#32,
    0xb1000abf#32, 0x540000c1#32, 0xf9419a79#32, 0xf941c67b#32,
    0x912a43ea#32, 0xf9405feb#32, 0x14000006#32, 0xf9405feb#32,
    0xb378df79#32, 0x912a43ea#32, 0xaa1403fb#32, 0xd360fd6d#32,
    0xb378dd17#32, 0x52800028#32, 0xb1000abf#32, 0xf9012a75#32,
    0x390e4268#32, 0xf9012e77#32, 0xf9013278#32, 0xb9026a6b#32,
    0xb9026e6d#32, 0xf9013a79#32, 0xf9013e7b#32, 0x54000661#32,
    0x5280006a#32, 0x91096268#32, 0x910a626b#32, 0x390eb3ea#32,
    0xa947266a#32, 0x3dc00100#32, 0xb9401108#32, 0xf90033fb#32,
    0x910843fb#32, 0xf901e7ff#32, 0xf901d3e9#32, 0x910eb3e9#32,
    0x3d800160#32, 0xaa1303eb#32, 0xb902aa68#32, 0x910e83e8#32,
    0xf901dbe9#32, 0xf9404269#32, 0xf901e3e8#32, 0xf84f8d68#32,
    0xf901dfea#32, 0xf90053ea#32, 0x3941c14a#32, 0xb100051f#32,
    0xa90727f9#32, 0x52800109#32, 0xd1006168#32, 0xb900abea#32,
    0xf901ebe9#32, 0xf9002feb#32, 0xf90037e8#32, 0xf901efff#32,
    0xf9005bfc#32, 0x540036e0#32, 0xf9408676#32, 0xb9424268#32,
    0xb900c3e8#32, 0xf9005ff6#32, 0xb4000a96#32, 0xf9408275#32,
    0x94000000#32, 0xaa1603e0#32, 0x52800021#32, 0x94000000#32,
    0xb400f3a0#32, 0xaa1503e1#32, 0xaa1603e2#32, 0xf9004be0#32,
    0x94000000#32, 0x1400004b#32
    ].flatMap leBytes32,
    relocs := [
    { offset := 0x58, kind := .call26,
      target := .atom dropGlueProcessPrekeyImplAtom.id 0,
      addend := 0 },
    { offset := 0x160, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
      addend := 0 },
    { offset := 0x16c, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false,
      addend := 0 },
    { offset := 0x180, kind := .call26,
      target := .sym "memcpy" false,
      addend := 0 }
  ] }

def wsMdpWin_1858 : CodeAtom :=
  { id := { unit := "__ws_mdp", idx := 0x1858 }, align := 4,
    bytes := [
    0xf9409277#32, 0x9124c3f6#32, 0xb4000197#32, 0xf9408e75#32,
    0x94000000#32, 0xaa1703e0#32, 0x52800021#32, 0x94000000#32,
    0xb400e960#32, 0xaa1503e1#32, 0xaa1703e2#32, 0xf90043e0#32,
    0x94000000#32, 0x14000003#32, 0x52800028#32, 0xf90043e8#32,
    0xf9409e78#32, 0xb4000198#32, 0xf9409a75#32, 0x94000000#32,
    0xaa1803e0#32, 0x52800021#32, 0x94000000#32, 0xb400e660#32,
    0xaa1503e1#32, 0xaa1803e2#32, 0xf9001fe0#32, 0x94000000#32,
    0x14000003#32, 0x52800028#32, 0xf9001fe8#32, 0xf940c668#32,
    0xb9424669#32, 0xb100051f#32, 0xb90047e9#32, 0x540001e0#32,
    0x910f83e0#32, 0x91062261#32, 0x94000000#32, 0x3cc98340#32,
    0x3cca8341#32, 0x3ccb8342#32, 0xf941f3f4#32, 0xad0106c0#32,
    0x3ccc8340#32, 0x3cc78341#32, 0xad0202c2#32, 0x3cc88340#32,
    0xad0002c1#32, 0x14000002#32, 0x92800014#32, 0xf940aa7c#32,
    0xa904dff8#32, 0xb40004bc#32, 0x52800d08#32, 0xf940a678#32,
    0x9b087f95#32, 0x94000000#32, 0xaa1503e0#32, 0x52800101#32,
    0x94000000#32, 0xb400e320#32, 0x52800d08#32, 0xaa0003f9#32,
    0xaa1f03f5#32, 0x9b087f96#32, 0xaa1c03f7#32, 0xaa1803e1#32,
    0xeb1502df#32, 0x540002c0#32, 0x910f83e0#32, 0xd10006f7#32,
    0x9101a038#32, 0x8b15033a#32, 0x94000000#32, 0x910dc3e8#32,
    0x9101a2b5#32, 0xaa1803e1#32, 0xad450500#32, 0x3dc03102#32,
    0x3d801742#32, 0xad018740#32, 0xad440d01#32, 0x3dc01d00#32,
    0xf94223e8#32, 0xad000740#32, 0xf9003348#32, 0x3d800b43#32,
    0xb5fffd97#32, 0x14000002#32, 0x52800119#32, 0xf940fa68#32,
    0xb100051f#32, 0x54000260#32, 0xb9420a69#32
    ].flatMap leBytes32,
    relocs := [
    { offset := 0x10, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
      addend := 0 },
    { offset := 0x1c, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false,
      addend := 0 },
    { offset := 0x30, kind := .call26,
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
    { offset := 0x98, kind := .call26,
      target := .atom handshakeChainCloneAtom.id 0,
      addend := 0 },
    { offset := 0xe4, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
      addend := 0 },
    { offset := 0xf0, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false,
      addend := 0 },
    { offset := 0x128, kind := .call26,
      target := .atom handshakeChainCloneAtom.id 0,
      addend := 0 }
  ] }

def wsMdpWin_19d4 : CodeAtom :=
  { id := { unit := "__ws_mdp", idx := 0x19d4 }, align := 4,
    bytes := [
    0xb9420e68#32, 0xf941027a#32, 0x290523e9#32, 0xb9421a68#32,
    0xb90027e8#32, 0xb40001da#32, 0xf940fe75#32, 0x94000000#32,
    0xaa1a03e0#32, 0x52800021#32, 0x94000000#32, 0xb400dcc0#32,
    0xaa1503e1#32, 0xaa1a03e2#32, 0xf9000fe0#32, 0x94000000#32,
    0x14000005#32, 0x9280001a#32, 0x14000005#32, 0x52800028#32,
    0xf9000fe8#32, 0xf9410a68#32, 0xf9000be8#32, 0xf9411268#32,
    0xb100051f#32, 0x54000200#32, 0xf9411a76#32, 0xb9423a68#32,
    0xb90023e8#32, 0xb40001d6#32, 0xf9411675#32, 0x94000000#32,
    0xaa1603e0#32, 0x52800021#32, 0x94000000#32, 0xb400d960#32,
    0xaa1503e1#32, 0xaa1603e2#32, 0xf90007e0#32, 0x94000000#32,
    0x14000005#32, 0x92800016#32, 0x14000003#32, 0x52800028#32,
    0xf90007e8#32, 0xf940b678#32, 0xfd412668#32, 0xf9001bf4#32,
    0xb40001b8#32, 0xf940b275#32, 0x94000000#32, 0xaa1803e0#32,
    0x52800021#32, 0x94000000#32, 0xb400d6a0#32, 0xaa1503e1#32,
    0xaa1803e2#32, 0xaa0003f7#32, 0xaa1a03f4#32, 0x94000000#32,
    0x14000003#32, 0xaa1a03f4#32, 0x52800037#32, 0xf940c27a#32,
    0xb40001ba#32, 0xf940be7b#32, 0x94000000#32, 0xaa1a03e0#32,
    0x52800021#32, 0x94000000#32, 0xb400d560#32, 0xaa1b03e1#32,
    0xaa1a03e2#32, 0xaa0003f5#32, 0x94000000#32, 0x910843fb#32,
    0x14000002#32, 0x52800035#32, 0x9124c3e9#32
    ].flatMap leBytes32,
    relocs := [
    { offset := 0x1c, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
      addend := 0 },
    { offset := 0x28, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false,
      addend := 0 },
    { offset := 0x3c, kind := .call26,
      target := .sym "memcpy" false,
      addend := 0 },
    { offset := 0x7c, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
      addend := 0 },
    { offset := 0x88, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false,
      addend := 0 },
    { offset := 0x9c, kind := .call26,
      target := .sym "memcpy" false,
      addend := 0 },
    { offset := 0xc8, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
      addend := 0 },
    { offset := 0xd4, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false,
      addend := 0 },
    { offset := 0xec, kind := .call26,
      target := .sym "memcpy" false,
      addend := 0 },
    { offset := 0x108, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
      addend := 0 },
    { offset := 0x114, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false,
      addend := 0 },
    { offset := 0x128, kind := .call26,
      target := .sym "memcpy" false,
      addend := 0 }
  ] }

def wsMdpWin_1b10 : CodeAtom :=
  { id := { unit := "__ws_mdp", idx := 0x1b10 }, align := 4,
    bytes := [
    0x912a43e8#32, 0xf9056ffc#32, 0xad410520#32, 0xf90573f9#32,
    0xf90577fc#32, 0xf9057bf8#32, 0x3c8b8100#32, 0x3c8c8101#32,
    0xad420520#32, 0xf9057ff7#32, 0xf90583f8#32, 0x3c8d8100#32,
    0x3c8e8101#32, 0xad400520#32, 0xf9404be9#32, 0xf90587fa#32,
    0xf9058bf5#32, 0x3c898100#32, 0x3c8a8101#32, 0xf9405fe8#32,
    0xf9054fe9#32, 0xf94043e9#32, 0xf9054be8#32, 0xf90553e8#32,
    0xa944abe8#32, 0xf9055be9#32, 0xf9058ffa#32, 0xf90563e8#32,
    0xf9056be8#32, 0xa94327e8#32, 0xf90567e9#32, 0xf90593e8#32,
    0xf9400fe8#32, 0xf90557ea#32, 0xf905cbe8#32, 0x294523e9#32,
    0xf9055fea#32, 0xf905c7f4#32, 0xb90ba7e8#32, 0xf9400be8#32,
    0xb90ba3e9#32, 0xb940c3e9#32, 0xf905d7e8#32, 0xb94027e8#32,
    0x7100013f#32, 0xb90bdbe9#32, 0xb90bb3e8#32, 0xf94007e8#32,
    0xf905cff4#32, 0xf905e3e8#32, 0xb94023e8#32, 0xf905dff6#32,
    0xb90bd3e8#32, 0x52800048#32, 0x1a890108#32, 0xb94047e9#32,
    0xf905e7f6#32, 0xfd05f3e8#32, 0xb90bdfe9#32, 0xb940abe9#32,
    0x6b09011f#32, 0x54000a81#32, 0xf941d3e2#32, 0x394eb3e5#32,
    0x9109c3e0#32, 0xf9403fe3#32, 0xf94053e4#32, 0x912a43e1#32,
    0x2a1f03e6#32, 0x94000000#32, 0xf9413bf7#32, 0xf9405bfc#32,
    0x910dc3fa#32, 0xf9403bf9#32, 0xb1000aff#32, 0x540084c1#32
    ].flatMap leBytes32,
    relocs := [
    { offset := 0x114, kind := .call26,
      target := .atom tryDecryptWithStateAtom.id 0,
      addend := 0 }
  ] }

def wsMdpWin_1db0 : CodeAtom :=
  { id := { unit := "__ws_mdp", idx := 0x1db0 }, align := 4,
    bytes := [
    0x910006a9#32, 0x912a43e0#32, 0xad000500#32, 0x3d800902#32,
    0xf901efe9#32, 0x94000000#32, 0xf9407a68#32, 0x92800009#32,
    0xf901f3e9#32, 0xb4007528#32, 0x52800309#32, 0xf940767a#32,
    0xaa1f03f9#32, 0x9b096908#32, 0x9124c3f8#32, 0x5280003c#32,
    0xf9005fe8#32, 0x90000008#32, 0x3dc00100#32, 0x90000008#32,
    0x3d8033e0#32, 0x3dc00100#32, 0x90000008#32, 0x3d8027e0#32,
    0x3dc00100#32, 0x90000008#32, 0xfd400108#32, 0x90000008#32,
    0xfd400109#32, 0x3d8023e0#32, 0x14000011#32
    ].flatMap leBytes32,
    relocs := [
    { offset := 0x14, kind := .call26,
      target := .atom handshakeDropGlueSessionStructureAtom.id 0,
      addend := 0 },
    { offset := 0x44, kind := .adrpHi21,
      target := .atom libsignal_cli_handshake_cst16_off20Atom.id 0,
      addend := 0 },
    { offset := 0x48, kind := .ldst128Lo12,
      target := .atom libsignal_cli_handshake_cst16_off20Atom.id 0,
      addend := 0 },
    { offset := 0x4c, kind := .adrpHi21,
      target := .atom libsignal_cli_handshake_cst16_off50Atom.id 0,
      addend := 0 },
    { offset := 0x54, kind := .ldst128Lo12,
      target := .atom libsignal_cli_handshake_cst16_off50Atom.id 0,
      addend := 0 },
    { offset := 0x58, kind := .adrpHi21,
      target := .atom libsignal_cli_handshake_cst16_off70Atom.id 0,
      addend := 0 },
    { offset := 0x60, kind := .ldst128Lo12,
      target := .atom libsignal_cli_handshake_cst16_off70Atom.id 0,
      addend := 0 },
    { offset := 0x64, kind := .adrpHi21,
      target := .atom cst8_off18Atom.id 0,
      addend := 0 },
    { offset := 0x68, kind := .ldst64Lo12,
      target := .atom cst8_off18Atom.id 0,
      addend := 0 },
    { offset := 0x6c, kind := .adrpHi21,
      target := .atom cst8_off10Atom.id 0,
      addend := 0 },
    { offset := 0x70, kind := .ldst64Lo12,
      target := .atom cst8_off10Atom.id 0,
      addend := 0 }
  ] }

def wsMdpWin_1e6c : CodeAtom :=
  { id := { unit := "__ws_mdp", idx := 0x1e6c }, align := 4,
    bytes := [
    0x6f00e400#32, 0xa940a748#32, 0x9124c3f5#32, 0x9105230a#32,
    0x912a43fb#32, 0xa9007d5f#32, 0x5280010a#32, 0xf90493e8#32,
    0x92800008#32, 0x3c810300#32, 0x3c828300#32, 0x3d8012a0#32,
    0x3c8582a0#32, 0x3c870300#32, 0x3dc033e0#32, 0xf9052fe8#32,
    0xf90517e8#32, 0x912483e8#32, 0xf90497e9#32, 0xf9049bff#32,
    0xf9049ffc#32, 0xf904abfc#32, 0xf904b7fc#32, 0xf904c3ea#32,
    0xf904cffc#32, 0xf904dbfc#32, 0x3c8882a0#32, 0xf81683a8#32,
    0xb50010c9#32
    ].flatMap leBytes32,
    relocs := [] }

def wsMdpWin_1f20 : CodeAtom :=
  { id := { unit := "__ws_mdp", idx := 0x1f20 }, align := 4,
    bytes := [
    0x911f83e0#32, 0x911583e1#32, 0x52802802#32, 0x94000000#32,
    0x91006300#32, 0x911f83e1#32, 0x52802802#32, 0xf90493f9#32,
    0x94000000#32, 0xb94a7be8#32, 0x52800049#32, 0xf9049bfb#32,
    0xf9049ff6#32, 0x7100011f#32, 0xf904a3f7#32, 0x1a880128#32,
    0xb940abe9#32, 0x6b09011f#32, 0x54000541#32, 0xf941d3e2#32,
    0x394eb3e5#32, 0x9109c3e0#32, 0xf9403fe3#32, 0xf94053e4#32,
    0x9124c3e1#32, 0x52800026#32, 0x94000000#32, 0xf9413be8#32,
    0x910843fb#32, 0xb100091f#32, 0x54006dc0#32
    ].flatMap leBytes32,
    relocs := [
    { offset := 0xc, kind := .call26,
      target := .sym "memcpy" false,
      addend := 0 },
    { offset := 0x20, kind := .call26,
      target := .sym "memcpy" false,
      addend := 0 },
    { offset := 0x68, kind := .call26,
      target := .atom tryDecryptWithStateAtom.id 0,
      addend := 0 }
  ] }

def wsMdpWin_209c : CodeAtom :=
  { id := { unit := "__ws_mdp", idx := 0x209c }, align := 4,
    bytes := [
    0xf944c3e8#32, 0x52800d09#32, 0x3dc00f60#32, 0x9b0922c8#32,
    0x3d800d00#32, 0x3dc01360#32, 0x3d801100#32, 0x3dc01760#32,
    0x3d801500#32, 0xf9457be9#32, 0xf9003109#32, 0x910006c9#32,
    0x3dc00360#32, 0x3d800100#32, 0x3dc00760#32, 0x3d800500#32,
    0x3dc00b60#32, 0x3d800900#32, 0xf904c7e9#32, 0xf85683a8#32,
    0xf9400508#32, 0xb40025e8#32, 0xd10263a0#32, 0x94000000#32,
    0xaa0103f6#32, 0x37004d40#32, 0xd360fec8#32, 0xb5002328#32,
    0x92400ac0#32, 0xf100181f#32, 0x54002362#32, 0x53037ec1#32,
    0x34002381#32, 0x51000428#32, 0x7100391f#32, 0x54000828#32,
    0x9000000b#32, 0x9100016b#32, 0x10000089#32, 0x3868696a#32,
    0x8b0a0929#32, 0xd61f0120#32, 0xb5003520#32, 0xd10263a0#32,
    0x94000000#32, 0x360015c0#32, 0xb4fffca1#32, 0x140001ac#32,
    0x91018301#32, 0xd10263a2#32, 0x94000000#32, 0xb4fffc00#32,
    0x1400016b#32, 0xb5002e60#32, 0xd10263a0#32, 0x94000000#32,
    0x36000e80#32, 0xb4fffb41#32, 0x14000176#32, 0x9101e301#32,
    0xd10263a2#32, 0x94000000#32, 0xb4fffaa0#32, 0x14000145#32,
    0xf944e3e8#32, 0xb100051f#32, 0x54000141#32, 0x3dc033e0#32,
    0x52800108#32, 0xf904e3ff#32, 0xf904e7fc#32, 0xa90a7f1f#32,
    0xa90bff1f#32, 0xf904f3fc#32, 0xf904ffe8#32, 0x3d8036a0#32,
    0x91024301#32, 0xd10263a2#32, 0x94000000#32, 0xb4fff880#32,
    0x14000146#32, 0xf9452fe8#32, 0xb100051f#32, 0x540000a1#32,
    0xf9052fff#32, 0xf90533fc#32, 0xf90537ff#32, 0xb90a73ff#32,
    0xf100081f#32, 0x54003441#32, 0xd10263a0#32, 0x94000000#32,
    0x36000a40#32, 0xb4fff6c1#32, 0x140001cf#32, 0x9100c301#32,
    0xd10263a2#32, 0x94000000#32, 0xb4fff620#32, 0x1400018f#32,
    0xd10263a2#32, 0x52800c83#32, 0x94000000#32, 0xb4fff580#32,
    0x140000da#32, 0x91006301#32, 0xd10263a2#32, 0x94000000#32,
    0xb4fff4e0#32, 0x14000176#32, 0x9124c3e1#32, 0xd10263a2#32,
    0x94000000#32, 0xb4fff440#32, 0x14000158#32, 0xf100081f#32,
    0x54002321#32, 0xd10243a8#32, 0x3dc033e0#32, 0xd10243a1#32,
    0xa9017d1f#32, 0x52800108#32, 0xd10263a2#32, 0xa93773bf#32,
    0xa9397fbc#32, 0xa93a23bf#32, 0x3d806b60#32, 0x94000000#32,
    0xb5003020#32, 0xad4d0760#32, 0xf85d03a8#32, 0xf944c7f6#32,
    0xf9057be8#32, 0xf944bfe8#32, 0xad020760#32, 0xad4b0b60#32,
    0xeb0802df#32, 0xad000b60#32, 0xad4c0760#32, 0xad010760#32,
    0x54ffee81#32, 0x91012300#32, 0x94000000#32, 0x17ffff71#32,
    0xf94517e8#32, 0xb100051f#32, 0x540000e1#32, 0xf90517ff#32,
    0xf9051bfc#32, 0xf9051fff#32, 0xb90a43ff#32, 0xf90527ff#32,
    0xb90a53ff#32, 0xf100081f#32, 0x54002a41#32, 0xd10263a0#32,
    0x94000000#32, 0x36000800#32, 0xb4ffeea1#32, 0x140001da#32,
    0xb5001a60#32, 0xd10263a0#32, 0x94000000#32, 0x360010c0#32,
    0xb4ffede1#32, 0x140000d6#32, 0xb5002260#32, 0xd10263a0#32,
    0x94000000#32, 0x36001040#32, 0xb4ffed21#32, 0x14000116#32,
    0xb90a7fe1#32, 0x17ffff66#32
    ].flatMap leBytes32,
    relocs := [
    { offset := 0x5c, kind := .call26,
      target := .atom handshakeDecodeVarintAtom.id 0,
      addend := 0 },
    { offset := 0x90, kind := .adrpHi21,
      target := .atom messageDecryptPrekeyJtAtom.id 0,
      addend := 0 },
    { offset := 0x94, kind := .addLo12,
      target := .atom messageDecryptPrekeyJtAtom.id 0,
      addend := 0 },
    { offset := 0xb0, kind := .call26,
      target := .atom handshakeDecodeVarintAtom.id 0,
      addend := 0 },
    { offset := 0xc8, kind := .call26,
      target := .atom handshakeBytesMergeAtom.id 0,
      addend := 0 },
    { offset := 0xdc, kind := .call26,
      target := .atom handshakeDecodeVarintAtom.id 0,
      addend := 0 },
    { offset := 0xf4, kind := .call26,
      target := .atom handshakeBytesMergeAtom.id 0,
      addend := 0 },
    { offset := 0x138, kind := .call26,
      target := .atom handshakeMessageMergeChainAtom.id 0,
      addend := 0 },
    { offset := 0x16c, kind := .call26,
      target := .atom handshakeDecodeVarintAtom.id 0,
      addend := 0 },
    { offset := 0x184, kind := .call26,
      target := .atom handshakeBytesMergeAtom.id 0,
      addend := 0 },
    { offset := 0x198, kind := .call26,
      target := .atom rINvNtCslxaXlBbp2xk_5prost8encoding10skip_fieldQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId 0,
      addend := 0 },
    { offset := 0x1ac, kind := .call26,
      target := .atom handshakeBytesMergeAtom.id 0,
      addend := 0 },
    { offset := 0x1c0, kind := .call26,
      target := .atom handshakeBytesMergeAtom.id 0,
      addend := 0 },
    { offset := 0x1fc, kind := .call26,
      target := .atom handshakeMessageMergeChainAtom.id 0,
      addend := 0 },
    { offset := 0x238, kind := .call26,
      target := .sym "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainE8grow_oneBU_" false,
      addend := 0 },
    { offset := 0x270, kind := .call26,
      target := .atom handshakeDecodeVarintAtom.id 0,
      addend := 0 },
    { offset := 0x288, kind := .call26,
      target := .atom handshakeDecodeVarintAtom.id 0,
      addend := 0 },
    { offset := 0x2a0, kind := .call26,
      target := .atom handshakeDecodeVarintAtom.id 0,
      addend := 0 }
  ] }

def wsMdpWin_2408 : CodeAtom :=
  { id := { unit := "__ws_mdp", idx := 0x2408 }, align := 4,
    bytes := [
    0xb90a7be1#32, 0x17ffff37#32
    ].flatMap leBytes32,
    relocs := [] }

def wsMdpWin_2540 : CodeAtom :=
  { id := { unit := "__ws_mdp", idx := 0x2540 }, align := 4,
    bytes := [
    0xb90a87e1#32, 0x17fffee9#32, 0xb90a83e1#32, 0x17fffee7#32
    ].flatMap leBytes32,
    relocs := [] }

def wsMdpWin_25ac : CodeAtom :=
  { id := { unit := "__ws_mdp", idx := 0x25ac }, align := 4,
    bytes := [
    0xf9449bfb#32, 0xf9449ff6#32, 0x911f83e0#32, 0xf944a3f7#32,
    0x91006301#32, 0x52802802#32, 0x912a43f5#32, 0x94000000#32,
    0xb100077f#32, 0x54000180#32, 0x911a83e0#32, 0x911f83e1#32,
    0x52802802#32, 0x94000000#32, 0x911583e0#32, 0x911a83e1#32,
    0x52802802#32, 0x94000000#32, 0xb1000b7f#32, 0x54ffc941#32,
    0x1400019f#32
    ].flatMap leBytes32,
    relocs := [
    { offset := 0x1c, kind := .call26,
      target := .sym "memcpy" false,
      addend := 0 },
    { offset := 0x34, kind := .call26,
      target := .sym "memcpy" false,
      addend := 0 },
    { offset := 0x44, kind := .call26,
      target := .sym "memcpy" false,
      addend := 0 }
  ] }

def wsMdpWin_2c90 : CodeAtom :=
  { id := { unit := "__ws_mdp", idx := 0x2c90 }, align := 4,
    bytes := [
    0xf941fbe8#32, 0x3dc01f40#32, 0x912a43e0#32, 0x52802b02#32,
    0xf90147e8#32, 0x910f83e8#32, 0x91008101#32, 0x3c868360#32,
    0x94000000#32, 0xf94037e0#32, 0x912a43e2#32, 0xaa1603e1#32,
    0x94000000#32, 0x92800037#32, 0xf9403bf9#32, 0xf9013bf7#32,
    0x14000163#32
    ].flatMap leBytes32,
    relocs := [
    { offset := 0x20, kind := .call26,
      target := .sym "memcpy" false,
      addend := 0 },
    { offset := 0x30, kind := .call26,
      target := .sym "_RNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord19promote_old_session" false,
      addend := 0 }
  ] }

def wsMdpWin_2cd4 : CodeAtom :=
  { id := { unit := "__ws_mdp", idx := 0x2cd4 }, align := 4,
    bytes := [
    0xd28000c8#32, 0xf2f00008#32, 0x91004508#32, 0xeb0802ff#32,
    0x54000081#32, 0x912a43e0#32, 0x94000000#32, 0x1400016f#32,
    0xad430760#32, 0x90000001#32, 0x91000021#32, 0x3dc02362#32,
    0x910ec3e0#32, 0x912a43e3#32, 0x910f83e4#32, 0x528000e2#32,
    0xad038740#32, 0x3d802742#32, 0x94000000#32, 0xf941eff5#32,
    0xf941e7e8#32, 0xeb0802bf#32, 0x54000061#32, 0x910f23e0#32,
    0x94000000#32, 0xad430760#32, 0x52800608#32, 0x3dc02362#32,
    0xf941ebe9#32, 0x9b0826a8#32, 0x17fffc19#32
    ].flatMap leBytes32,
    relocs := [
    { offset := 0x18, kind := .call26,
      target := .atom handshakeDropGlueSessionStructureAtom.id 0,
      addend := 0 },
    { offset := 0x24, kind := .adrpHi21,
      target := .atom lanon_f338034f43cf1bed19add95adef97012_17Atom.id 0,
      addend := 0 },
    { offset := 0x28, kind := .addLo12,
      target := .atom lanon_f338034f43cf1bed19add95adef97012_17Atom.id 0,
      addend := 0 },
    { offset := 0x48, kind := .call26,
      target := .atom tryDecryptFromRecordClosureAtom.id 0,
      addend := 0 },
    { offset := 0x60, kind := .call26,
      target := .sym "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorE8grow_oneBQ_" false,
      addend := 0 }
  ] }

def wsMdpWin_2d50 : CodeAtom :=
  { id := { unit := "__ws_mdp", idx := 0x2d50 }, align := 4,
    bytes := [
    0x3cc68360#32, 0xf94147e8#32, 0x910dc3fa#32, 0x3d805aa0#32,
    0xf81803a8#32, 0x90000008#32, 0xf9400108#32, 0xf9405bfc#32,
    0xf1000d1f#32, 0x54000763#32
    ].flatMap leBytes32,
    relocs := [
    { offset := 0x14, kind := .adrpHi21,
      target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false,
      addend := 0 },
    { offset := 0x18, kind := .ldst64Lo12,
      target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false,
      addend := 0 }
  ] }

def wsMdpWin_2e60 : CodeAtom :=
  { id := { unit := "__ws_mdp", idx := 0x2e60 }, align := 4,
    bytes := [
    0x912a43e0#32, 0x9124c3e1#32, 0x52802b02#32, 0x94000000#32,
    0xf941f3e1#32, 0xf94493f6#32, 0xb100043f#32, 0x54000100#32,
    0xb4000081#32, 0xf941f7e0#32, 0x52800022#32, 0x94000000#32,
    0x910f83e8#32, 0x91008100#32, 0x94000000#32, 0xf85803a8#32,
    0x3dc05aa0#32, 0x912a43e1#32, 0x52802b02#32, 0xf901fff6#32,
    0xf901fbe8#32, 0x910f83e8#32, 0x91008100#32, 0x3d801f40#32,
    0x94000000#32, 0xf941f3e8#32, 0xb100051f#32, 0x54ffee21#32
    ].flatMap leBytes32,
    relocs := [
    { offset := 0xc, kind := .call26,
      target := .sym "memcpy" false,
      addend := 0 },
    { offset := 0x2c, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
      addend := 0 },
    { offset := 0x38, kind := .call26,
      target := .atom handshakeDropGlueSessionStructureAtom.id 0,
      addend := 0 },
    { offset := 0x60, kind := .call26,
      target := .sym "memcpy" false,
      addend := 0 }
  ] }

def wsMdpWin_325c : CodeAtom :=
  { id := { unit := "__ws_mdp", idx := 0x325c }, align := 4,
    bytes := [
    0xf941eff8#32, 0xf941ebf6#32, 0xb4000378#32, 0xaa1603f5#32,
    0xaa1503e0#32, 0x94000000#32, 0xf1000718#32, 0x9100c2b5#32,
    0x54ffff81#32, 0x14000014#32
    ].flatMap leBytes32,
    relocs := [
    { offset := 0x14, kind := .call26,
      target := .atom handshakeDropGlueSpeAtom.id 0,
      addend := 0 }
  ] }

def wsMdpWin_32d0 : CodeAtom :=
  { id := { unit := "__ws_mdp", idx := 0x32d0 }, align := 4,
    bytes := [
    0xf941e7e8#32, 0xb40000c8#32, 0x8b080508#32, 0xaa1603e0#32,
    0x52800102#32, 0xd37ced01#32, 0x94000000#32, 0x3cc6c360#32,
    0xb9428fe8#32, 0xb1000aff#32, 0xb9427bf6#32, 0x3d801360#32,
    0xb90263e8#32, 0x540001e1#32, 0xb94263e8#32, 0x3dc01360#32,
    0x910a1269#32, 0xa949aa60#32, 0xaa1903e1#32, 0xb9028276#32,
    0xf94033e2#32, 0xb9029668#32, 0x3d800120#32, 0xf9401548#32,
    0xd63f0100#32, 0xf9016660#32, 0xf9016a61#32, 0x17fff349#32
    ].flatMap leBytes32,
    relocs := [
    { offset := 0x18, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
      addend := 0 }
  ] }

def wsMdpWin_33bc : CodeAtom :=
  { id := { unit := "__ws_mdp", idx := 0x33bc }, align := 4,
    bytes := [
    0xad4b0760#32, 0x52800028#32, 0xf9406bea#32, 0xb94393e9#32,
    0xf9000157#32, 0xb9000956#32, 0x3c80c140#32, 0x3c81c141#32,
    0xb9002d49#32, 0x390b0268#32, 0x9131c3ff#32, 0xa9464ff4#32,
    0xa94557f6#32, 0xa9445ff8#32, 0xa94367fa#32, 0xa9426ffc#32,
    0xa9417bfd#32, 0x6cc723e9#32, 0xd65f03c0#32
    ].flatMap leBytes32,
    relocs := [] }

def wsMdpWin_3474 : CodeAtom :=
  { id := { unit := "__ws_mdp", idx := 0x3474 }, align := 4,
    bytes := [
    0xf100051f#32, 0x540002c9#32
    ].flatMap leBytes32,
    relocs := [] }

def wsMdpWin_34d0 : CodeAtom :=
  { id := { unit := "__ws_mdp", idx := 0x34d0 }, align := 4,
    bytes := [
    0xf94057f5#32, 0x3912c27f#32, 0xf9421268#32, 0xf9420e60#32,
    0xf9400d08#32, 0xd63f0100#32, 0xf9027e60#32, 0xf9028261#32,
    0x17fff49b#32
    ].flatMap leBytes32,
    relocs := [] }

def wsMdpWins : List (Nat × CodeAtom) := [
  (0x0, wsMdpWin_0000),
  (0x60, wsMdpWin_0060),
  (0x90, wsMdpWin_0090),
  (0xec, wsMdpWin_00ec),
  (0x168, wsMdpWin_0168),
  (0x1ec, wsMdpWin_01ec),
  (0x2b4, wsMdpWin_02b4),
  (0x354, wsMdpWin_0354),
  (0x3c4, wsMdpWin_03c4),
  (0x4bc, wsMdpWin_04bc),
  (0x500, wsMdpWin_0500),
  (0x588, wsMdpWin_0588),
  (0x638, wsMdpWin_0638),
  (0x75c, wsMdpWin_075c),
  (0x818, wsMdpWin_0818),
  (0x8c4, wsMdpWin_08c4),
  (0x938, wsMdpWin_0938),
  (0x994, wsMdpWin_0994),
  (0x9b8, wsMdpWin_09b8),
  (0xa28, wsMdpWin_0a28),
  (0xac0, wsMdpWin_0ac0),
  (0xbb4, wsMdpWin_0bb4),
  (0xea8, wsMdpWin_0ea8),
  (0x1064, wsMdpWin_1064),
  (0x1304, wsMdpWin_1304),
  (0x15a8, wsMdpWin_15a8),
  (0x1858, wsMdpWin_1858),
  (0x19d4, wsMdpWin_19d4),
  (0x1b10, wsMdpWin_1b10),
  (0x1db0, wsMdpWin_1db0),
  (0x1e6c, wsMdpWin_1e6c),
  (0x1f20, wsMdpWin_1f20),
  (0x209c, wsMdpWin_209c),
  (0x2408, wsMdpWin_2408),
  (0x2540, wsMdpWin_2540),
  (0x25ac, wsMdpWin_25ac),
  (0x2c90, wsMdpWin_2c90),
  (0x2cd4, wsMdpWin_2cd4),
  (0x2d50, wsMdpWin_2d50),
  (0x2e60, wsMdpWin_2e60),
  (0x325c, wsMdpWin_325c),
  (0x32d0, wsMdpWin_32d0),
  (0x33bc, wsMdpWin_33bc),
  (0x3474, wsMdpWin_3474),
  (0x34d0, wsMdpWin_34d0)
]

/-! ## 2. Narrow Persistent Loaded Context (`WeakStateDecryptPrekeyCtx`) -/

/-- Polymorphic 8-byte `.rodata.cst8+0x18` slice (line-shifted in `WeakState`;
only loaded into `d8` before the `prev` decode loop and never dereferenced on
the happy fallback path). -/
def WeakStateCst8Off18Ctx (pl : LinkPlacement) : SepProp :=
  ∃ₛ bs8 : List (BitVec 8),
    ⌜bs8.length = 8⌝ ∗ ptsTo (pl.atomAddr cst8_off18Atom.id) .discarded bs8

instance instSepPersistentWeakStateCst8Off18Ctx (pl : LinkPlacement) :
    AtomSep.SepPersistent (WeakStateCst8Off18Ctx pl) := by
  unfold WeakStateCst8Off18Ctx; infer_instance

/-- Minimal persistent loaded context for `WeakState`'s `decrypt_prekey`
fallback path (ZERO `CliHrmLoadedCtx` / `libsignal_cli_ratchet` required). -/
def WeakStateDecryptPrekeyCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded handshakeDecryptPrekeyAtom pl ∗
  subAtomsLoaded pl messageDecryptPrekeyClosureAtom.id wsMdpWins ∗
  CodeAtomLoaded dropGlueProcessPrekeyImplAtom pl ∗
  CodeAtomLoaded handshakeDropGlueSessionStructureAtom pl ∗
  CodeAtomLoaded handshakeDropGlueChainAtom pl ∗
  CodeAtomLoaded handshakeDropGlueSpeAtom pl ∗
  RODataAtomLoaded handshakeDropGlueSpeJtAtom pl ∗
  CodeAtomLoaded handshakeChainCloneAtom pl ∗
  CodeAtomLoaded tryDecryptWithStateAtom pl ∗
  CodeAtomLoaded tryDecryptFromRecordClosureAtom pl ∗
  CodeAtomLoaded handshakeDecodeVarintAtom pl ∗
  CodeAtomLoaded handshakeBytesMergeAtom pl ∗
  CodeAtomLoaded handshakeDoReserveAtom pl ∗
  CodeAtomLoaded handshakeFinishGrowAtom pl ∗
  CodeAtomLoaded handshakeMessageMergeChainAtom pl ∗
  RODataAtomLoaded messageDecryptPrekeyJtAtom pl ∗
  RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_1Atom pl ∗
  RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_5Atom pl ∗
  RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_17Atom pl ∗
  RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_89Atom pl ∗
  RODataAtomLoaded libsignal_cli_handshake_cst16_off0Atom pl ∗
  RODataAtomLoaded libsignal_cli_handshake_cst16_off10Atom pl ∗
  RODataAtomLoaded libsignal_cli_handshake_cst16_off20Atom pl ∗
  RODataAtomLoaded libsignal_cli_handshake_cst16_off30Atom pl ∗
  RODataAtomLoaded cst8_off10Atom pl ∗
  WeakStateCst8Off18Ctx pl

instance instSepPersistentWeakStateDecryptPrekeyCtx (pl : LinkPlacement) :
    AtomSep.SepPersistent (WeakStateDecryptPrekeyCtx pl) := by
  unfold WeakStateDecryptPrekeyCtx; infer_instance

end BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyAtoms
