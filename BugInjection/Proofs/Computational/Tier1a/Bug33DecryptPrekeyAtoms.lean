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
# `Natural/Bug33` Executed Sub-Atom Windows (`Bug33DecryptPrekeyAtoms`)

Contiguous executed sub-atom windows for `Bug33`'s mutated
`libsignal_cli_handshake::decrypt_prekey` (`2` windows) and
`message_decrypt_prekey<Coins>` (`33` windows) along the concrete
`bobSt0Opk + cleanMsgOpk0` path, anchored to canonical clean `Cli` atom IDs.
-/

@[expose] public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekeyAtoms

open Arm64 (leBytes32)
open AtomSep (SepProp)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement RODataAtomLoaded)
open LibsignalBinary.Generated.Cli (
  lanon_f338034f43cf1bed19add95adef97012_1Atom
  lanon_f338034f43cf1bed19add95adef97012_89Atom
  libsignal_cli_handshake_cst16_off20Atom
  libsignal_cli_handshake_cst16_off30Atom
)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  dropGlueProcessPrekeyImplAtom
  handshakeChainCloneAtom
  handshakeDecryptPrekeyAtom
  handshakeDropGlueChainAtom
  handshakeDropGlueSessionStructureAtom
  handshakeDropGlueSpeAtom
  handshakeDropGlueSpeJtAtom
  messageDecryptPrekeyClosureAtom
  tryDecryptWithStateAtom
)
open BugInjection.Proofs.Computational.Tier1a.SubAtomTransfer (subAtomsLoaded)

/-! ## 1. Outer `decrypt_prekey` Executed Windows -/

def bug33OuterWin_000 : CodeAtom :=
  { id := { unit := "__bug33_outer", idx := 0x0 }, align := 4,
    bytes := [
    0xa9bd7bfd#32, 0xa90157fc#32, 0xa9024ff4#32, 0x910003fd#32,
    0xd12043ff#32, 0xaa0803f3#32, 0xad4187a0#32, 0xf9402ba8#32,
    0xd10007a9#32, 0xf90003ff#32, 0xa90007e0#32, 0xd100e3a0#32,
    0x910003e1#32, 0xa9010fe2#32, 0xd10163a2#32, 0xa90627e8#32,
    0x90000008#32, 0x91000108#32, 0xa90217e4#32, 0xa9031fe6#32,
    0xad0207e0#32, 0x390a93ff#32, 0xa93aa3a8#32, 0xf81b83bf#32,
    0x94000000#32, 0xf85c83a8#32, 0xb1000d1f#32, 0x54000741#32
    ].flatMap leBytes32,
    relocs := [
    { offset := 0x40, kind := .adrpHi21,
      target := .atom lanon_f338034f43cf1bed19add95adef97012_1Atom.id 0,
      addend := 0 },
    { offset := 0x44, kind := .addLo12,
      target := .atom lanon_f338034f43cf1bed19add95adef97012_1Atom.id 0,
      addend := 0 },
    { offset := 0x60, kind := .call26,
      target := .atom messageDecryptPrekeyClosureAtom.id 0,
      addend := 0 }
  ] }

def bug33OuterWin_140 : CodeAtom :=
  { id := { unit := "__bug33_outer", idx := 0x140 }, align := 4,
    bytes := [
    0x912043ff#32, 0xa9424ff4#32, 0xa94157fc#32, 0xa8c37bfd#32,
    0xd65f03c0#32, 0xd100e3a8#32, 0xad400500#32, 0x3dc00902#32,
    0x3d800a62#32, 0xad000660#32, 0x394a93e8#32, 0x7100111f#32,
    0x54fff88c#32, 0x71000d1f#32, 0x54000260#32, 0x7100111f#32,
    0x54fffe01#32
    ].flatMap leBytes32,
    relocs := [] }

def bug33OuterWins : List (Nat × CodeAtom) := [
  (0x0, bug33OuterWin_000),
  (0x140, bug33OuterWin_140)
]

/-! ## 2. `message_decrypt_prekey<Coins>` Executed Windows -/

def bug33MdpWin_0000 : CodeAtom :=
  { id := { unit := "__bug33_mdp", idx := 0x0 }, align := 4,
    bytes := [
    0x6db923e9#32, 0xa9017bfd#32, 0xa9026ffc#32, 0xa90367fa#32,
    0xa9045ff8#32, 0xa90557f6#32, 0xa9064ff4#32, 0x910043fd#32,
    0xd13183ff#32, 0xf90003ff#32, 0xaa0203f8#32, 0xaa0103f3#32,
    0x394a9028#32, 0xaa0003fb#32, 0x910d83fc#32, 0x9108c3fa#32,
    0x7100111f#32, 0x5400010c#32, 0x7100091f#32, 0x540002ed#32
    ].flatMap leBytes32,
    relocs := [] }

def bug33MdpWin_007c : CodeAtom :=
  { id := { unit := "__bug33_mdp", idx := 0x7c }, align := 4,
    bytes := [
    0xf9400c29#32, 0x910f43e8#32, 0xaa1803e1#32, 0xd63f0120#32,
    0xf941ebf7#32, 0xb1000eff#32, 0x54001001#32, 0x92800048#32,
    0xf9000368#32, 0x528000c8#32, 0x14000d28#32, 0x3501aee8#32,
    0xad400660#32, 0x3dc01a63#32, 0xf9400661#32, 0xf9400e60#32,
    0x3d803663#32, 0xad038660#32, 0xad410a60#32, 0xad048a60#32,
    0xad420a61#32, 0x9e660008#32, 0xad058a61#32, 0xf9400d08#32,
    0xd63f0100#32, 0xf9015660#32, 0xf9015a61#32, 0xf9400c29#32,
    0x910f43e8#32, 0xaa1803e1#32, 0x910f43f5#32, 0xd63f0120#32,
    0xf941ebf4#32, 0xb1000e9f#32, 0x54000301#32
    ].flatMap leBytes32,
    relocs := [] }

def bug33MdpWin_0164 : CodeAtom :=
  { id := { unit := "__bug33_mdp", idx := 0x164 }, align := 4,
    bytes := [
    0x3cc84380#32, 0x3cc94381#32, 0x9103e3e0#32, 0xb94407e8#32,
    0xb943e3f6#32, 0x9100e2a1#32, 0xf941eff7#32, 0x52802702#32,
    0xad000740#32, 0xb90253e8#32, 0x94000000#32, 0xf9415a79#32,
    0xf9415675#32, 0xf9400328#32, 0xb4000068#32, 0xaa1503e0#32,
    0xd63f0100#32, 0xf9400721#32, 0xb4000081#32, 0xf9400b22#32,
    0xaa1503e0#32, 0x94000000#32, 0xb1000a9f#32, 0x540010a1#32
    ].flatMap leBytes32,
    relocs := [
    { offset := 0x28, kind := .call26,
      target := .sym "memcpy" false,
      addend := 0 },
    { offset := 0x54, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
      addend := 0 }
  ] }

def bug33MdpWin_01e0 : CodeAtom :=
  { id := { unit := "__bug33_mdp", idx := 0x1e0 }, align := 4,
    bytes := [
    0xf9400c29#32, 0x910f43e8#32, 0xaa1803e1#32, 0xd63f0120#32,
    0xf941ebf7#32, 0xb1000eff#32, 0x54000101#32
    ].flatMap leBytes32,
    relocs := [] }

def bug33MdpWin_0218 : CodeAtom :=
  { id := { unit := "__bug33_mdp", idx := 0x218 }, align := 4,
    bytes := [
    0xf9415a74#32, 0x3cc7c380#32, 0x3cc8c381#32, 0xb943ffe9#32,
    0xb943dbf6#32, 0xf9415675#32, 0xf9400288#32, 0xad050740#32,
    0xb902f3e9#32, 0xb4000068#32, 0xaa1503e0#32, 0xd63f0100#32,
    0xf9400681#32, 0xb4000081#32, 0xf9400a82#32, 0xaa1503e0#32,
    0x94000000#32, 0xb1000aff#32, 0x54000fc1#32, 0xb9429a68#32,
    0x360003c8#32, 0xa94ca260#32, 0xf9403a69#32, 0xb942a262#32,
    0xb9429e61#32, 0x9102a123#32, 0xf9401508#32, 0xd63f0100#32,
    0xf9015660#32, 0xf9015a61#32, 0x17ffff7b#32, 0xf9415a74#32,
    0x3cc7c380#32, 0x3cc8c381#32, 0xb943ffe9#32, 0xb943dbf6#32,
    0xf9415675#32, 0xf9400288#32, 0xad068740#32, 0xb90323e9#32,
    0xb4000068#32, 0xaa1503e0#32, 0xd63f0100#32, 0xf9400681#32,
    0xb4000081#32, 0xf9400a82#32, 0xaa1503e0#32, 0x94000000#32,
    0xb1000aff#32, 0x54000c21#32, 0xa948a260#32, 0x91038262#32,
    0xf9403e61#32, 0xf9401108#32, 0xd63f0100#32, 0xf9015660#32,
    0xf9015a61#32, 0xf9400c29#32, 0x910f43e8#32, 0xaa1803e1#32,
    0xd63f0120#32, 0xf941ebf7#32, 0xb1000eff#32, 0x540000a1#32,
    0x92800048#32, 0xf9000368#32, 0x528000e8#32, 0x14000c88#32,
    0xf9415a74#32, 0x3cc7c380#32, 0x3cc8c381#32, 0xb943ffe9#32,
    0xb943dbf6#32, 0xf9415675#32, 0xf9400288#32, 0xad080740#32,
    0xb90353e9#32, 0xb4000068#32, 0xaa1503e0#32, 0xd63f0100#32,
    0xf9400681#32, 0xb4000081#32, 0xf9400a82#32, 0xaa1503e0#32,
    0x94000000#32, 0xb1000aff#32, 0x54000501#32, 0xaa1303e0#32,
    0xf84f8c08#32, 0x91063009#32, 0xb9419c0a#32, 0x3dc00120#32,
    0xb9418816#32, 0xb100051f#32, 0xb90373ea#32, 0x3d800380#32,
    0x54000040#32, 0x94000000#32, 0xa94ed275#32, 0xb40003b4#32
    ].flatMap leBytes32,
    relocs := [
    { offset := 0x40, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
      addend := 0 },
    { offset := 0xbc, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
      addend := 0 },
    { offset := 0x150, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
      addend := 0 },
    { offset := 0x184, kind := .call26,
      target := .atom handshakeDropGlueSessionStructureAtom.id 0,
      addend := 0 }
  ] }

def bug33MdpWin_03d4 : CodeAtom :=
  { id := { unit := "__bug33_mdp", idx := 0x3d4 }, align := 4,
    bytes := [
    0xb100069f#32, 0x91038275#32, 0x54000580#32
    ].flatMap leBytes32,
    relocs := [] }

def bug33MdpWin_0418 : CodeAtom :=
  { id := { unit := "__bug33_mdp", idx := 0x418 }, align := 4,
    bytes := [
    0xf9407268#32, 0xb40015c8#32
    ].flatMap leBytes32,
    relocs := [] }

def bug33MdpWin_048c : CodeAtom :=
  { id := { unit := "__bug33_mdp", idx := 0x48c }, align := 4,
    bytes := [
    0x90000008#32, 0xaa1f03f4#32, 0x52800117#32, 0x3dc00100#32,
    0x3d803e60#32, 0x3dc01e60#32, 0x910aa269#32, 0x3cca8261#32,
    0xf9404268#32, 0x3ccb8262#32, 0xa90e5e74#32, 0x3d800120#32,
    0x3cc98260#32, 0xf9015e68#32, 0xad010520#32, 0x3ccc8260#32,
    0xf9016275#32, 0x910dc275#32, 0xad020122#32, 0x390dc27f#32,
    0xad558660#32, 0x52800023#32, 0xf9415668#32, 0xf9418269#32,
    0xf9416660#32, 0xad188660#32, 0xad568662#32, 0xf9018668#32,
    0x91032102#32, 0x9e660001#32, 0xf901b269#32, 0xad198662#32,
    0x3dc0be61#32, 0x9e660048#32, 0xf901b662#32, 0x3d80d661#32,
    0xf9401908#32, 0xd63f0100#32, 0xf901be60#32, 0xf901c261#32,
    0xf9400c29#32, 0x910f43e8#32, 0xaa1803e1#32, 0xd63f0120#32,
    0xf941ebfc#32, 0xb1000f9f#32, 0x54000061#32, 0x52800068#32,
    0x140003f6#32, 0x910d83e8#32, 0xf90067fb#32, 0xf941c279#32,
    0x7847d11b#32, 0xb8479116#32, 0xb943e3e8#32, 0x394f63f7#32,
    0x394f7ff4#32, 0xf941f7e9#32, 0xa90da3f5#32, 0xb943e7e8#32,
    0xf941fbfa#32, 0xf941be75#32, 0xf9006be9#32, 0xa90ba3f8#32,
    0xf9400328#32, 0xf941fff8#32, 0xb4000068#32, 0xaa1503e0#32,
    0xd63f0100#32, 0xf9400721#32, 0xb4000081#32, 0xf9400b22#32,
    0xaa1503e0#32, 0x94000000#32, 0xb1000b9f#32, 0x540003c1#32,
    0x360006b7#32, 0xf941a676#32, 0xf941aa74#32, 0x910de27a#32,
    0xf941ae68#32, 0xf941b26a#32, 0x91134a78#32, 0xf9419e6b#32,
    0xf941a26d#32, 0xf941966f#32, 0xf9419a70#32, 0xf9418669#32,
    0xf9418a6c#32, 0xf9418e6e#32, 0xf9419277#32, 0xf9020676#32,
    0xf9020a74#32, 0xf9020e68#32, 0xf902126a#32, 0xf902166b#32,
    0xf9021a6d#32, 0xf9021e6f#32, 0xf9022270#32, 0xf9023a69#32,
    0xf9023e6c#32, 0xf902426e#32, 0xf9024677#32, 0x39134a7f#32,
    0x1400003e#32
    ].flatMap leBytes32,
    relocs := [
    { offset := 0x0, kind := .adrpHi21,
      target := .atom libsignal_cli_handshake_cst16_off20Atom.id 0,
      addend := 0 },
    { offset := 0xc, kind := .ldst128Lo12,
      target := .atom libsignal_cli_handshake_cst16_off20Atom.id 0,
      addend := 0 },
    { offset := 0x124, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
      addend := 0 }
  ] }

def bug33MdpWin_0668 : CodeAtom :=
  { id := { unit := "__bug33_mdp", idx := 0x668 }, align := 4,
    bytes := [
    0xf9400c29#32, 0x910f43e8#32, 0xaa1803e1#32, 0xd63f0120#32,
    0x394f43f4#32, 0x71000a9f#32, 0x540016e1#32
    ].flatMap leBytes32,
    relocs := [] }

def bug33MdpWin_06d4 : CodeAtom :=
  { id := { unit := "__bug33_mdp", idx := 0x6d4 }, align := 4,
    bytes := [
    0x92800037#32, 0x14000b93#32
    ].flatMap leBytes32,
    relocs := [] }

def bug33MdpWin_0724 : CodeAtom :=
  { id := { unit := "__bug33_mdp", idx := 0x724 }, align := 4,
    bytes := [
    0x3913467f#32, 0x9102a120#32, 0xf9022669#32, 0xf9022a6c#32,
    0xf9022e6e#32, 0xf9023277#32, 0xf901ee68#32, 0xf901f26a#32,
    0xf901f66b#32, 0xf901fa6d#32, 0xf901fe6f#32, 0xf9020270#32,
    0x3943c139#32, 0x94000000#32, 0xaa0003fb#32, 0xaa0103f5#32,
    0x910f43e8#32, 0xaa1703e0#32, 0x2a1903e1#32, 0xaa1b03e2#32,
    0xaa1503e3#32, 0x94000000#32, 0xf941ebf7#32, 0xf9005bfa#32,
    0xb40002b7#32
    ].flatMap leBytes32,
    relocs := [
    { offset := 0x34, kind := .call26,
      target := .sym "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serialize" false,
      addend := 0 },
    { offset := 0x54, kind := .call26,
      target := .sym "_RNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord24promote_matching_session" false,
      addend := 0 }
  ] }

def bug33MdpWin_07d8 : CodeAtom :=
  { id := { unit := "__bug33_mdp", idx := 0x7d8 }, align := 4,
    bytes := [
    0x394f63e8#32, 0x36000888#32
    ].flatMap leBytes32,
    relocs := [] }

def bug33MdpWin_0850 : CodeAtom :=
  { id := { unit := "__bug33_mdp", idx := 0x850 }, align := 4,
    bytes := [
    0xf9400c29#32, 0x910f43e8#32, 0xaa1803e1#32, 0xd63f0120#32,
    0xf941ebfc#32, 0xb1000b9f#32, 0x54001401#32, 0xf94063fa#32,
    0x52800088#32, 0x1400016d#32, 0xf9426e60#32, 0xf9427261#32,
    0xf9400c29#32, 0x912a03e8#32, 0xaa1803e1#32, 0xd63f0120#32,
    0xf94543f6#32, 0xb1000adf#32, 0x54002261#32
    ].flatMap leBytes32,
    relocs := [] }

def bug33MdpWin_08bc : CodeAtom :=
  { id := { unit := "__bug33_mdp", idx := 0x8bc }, align := 4,
    bytes := [
    0xf9400c29#32, 0x910f43e8#32, 0xaa1803e1#32, 0xd63f0120#32,
    0xf941ebe8#32, 0xb1000d1f#32, 0x54000901#32
    ].flatMap leBytes32,
    relocs := [] }

def bug33MdpWin_08ec : CodeAtom :=
  { id := { unit := "__bug33_mdp", idx := 0x8ec }, align := 4,
    bytes := [
    0xb40000b5#32, 0xaa1b03e0#32, 0xaa1503e1#32, 0x52800022#32,
    0x94000000#32, 0xf9422668#32, 0x3943c109#32, 0x71000d3f#32,
    0x54002681#32
    ].flatMap leBytes32,
    relocs := [
    { offset := 0x10, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
      addend := 0 }
  ] }

def bug33MdpWin_095c : CodeAtom :=
  { id := { unit := "__bug33_mdp", idx := 0x95c }, align := 4,
    bytes := [
    0xb8471388#32, 0xb943d7e9#32, 0xf94207ea#32, 0xf9427276#32,
    0xa90b63fa#32, 0xf941effa#32, 0xb903bbe8#32, 0x395043e8#32,
    0xf941f3f7#32, 0xb805b389#32, 0xf941fff9#32, 0xf94203e9#32,
    0x381783a8#32, 0xf941f7e8#32, 0xf81703aa#32, 0xa90da3f5#32,
    0xf941fbe8#32, 0xf9426e75#32, 0xf90053e9#32, 0xf9006be8#32,
    0xf94002c8#32, 0xb4000068#32, 0xaa1503e0#32, 0xd63f0100#32,
    0xf94006c1#32, 0xb4000081#32, 0xf9400ac2#32, 0xaa1503e0#32,
    0x94000000#32, 0x36002f94#32
    ].flatMap leBytes32,
    relocs := [
    { offset := 0x70, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
      addend := 0 }
  ] }

def bug33MdpWin_09f4 : CodeAtom :=
  { id := { unit := "__bug33_mdp", idx := 0x9f4 }, align := 4,
    bytes := [
    0xf9004fe8#32, 0xf941f3e8#32, 0xf943ba74#32, 0xb943dbf7#32,
    0xb943dff6#32, 0xf941fbf9#32, 0xa90da3f5#32, 0xf941f7e8#32,
    0xf941ffe9#32, 0xf943b675#32, 0xf9005ff8#32, 0xf9006be8#32,
    0xf9400288#32, 0xf90053e9#32, 0xb4000068#32, 0xaa1503e0#32,
    0xd63f0100#32, 0xf9400681#32, 0xb4000081#32, 0xf9400a82#32,
    0xaa1503e0#32, 0x94000000#32, 0xf9404fe8#32, 0xaa1a03f8#32,
    0xb100091f#32, 0x54003c21#32, 0xf9431a68#32, 0x910f43e0#32,
    0x91136261#32, 0x52802b02#32, 0xb9015517#32, 0xf9422668#32,
    0xf9423275#32, 0xb940e908#32, 0xb9062a68#32, 0x94000000#32,
    0x910f43e1#32, 0xaa1503e0#32, 0x94000000#32, 0xf9422668#32,
    0xf9438261#32, 0xf9404909#32, 0xb940ed14#32, 0xb940a116#32,
    0xf100013f#32, 0x1a9f07f7#32, 0xb4000081#32, 0xf9437e60#32,
    0x52800022#32, 0x94000000#32, 0xf9438a61#32, 0xb4000081#32,
    0xf9438660#32, 0x52800022#32, 0x94000000#32, 0xaa1f03f9#32,
    0xaa1f03f5#32, 0xaa1f03fc#32, 0x3913467f#32, 0x92800029#32,
    0x1400028a#32, 0xf941f7e8#32, 0xf9427274#32, 0xa90b63fa#32,
    0xa90da3f5#32, 0xf941eff5#32, 0xf941f3f6#32, 0xf941fbe8#32,
    0xf941fff9#32, 0xf94203e9#32, 0xf94207f7#32, 0xf9426e7a#32,
    0xf9006be8#32, 0xf9400288#32, 0xf90053e9#32, 0xb4000068#32,
    0xaa1a03e0#32, 0xd63f0100#32, 0xf9400681#32, 0xb4000081#32,
    0xf9400a82#32, 0xaa1a03e0#32, 0x94000000#32, 0xb100079f#32,
    0x54003860#32, 0xf9406bf8#32, 0x912a03e8#32, 0xaa1503e0#32,
    0xaa1603e1#32, 0xaa1903e3#32, 0xf9004ff7#32, 0xaa1803e2#32,
    0x94000000#32, 0xf94543fa#32, 0xf94547f6#32, 0xf9454bf4#32,
    0xf9454ff7#32, 0xf94553e9#32, 0xb1000b5f#32, 0x54003f41#32,
    0xf9405ff8#32, 0x52800028#32, 0xf901de76#32, 0x39134668#32,
    0xf901e274#32, 0xf901e677#32, 0xf901ea69#32, 0xb40000bc#32,
    0xaa1503e0#32, 0xaa1c03e1#32, 0x52800022#32, 0x94000000#32,
    0xf9405bfa#32, 0xf94073e1#32, 0xf94053f4#32, 0xb4000081#32,
    0xf9406be0#32, 0x52800022#32, 0x94000000#32, 0x910d83fc#32,
    0xb40000b4#32, 0xf9404fe0#32, 0xaa1403e1#32, 0x52800022#32,
    0x94000000#32, 0xf9422674#32, 0xf8490e95#32, 0x94000000#32,
    0x528002a0#32, 0x52800021#32, 0x94000000#32, 0xb4015780#32,
    0x90000008#32, 0x91000108#32, 0x52800069#32, 0x3dc00100#32,
    0xf840d108#32, 0x390fc3e9#32, 0x90000009#32, 0xf901f3e0#32,
    0x3d800000#32, 0x3dc00120#32, 0xf800d008#32, 0x528002a8#32,
    0xf901f7e8#32, 0x3d801f80#32, 0xb4013bb5#32, 0x910f43e0#32,
    0x94000000#32, 0xf9422668#32, 0xf9023674#32, 0x9000000a#32,
    0x294f5509#32, 0xf9400148#32, 0x7100053f#32, 0x54014861#32,
    0xf100091f#32, 0x540002c9#32
    ].flatMap leBytes32,
    relocs := [
    { offset := 0x54, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
      addend := 0 },
    { offset := 0x8c, kind := .call26,
      target := .sym "memcpy" false,
      addend := 0 },
    { offset := 0x98, kind := .call26,
      target := .sym "_RNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord13promote_state" false,
      addend := 0 },
    { offset := 0xc4, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
      addend := 0 },
    { offset := 0xd8, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
      addend := 0 },
    { offset := 0x148, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
      addend := 0 },
    { offset := 0x170, kind := .call26,
      target := .sym "_RNvXs6_NtNtCsaH01afIOROt_18libsignal_protocol5state13signed_prekeyNtNtB9_3kem7KeyPairNtB5_12KeyPairSerde23from_public_and_private" false,
      addend := 0 },
    { offset := 0x1bc, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
      addend := 0 },
    { offset := 0x1d8, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
      addend := 0 },
    { offset := 0x1f0, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
      addend := 0 },
    { offset := 0x1fc, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
      addend := 0 },
    { offset := 0x208, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false,
      addend := 0 },
    { offset := 0x210, kind := .adrpHi21,
      target := .atom lanon_f338034f43cf1bed19add95adef97012_89Atom.id 0,
      addend := 0 },
    { offset := 0x214, kind := .addLo12,
      target := .atom lanon_f338034f43cf1bed19add95adef97012_89Atom.id 0,
      addend := 0 },
    { offset := 0x228, kind := .adrpHi21,
      target := .atom libsignal_cli_handshake_cst16_off30Atom.id 0,
      addend := 0 },
    { offset := 0x234, kind := .ldst128Lo12,
      target := .atom libsignal_cli_handshake_cst16_off30Atom.id 0,
      addend := 0 },
    { offset := 0x250, kind := .call26,
      target := .atom handshakeDropGlueSpeAtom.id 0,
      addend := 0 },
    { offset := 0x25c, kind := .adrpHi21,
      target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false,
      addend := 0 },
    { offset := 0x264, kind := .ldst64Lo12,
      target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false,
      addend := 0 }
  ] }

def bug33MdpWin_0cc0 : CodeAtom :=
  { id := { unit := "__bug33_mdp", idx := 0xcc0 }, align := 4,
    bytes := [
    0xf941fa68#32, 0xf941f660#32, 0x2a1503e1#32, 0xf9400d08#32,
    0xd63f0100#32, 0xf9406ff5#32, 0xf9026e60#32, 0xf9027261#32,
    0x17fffee8#32, 0xf9454fe8#32, 0xf9427274#32, 0xa90b63fa#32,
    0xf94547fa#32, 0xf9454bf7#32, 0xf94557f9#32, 0xa90da3f5#32,
    0xf94553e8#32, 0xf9455be9#32, 0xf9426e75#32, 0xf9006be8#32,
    0xf9400288#32, 0xf90053e9#32, 0xb4000068#32, 0xaa1503e0#32,
    0xd63f0100#32, 0xf9400681#32, 0xb4000081#32, 0xf9400a82#32,
    0xaa1503e0#32, 0x94000000#32, 0xb10006df#32, 0x54003020#32,
    0xf94053e8#32, 0xf94073f4#32, 0x912483e0#32, 0xf9406bf5#32,
    0xf90493f6#32, 0xf904abe8#32, 0x910f43e8#32, 0xf90497fa#32,
    0xf9049bf7#32, 0xf9049ff4#32, 0xf904a3f5#32, 0xf904a7f9#32,
    0x94000000#32, 0x394f43e8#32, 0x7100051f#32, 0x54003301#32
    ].flatMap leBytes32,
    relocs := [
    { offset := 0x74, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
      addend := 0 },
    { offset := 0xb0, kind := .call26,
      target := .sym "_RNvMs_NtNtCsaH01afIOROt_18libsignal_protocol5state6prekeyNtB4_12PreKeyRecord8key_pair" false,
      addend := 0 }
  ] }

def bug33MdpWin_0ddc : CodeAtom :=
  { id := { unit := "__bug33_mdp", idx := 0xddc }, align := 4,
    bytes := [
    0xb940ed01#32, 0xf9400e88#32, 0xaa1603e0#32, 0xf90063f8#32,
    0xd63f0100#32, 0xf94067fb#32, 0xf9405ff8#32, 0xf9406ff5#32,
    0xf9026e60#32, 0xf9027261#32, 0xf9400c29#32, 0x910f43e8#32,
    0xaa1803e1#32, 0xd63f0120#32, 0xf941ebfc#32, 0xb1000b9f#32,
    0x540000a1#32, 0xf94063fa#32, 0x52800068#32, 0x39000348#32,
    0x140001bd#32, 0xf941f7e8#32, 0xf9427274#32, 0xf9005ff8#32,
    0xf941eff6#32, 0xf941f3f7#32, 0xf941fff9#32, 0xa90da3f5#32,
    0xf941fbe8#32, 0xf94203e9#32, 0xf94207f8#32, 0xf9426e75#32,
    0xf9006be8#32, 0xf9400288#32, 0xf90053e9#32, 0xb4000068#32,
    0xaa1503e0#32, 0xd63f0100#32, 0xf9400681#32, 0xb4000081#32,
    0xf9400a82#32, 0xaa1503e0#32, 0x94000000#32, 0xb100079f#32,
    0x54001d20#32, 0xf9406be2#32, 0x912a03e8#32, 0xaa1603e0#32,
    0xaa1703e1#32, 0xaa1903e3#32, 0xf9004ff8#32, 0x94000000#32,
    0x396a03e8#32, 0x7100051f#32, 0x54001d61#32
    ].flatMap leBytes32,
    relocs := [
    { offset := 0xa8, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
      addend := 0 },
    { offset := 0xcc, kind := .call26,
      target := .sym "_RNvXs5_NtNtCsaH01afIOROt_18libsignal_protocol5state13signed_prekeyNtNtCsam87zzszM7h_14libsignal_core5curve7KeyPairNtB5_12KeyPairSerde23from_public_and_private" false,
      addend := 0 }
  ] }

def bug33MdpWin_0fc0 : CodeAtom :=
  { id := { unit := "__bug33_mdp", idx := 0xfc0 }, align := 4,
    bytes := [
    0xb943bbe8#32, 0x910aa26b#32, 0xf94073ec#32, 0x91135d69#32,
    0x911de26a#32, 0x912483f6#32, 0xb9077a68#32, 0x91137d68#32,
    0x912a03f5#32, 0xf900013a#32, 0xb845b389#32, 0xf9422e61#32,
    0xf9000117#32, 0x91139d68#32, 0xf9405bf7#32, 0xf900010c#32,
    0xf9406bec#32, 0x9113dd68#32, 0xb8003149#32, 0x9113bd69#32,
    0xf9422a63#32, 0xf900012c#32, 0xf94053ec#32, 0x9113fd69#32,
    0x385783ab#32, 0xf9000119#32, 0xf85703a8#32, 0xad400540#32,
    0xf900012c#32, 0x911ebe69#32, 0x391ede6b#32, 0xf9423674#32,
    0xf9000128#32, 0x39534268#32, 0x911de260#32, 0xad0006c0#32,
    0xad410940#32, 0xf9422669#32, 0xad010ac0#32, 0x91032122#32,
    0xad4102e1#32, 0xad400ee2#32, 0x391043e8#32, 0x910ee268#32,
    0x3913467f#32, 0xad0102a1#32, 0x3dc12a60#32, 0x3dc12e61#32,
    0xad000ea2#32, 0x3dc12662#32, 0xad040780#32, 0x3dc13260#32,
    0x3d801f82#32, 0x3ccc8122#32, 0x3d802b80#32, 0xad400500#32,
    0xad0f8780#32, 0x3ccd8120#32, 0x3cca8121#32, 0xad198382#32,
    0x3ccb8122#32, 0x3d811f81#32, 0x3d812382#32, 0x94000000#32,
    0xad4006c0#32, 0x9118e268#32, 0x9119e269#32, 0x3dc02b83#32,
    0x391d8660#32, 0x9118e260#32, 0xaa1703e1#32, 0xf9038e74#32,
    0xad000500#32, 0xad410ac0#32, 0x3d81d663#32, 0xad010900#32,
    0xad4006a0#32, 0x395043e8#32, 0xad000520#32, 0xad4102a2#32,
    0x391d8268#32, 0x911be268#32, 0x910f43f5#32, 0xad010122#32,
    0xad440780#32, 0x3dc01f82#32, 0x3d81ce60#32, 0x3d81d261#32,
    0xad4f8780#32, 0x3d81ca62#32, 0xad000500#32, 0xad598780#32,
    0x911ae268#32, 0xad000500#32, 0x3dc12380#32, 0x3dc11f81#32,
    0x911b6268#32, 0xad000101#32, 0x910f43e8#32, 0x94000000#32,
    0xf941ebf4#32, 0xf941effc#32, 0xf941f3f7#32, 0xf941f7fa#32,
    0xf941fbf6#32, 0xf941fff9#32, 0xb100069f#32, 0xf94203f8#32,
    0x540018a0#32, 0x912a03e0#32, 0x9100e2a1#32, 0x52802402#32,
    0x94000000#32, 0x91144260#32, 0x912a03e1#32, 0x52802402#32,
    0xf9026e74#32, 0xf902727c#32, 0xf9027677#32, 0xf9027a7a#32,
    0xf9027e76#32, 0xf9028279#32, 0xf9028678#32, 0x94000000#32,
    0xf9420268#32, 0x91136269#32, 0xf941fe60#32, 0xf9031a69#32,
    0xf9401108#32, 0xd63f0100#32, 0xa94bebf8#32, 0xf9406ff5#32,
    0xf903b660#32, 0xf903ba61#32, 0x17fffdb9#32
    ].flatMap leBytes32,
    relocs := [
    { offset := 0xfc, kind := .call26,
      target := .sym "_RNvMNtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB2_11IdentityKey15is_same_account" false,
      addend := 0 },
    { offset := 0x18c, kind := .call26,
      target := .sym "_RNvNtCsaH01afIOROt_18libsignal_protocol7ratchet22initialize_bob_session" false,
      addend := 0 },
    { offset := 0x1c0, kind := .call26,
      target := .sym "memcpy" false,
      addend := 0 },
    { offset := 0x1ec, kind := .call26,
      target := .sym "memcpy" false,
      addend := 0 }
  ] }

def bug33MdpWin_1260 : CodeAtom :=
  { id := { unit := "__bug33_mdp", idx := 0x1260 }, align := 4,
    bytes := [
    0xb94a87e8#32, 0x912a03ec#32, 0x912483ed#32, 0xb8401189#32,
    0xf9455fea#32, 0xf94553eb#32, 0xb80031a8#32, 0x396b03e8#32,
    0x3cc08180#32, 0xb90923e9#32, 0x2a0903e9#32, 0x3cc28181#32,
    0x390f63e8#32, 0x910aa26c#32, 0xb84031a8#32, 0xf901ebea#32,
    0xf9454fea#32, 0xf9405ff8#32, 0xb9000349#32, 0x910ebe69#32,
    0xf9406ff5#32, 0xb8003348#32, 0xf80e718a#32, 0xf941ebe8#32,
    0x394f63ea#32, 0x3c8d7180#32, 0xf80ef18b#32, 0x3c8f7181#32,
    0xf9000128#32, 0x390ede6a#32, 0xb40000bc#32, 0xaa1603e0#32,
    0xaa1c03e1#32, 0x52800022#32, 0x94000000#32, 0xf94073e1#32,
    0xb4000081#32, 0xf9406be0#32, 0x52800022#32, 0x94000000#32,
    0xf94053e1#32, 0xb4000081#32, 0xf9404fe0#32, 0x52800022#32,
    0x94000000#32, 0xf9422668#32, 0xf9404909#32, 0xb4010269#32,
    0xf941f269#32, 0xb940a101#32, 0xf941ee60#32, 0xf9400d28#32,
    0xd63f0100#32, 0xf9026e60#32, 0xf9027261#32, 0x17fffd45#32
    ].flatMap leBytes32,
    relocs := [
    { offset := 0x88, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
      addend := 0 },
    { offset := 0x9c, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
      addend := 0 },
    { offset := 0xb0, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
      addend := 0 }
  ] }

def bug33MdpWin_13dc : CodeAtom :=
  { id := { unit := "__bug33_mdp", idx := 0x13dc }, align := 4,
    bytes := [
    0xb943d7e8#32, 0xb8471389#32, 0xf94207ea#32, 0x3cc78380#32,
    0xf9405ff8#32, 0xf9406ff5#32, 0xb8043388#32, 0x395043e8#32,
    0xb903a3e9#32, 0x2a0903e9#32, 0x390a63e8#32, 0xb8443388#32,
    0xf9014bea#32, 0x9112466a#32, 0xb9000149#32, 0xf941fbe9#32,
    0x910aa26a#32, 0xb9049668#32, 0xf941f7e8#32, 0x3d807d40#32,
    0x3cc98380#32, 0xf9025668#32, 0xf9414be8#32, 0xf9025a69#32,
    0x394a63e9#32, 0xf9026668#32, 0x52800028#32, 0x3d808540#32,
    0x39134269#32, 0x39124268#32, 0xb40000b6#32, 0xaa1a03e0#32,
    0xaa1603e1#32, 0x52800022#32, 0x94000000#32, 0xb40000b4#32,
    0xf9406be0#32, 0xaa1403e1#32, 0x52800022#32, 0x94000000#32,
    0xf9405bfa#32, 0x14000854#32
    ].flatMap leBytes32,
    relocs := [
    { offset := 0x88, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
      addend := 0 },
    { offset := 0x9c, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
      addend := 0 }
  ] }

def bug33MdpWin_150c : CodeAtom :=
  { id := { unit := "__bug33_mdp", idx := 0x150c }, align := 4,
    bytes := [
    0x52800028#32, 0xb1000d3f#32, 0x39000308#32, 0x54000101#32,
    0xf9406ff5#32, 0x52800088#32, 0x390002a8#32, 0x92800048#32,
    0xf9000368#32, 0x52800088#32, 0x14000804#32, 0xf9405be0#32,
    0x2a1703e8#32, 0xaa1403fa#32, 0xaa168114#32, 0xaa0903f6#32,
    0x94000000#32, 0xaa1603ea#32, 0xb1000adf#32, 0x540000a1#32,
    0xf9418a75#32, 0xf941b679#32, 0xd348fe88#32, 0x14000005#32,
    0xb378deb9#32, 0xf94053f8#32, 0xf9406bf5#32, 0xd348fe88#32,
    0x912a03e9#32, 0xb378dd17#32, 0x52800028#32, 0xb100095f#32,
    0xf9012a6a#32, 0x390dc268#32, 0xf9012e77#32, 0xb902627a#32,
    0xb902667c#32, 0xf9013675#32, 0xf9013a79#32, 0xf9013e78#32,
    0x54000601#32, 0x5280006a#32, 0x91096268#32, 0xf9405ff6#32,
    0x390e73ea#32, 0xa947266a#32, 0xf940010b#32, 0xb9400908#32,
    0x910d83fc#32, 0xf901dfff#32, 0xf901cbe9#32, 0x910e73e9#32,
    0xf9014e6b#32, 0xaa1303eb#32, 0xb902a268#32, 0x910e43e8#32,
    0xf901d3e9#32, 0xf9404269#32, 0xf901dbe8#32, 0xf84f8d68#32,
    0xf901d7ea#32, 0xa90b5bea#32, 0x3941c14a#32, 0xb100051f#32,
    0xf9004fe9#32, 0x52800109#32, 0xd1006168#32, 0xb900c3ea#32,
    0xf901e3e9#32, 0xa906a3eb#32, 0xf901e7ff#32, 0xf9003ff9#32,
    0xa90cd7fb#32, 0x54003860#32, 0xf9408679#32, 0xb9424278#32,
    0xb4000ab9#32, 0xf9408275#32, 0x94000000#32, 0xaa1903e0#32,
    0x52800021#32, 0x94000000#32, 0xb40102a0#32, 0xaa1503e1#32,
    0xaa1903e2#32, 0xf90053e0#32, 0x94000000#32, 0x1400004c#32
    ].flatMap leBytes32,
    relocs := [
    { offset := 0x40, kind := .call26,
      target := .atom dropGlueProcessPrekeyImplAtom.id 0,
      addend := 0 },
    { offset := 0x138, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
      addend := 0 },
    { offset := 0x144, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false,
      addend := 0 },
    { offset := 0x158, kind := .call26,
      target := .sym "memcpy" false,
      addend := 0 }
  ] }

def bug33MdpWin_1798 : CodeAtom :=
  { id := { unit := "__bug33_mdp", idx := 0x1798 }, align := 4,
    bytes := [
    0xf940927a#32, 0x912483f4#32, 0xf9006ffa#32, 0xb400019a#32,
    0xf9408e75#32, 0x94000000#32, 0xaa1a03e0#32, 0x52800021#32,
    0x94000000#32, 0xb400f6a0#32, 0xaa1503e1#32, 0xaa1a03e2#32,
    0xf90043e0#32, 0x94000000#32, 0x14000003#32, 0x52800028#32,
    0xf90043e8#32, 0xf9409e7a#32, 0xf90073fa#32, 0xb400019a#32,
    0xf9409a75#32, 0x94000000#32, 0xaa1a03e0#32, 0x52800021#32,
    0x94000000#32, 0xb400f4a0#32, 0xaa1503e1#32, 0xaa1a03e2#32,
    0xf90027e0#32, 0x94000000#32, 0x14000003#32, 0x52800028#32,
    0xf90027e8#32, 0xf940c668#32, 0xb9424669#32, 0xb100051f#32,
    0xb90057e9#32, 0x54000200#32
    ].flatMap leBytes32,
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
      addend := 0 }
  ] }

def bug33MdpWin_1830 : CodeAtom :=
  { id := { unit := "__bug33_mdp", idx := 0x1830 }, align := 4,
    bytes := [
    0x910f43e0#32, 0x91062261#32, 0x94000000#32, 0x3cc98380#32,
    0x3cca8381#32, 0x3ccb8382#32, 0xf941ebe8#32, 0xad010680#32,
    0x3ccc8380#32, 0x3cc78381#32, 0xf90023e8#32, 0xad020282#32,
    0x3cc88380#32, 0xad000281#32, 0x14000002#32
    ].flatMap leBytes32,
    relocs := [
    { offset := 0x8, kind := .call26,
      target := .atom handshakeChainCloneAtom.id 0,
      addend := 0 }
  ] }

def bug33MdpWin_186c : CodeAtom :=
  { id := { unit := "__bug33_mdp", idx := 0x186c }, align := 4,
    bytes := [
    0xf90023e8#32, 0xf940aa74#32, 0xf9002ff9#32, 0xb90067f8#32,
    0xb4000494#32
    ].flatMap leBytes32,
    relocs := [] }

def bug33MdpWin_190c : CodeAtom :=
  { id := { unit := "__bug33_mdp", idx := 0x190c }, align := 4,
    bytes := [
    0x52800119#32, 0xf940fa68#32, 0xf94073fc#32, 0xb100051f#32,
    0x54000260#32
    ].flatMap leBytes32,
    relocs := [] }

def bug33MdpWin_1968 : CodeAtom :=
  { id := { unit := "__bug33_mdp", idx := 0x1968 }, align := 4,
    bytes := [
    0x92800017#32, 0x14000005#32, 0x52800028#32, 0xf9000be8#32,
    0xf9410a68#32, 0xf90013e8#32, 0xf9411268#32, 0xb100051f#32,
    0x54000220#32
    ].flatMap leBytes32,
    relocs := [] }

def bug33MdpWin_19cc : CodeAtom :=
  { id := { unit := "__bug33_mdp", idx := 0x19cc }, align := 4,
    bytes := [
    0xf9001fe8#32, 0x14000004#32, 0x52800028#32, 0xf9001fff#32,
    0xf90007e8#32, 0xf940b678#32, 0xfd412668#32, 0xf9406ff6#32,
    0xb4000198#32, 0xf940b27a#32, 0x94000000#32, 0xaa1803e0#32,
    0x52800021#32, 0x94000000#32, 0xb400e4c0#32, 0xaa1a03e1#32,
    0xaa1803e2#32, 0xaa0003f5#32, 0x94000000#32, 0x14000002#32,
    0x52800035#32, 0xf940c27b#32, 0xb400029b#32, 0xf90003f7#32,
    0xaa1403f7#32, 0xaa1c03f4#32, 0xaa1603fc#32, 0xf940be76#32,
    0x94000000#32, 0xaa1b03e0#32, 0x52800021#32, 0x94000000#32,
    0xb400e3a0#32, 0xaa1603e1#32, 0xaa1b03e2#32, 0xaa0003fa#32,
    0x94000000#32, 0xaa1c03f6#32, 0xaa1403fc#32, 0xaa1703f4#32,
    0xf94003f7#32, 0x14000002#32
    ].flatMap leBytes32,
    relocs := [
    { offset := 0x28, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
      addend := 0 },
    { offset := 0x34, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false,
      addend := 0 },
    { offset := 0x48, kind := .call26,
      target := .sym "memcpy" false,
      addend := 0 },
    { offset := 0x70, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
      addend := 0 },
    { offset := 0x7c, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false,
      addend := 0 },
    { offset := 0x90, kind := .call26,
      target := .sym "memcpy" false,
      addend := 0 }
  ] }

def bug33MdpWin_1a78 : CodeAtom :=
  { id := { unit := "__bug33_mdp", idx := 0x1a78 }, align := 4,
    bytes := [
    0x912483e9#32, 0x912a03e8#32, 0xf9054ff6#32, 0xad410520#32,
    0xf90557f6#32, 0xf9055bfc#32, 0xf90563fc#32, 0x3c8b8100#32,
    0x3c8c8101#32, 0xad420520#32, 0xf90567f4#32, 0xf9056bf9#32,
    0x3c8d8100#32, 0x3c8e8101#32, 0xad400520#32, 0xf94053e9#32,
    0xf9056ff4#32, 0xf90573f8#32, 0x3c898100#32, 0x3c8a8101#32,
    0xf9402fe8#32, 0xf90547e9#32, 0xf90543e8#32, 0xf9054be8#32,
    0xf94043e8#32, 0xf90577f5#32, 0xf90553e8#32, 0xa94427e8#32,
    0xf9057bf8#32, 0xf9057ffb#32, 0xf9055fe9#32, 0xf9058be8#32,
    0xa940a3e9#32, 0xf90583fa#32, 0xf90587fb#32, 0xf905c3e8#32,
    0x294623ea#32, 0xf905dbe9#32, 0xb94067e9#32, 0xf905bff7#32,
    0xb90b97e8#32, 0xf94013e8#32, 0x7100013f#32, 0xb90bcbe9#32,
    0xf905cfe8#32, 0xb9402fe8#32, 0xf905c7f7#32, 0xb90ba3e8#32,
    0xf9401fe8#32, 0xb90b93ea#32, 0xf905d7e8#32, 0xf905dfe8#32,
    0xb9401fe8#32, 0xfd05ebe8#32, 0xb90bc3e8#32, 0x52800048#32,
    0x1a890108#32, 0xb94057e9#32, 0xb90bcfe9#32, 0xb940c3e9#32,
    0x6b09011f#32, 0x54000ae1#32, 0xf941cbe2#32, 0x394e73e5#32,
    0x910a43e0#32, 0xf9404fe3#32, 0xf9405be4#32, 0x912a03e1#32,
    0x2a1f03e6#32, 0x94000000#32, 0xf9414be8#32, 0xa94cd7fb#32,
    0xf9403ff8#32, 0x9108c3fa#32, 0xb100091f#32, 0x540085e1#32,
    0x90000008#32, 0x910d83fc#32, 0xf9400108#32, 0xf1000d1f#32,
    0x54000743#32
    ].flatMap leBytes32,
    relocs := [
    { offset := 0x114, kind := .call26,
      target := .atom tryDecryptWithStateAtom.id 0,
      addend := 0 },
    { offset := 0x130, kind := .adrpHi21,
      target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false,
      addend := 0 },
    { offset := 0x138, kind := .ldst64Lo12,
      target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false,
      addend := 0 }
  ] }

def bug33MdpWin_1ca0 : CodeAtom :=
  { id := { unit := "__bug33_mdp", idx := 0x1ca0 }, align := 4,
    bytes := [
    0x910f43e0#32, 0x912a03e1#32, 0x52802b02#32, 0xaa1503f9#32,
    0x94000000#32, 0xf9403be0#32, 0x910f43e1#32, 0x94000000#32,
    0x92800037#32, 0x140005d3#32
    ].flatMap leBytes32,
    relocs := [
    { offset := 0x10, kind := .call26,
      target := .sym "memcpy" false,
      addend := 0 },
    { offset := 0x1c, kind := .call26,
      target := .sym "_RNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord17set_session_state" false,
      addend := 0 }
  ] }

def bug33MdpWin_3410 : CodeAtom :=
  { id := { unit := "__bug33_mdp", idx := 0x3410 }, align := 4,
    bytes := [
    0xf941e7f4#32, 0xf941e3f5#32, 0xb40000f4#32, 0xaa1503f6#32,
    0xaa1603e0#32, 0x94000000#32, 0xf1000694#32, 0x9100c2d6#32,
    0x54ffff81#32, 0xf941dfe8#32, 0xb40000c8#32, 0x8b080508#32,
    0xaa1503e0#32, 0x52800102#32, 0xd37ced01#32, 0x94000000#32,
    0x3cc6c340#32, 0xb942afe8#32, 0xb1000aff#32, 0xb9429bf6#32,
    0x3d801340#32, 0xb90283e8#32, 0x54000201#32, 0xb94283e8#32,
    0x3dc01340#32, 0x910a1269#32, 0xa949aa60#32, 0xaa1903e1#32,
    0xb9028276#32, 0xaa1803e2#32, 0xb9029668#32, 0x3d800120#32,
    0xf9401548#32, 0xd63f0100#32, 0xf9405ff8#32, 0xf9015660#32,
    0xf9015a61#32, 0x17fff34f#32
    ].flatMap leBytes32,
    relocs := [
    { offset := 0x14, kind := .call26,
      target := .atom handshakeDropGlueSpeAtom.id 0,
      addend := 0 },
    { offset := 0x3c, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
      addend := 0 }
  ] }

def bug33MdpWin_3524 : CodeAtom :=
  { id := { unit := "__bug33_mdp", idx := 0x3524 }, align := 4,
    bytes := [
    0xad498740#32, 0x52800028#32, 0xb94383e9#32, 0xf9000377#32,
    0xb9000b76#32, 0x3c80c360#32, 0x3c81c361#32, 0xb9002f69#32,
    0x390a9268#32, 0x913183ff#32, 0xa9464ff4#32, 0xa94557f6#32,
    0xa9445ff8#32, 0xa94367fa#32, 0xa9426ffc#32, 0xa9417bfd#32,
    0x6cc723e9#32, 0xd65f03c0#32
    ].flatMap leBytes32,
    relocs := [] }

def bug33MdpWin_35d0 : CodeAtom :=
  { id := { unit := "__bug33_mdp", idx := 0x35d0 }, align := 4,
    bytes := [
    0xf9420268#32, 0xf941fe60#32, 0xf9400d08#32, 0xd63f0100#32,
    0xf9026e60#32, 0xf9027261#32, 0x17fff420#32
    ].flatMap leBytes32,
    relocs := [] }

def bug33MdpWins : List (Nat × CodeAtom) := [
  (0x0, bug33MdpWin_0000),
  (0x7c, bug33MdpWin_007c),
  (0x164, bug33MdpWin_0164),
  (0x1e0, bug33MdpWin_01e0),
  (0x218, bug33MdpWin_0218),
  (0x3d4, bug33MdpWin_03d4),
  (0x418, bug33MdpWin_0418),
  (0x48c, bug33MdpWin_048c),
  (0x668, bug33MdpWin_0668),
  (0x6d4, bug33MdpWin_06d4),
  (0x724, bug33MdpWin_0724),
  (0x7d8, bug33MdpWin_07d8),
  (0x850, bug33MdpWin_0850),
  (0x8bc, bug33MdpWin_08bc),
  (0x8ec, bug33MdpWin_08ec),
  (0x95c, bug33MdpWin_095c),
  (0x9f4, bug33MdpWin_09f4),
  (0xcc0, bug33MdpWin_0cc0),
  (0xddc, bug33MdpWin_0ddc),
  (0xfc0, bug33MdpWin_0fc0),
  (0x1260, bug33MdpWin_1260),
  (0x13dc, bug33MdpWin_13dc),
  (0x150c, bug33MdpWin_150c),
  (0x1798, bug33MdpWin_1798),
  (0x1830, bug33MdpWin_1830),
  (0x186c, bug33MdpWin_186c),
  (0x190c, bug33MdpWin_190c),
  (0x1968, bug33MdpWin_1968),
  (0x19cc, bug33MdpWin_19cc),
  (0x1a78, bug33MdpWin_1a78),
  (0x1ca0, bug33MdpWin_1ca0),
  (0x3410, bug33MdpWin_3410),
  (0x3524, bug33MdpWin_3524),
  (0x35d0, bug33MdpWin_35d0)
]

/-! ## 3. Narrow Loaded Context for `Bug33` `decrypt_prekey` -/

def Bug33DecryptPrekeyCtx (pl : LinkPlacement) : SepProp :=
  subAtomsLoaded pl handshakeDecryptPrekeyAtom.id bug33OuterWins ∗
  subAtomsLoaded pl messageDecryptPrekeyClosureAtom.id bug33MdpWins ∗
  RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_1Atom pl ∗
  RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_89Atom pl ∗
  RODataAtomLoaded libsignal_cli_handshake_cst16_off20Atom pl ∗
  RODataAtomLoaded libsignal_cli_handshake_cst16_off30Atom pl ∗
  RODataAtomLoaded handshakeDropGlueSpeJtAtom pl ∗
  CodeAtomLoaded dropGlueProcessPrekeyImplAtom pl ∗
  CodeAtomLoaded handshakeDropGlueSpeAtom pl ∗
  CodeAtomLoaded handshakeDropGlueChainAtom pl ∗
  CodeAtomLoaded handshakeDropGlueSessionStructureAtom pl

end BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekeyAtoms
