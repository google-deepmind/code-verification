/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib -- proof-setup: allow-public-import
public import GeneratedLean.BugInjectionMutantAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Common.RflKernel

/-!
# Literal Sub-Atom Windows for `Natural/Bug05` (`PrekeyReject.Bug05Atoms`)

Exports `bug05PqxdhAcceptAtom` (`<Pqxdh as Handshake>::accept`) and the 7
literal sub-atom windows (`b05Win*Atom`) with `rfl_kernel` `checkSubCodeAtom`
proofs covering `Natural/Bug05`'s straight-line happy path when `ourOpkKp = none`
and `ctBs.length = 1570 ≥ 1569`.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.PrekeyReject.Bug05Atoms

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64 (leBytes32)
open AtomSep.ObjLink (AtomId CodeAtom)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (checkSubCodeAtom)

abbrev bug05PqxdhAcceptAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom

abbrev bug05HkdfExtractId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE7extractCsaH01afIOROt_18libsignal_protocolAtomId

abbrev bug05HkdfExpandId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE17expand_multi_infoCsaH01afIOROt_18libsignal_protocolAtomId

abbrev bug05PqxdhInfoId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_362AtomId

@[expose] def b05Win0000Atom : CodeAtom :=
  { id := { unit := "__pk_rej_b05", idx := 0x0000 }, align := 4
    bytes := ([
      0xa9bb7bfd#32, 0xf9000bfc#32, 0xa9025ff8#32, 0xa90357f6#32, 0xa9044ff4#32,
      0x910003fd#32, 0xd14007ff#32, 0xf90003ff#32, 0xd10c03ff#32, 0xaa0003f4#32,
      0x91028000#32, 0xaa0803f3#32, 0x94000000#32, 0x36000480#32, 0x94000000#32,
      0x52801800#32, 0x52800021#32, 0x94000000#32, 0xb4003280#32, 0x6f07e7e0#32,
      0x52801808#32, 0xaa0003f5#32, 0xa90083e8#32, 0x52800408#32, 0x91020281#32,
      0xf9000fe8#32, 0x910083e8#32, 0xad000000#32, 0x91018280#32, 0x94000000#32,
      0xa94263e8#32, 0xf9401bf7#32, 0xf100051f#32, 0x540008e0#32, 0xf10286ff#32,
      0x54002c02#32, 0x52800416#32, 0xb4000437#32, 0x8b1602a0#32, 0xaa1803e1#32,
      0xaa1703e2#32, 0x94000000#32, 0x8b1702d6#32, 0xaa1803e0#32, 0xaa1703e1#32,
      0x52800022#32, 0xf9000ff6#32, 0x94000000#32, 0x14000017#32
    ] : List (BitVec 32)).flatMap leBytes32
    relocs := [
      { offset := 0x30, kind := .call26,
        target := .sym
          "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey12is_canonical"
          false,
        addend := 0 },
      { offset := 0x38, kind := .call26,
        target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2"
          false,
        addend := 0 },
      { offset := 0x44, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false,
        addend := 0 },
      { offset := 0x74, kind := .call26,
        target := .sym
          "_RNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreement"
          false,
        addend := 0 },
      { offset := 0xa4, kind := .call26,
        target := .sym "memcpy" false,
        addend := 0 },
      { offset := 0xbc, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
        addend := 0 }
    ] }

theorem b05Win0000_sub :
    checkSubCodeAtom bug05PqxdhAcceptAtom b05Win0000Atom 0x0000 = true := by
  rfl_kernel

@[expose] def b05Win011cAtom : CodeAtom :=
  { id := { unit := "__pk_rej_b05", idx := 0x011c }, align := 4
    bytes := ([
      0x910083e8#32, 0x91008280#32, 0x91028281#32, 0x94000000#32, 0xa94263e8#32,
      0xf9401bf7#32, 0xf100051f#32, 0x54000340#32, 0xf94007e8#32, 0xcb160108#32,
      0xeb0802ff#32, 0x54002728#32, 0xb4000197#32, 0x8b1602a0#32, 0xaa1803e1#32,
      0xaa1703e2#32, 0x94000000#32, 0x8b1702d6#32, 0xaa1803e0#32, 0xaa1703e1#32,
      0x52800022#32, 0xf9000ff6#32, 0x94000000#32, 0x14000002#32, 0xf9000ff6#32,
      0x910083e8#32, 0x91018280#32, 0x91028281#32, 0x94000000#32, 0xa94263e8#32,
      0xf9401bf7#32, 0xf100051f#32, 0x54000621#32
    ] : List (BitVec 32)).flatMap leBytes32
    relocs := [
      { offset := 0xc, kind := .call26,
        target := .sym
          "_RNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreement"
          false,
        addend := 0 },
      { offset := 0x40, kind := .call26,
        target := .sym "memcpy" false,
        addend := 0 },
      { offset := 0x58, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
        addend := 0 },
      { offset := 0x70, kind := .call26,
        target := .sym
          "_RNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreement"
          false,
        addend := 0 }
    ] }

theorem b05Win011c_sub :
    checkSubCodeAtom bug05PqxdhAcceptAtom b05Win011cAtom 0x011c = true := by
  rfl_kernel

@[expose] def b05Win0260Atom : CodeAtom :=
  { id := { unit := "__pk_rej_b05", idx := 0x0260 }, align := 4
    bytes := ([
      0xf94007e8#32, 0xcb160108#32, 0xeb0802ff#32, 0x54001f08#32, 0xb40001f7#32,
      0x8b1602a0#32, 0xaa1803e1#32, 0xaa1703e2#32, 0x94000000#32, 0x8b1702c8#32,
      0xaa1803e0#32, 0xaa1703e1#32, 0x52800022#32, 0xf9000fe8#32, 0x94000000#32,
      0x3943a288#32, 0x7100051f#32, 0x540000c0#32, 0x1400001d#32
    ] : List (BitVec 32)).flatMap leBytes32
    relocs := [
      { offset := 0x20, kind := .call26,
        target := .sym "memcpy" false,
        addend := 0 },
      { offset := 0x38, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
        addend := 0 }
    ] }

theorem b05Win0260_sub :
    checkSubCodeAtom bug05PqxdhAcceptAtom b05Win0260Atom 0x0260 = true := by
  rfl_kernel

@[expose] def b05Win031cAtom : CodeAtom :=
  { id := { unit := "__pk_rej_b05", idx := 0x031c }, align := 4
    bytes := ([
      0xf9407288#32, 0xf940050a#32, 0xb400018a#32, 0xf9400115#32, 0x394002a8#32,
      0xf100211f#32, 0x54000141#32, 0xd2800109#32, 0xf118855f#32, 0xf2f00009#32,
      0x540002c2#32
    ] : List (BitVec 32)).flatMap leBytes32
    relocs := [] }

theorem b05Win031c_sub :
    checkSubCodeAtom bug05PqxdhAcceptAtom b05Win031cAtom 0x031c = true := by
  rfl_kernel

@[expose] def b05Win039cAtom : CodeAtom :=
  { id := { unit := "__pk_rej_b05", idx := 0x039c }, align := 4
    bytes := ([
      0xf9406e88#32, 0xf131811f#32, 0x54001301#32, 0xf9406a81#32, 0x52818be2#32,
      0x38401428#32, 0x390083e8#32, 0x910083e8#32, 0xb2400100#32, 0x94000000#32,
      0x394006a8#32, 0x91000aa1#32, 0x5280c3e2#32, 0x393203e8#32, 0x913203e8#32,
      0xb2400100#32, 0x94000000#32, 0xd10183a8#32, 0x910083e0#32, 0x913203e1#32,
      0x94000000#32, 0x94000000#32, 0x52800400#32, 0x52800021#32, 0x94000000#32,
      0xb4001580#32, 0xf9400ff6#32, 0xf94007f4#32, 0x910083f7#32, 0x3dc4a2e0#32,
      0x3dc4a6e1#32, 0xcb160288#32, 0xf1007d1f#32, 0xad000400#32, 0x54001249#32,
      0xf9400bf5#32, 0xad400400#32, 0x52800401#32, 0x52800022#32, 0x8b1602a8#32,
      0xad000500#32, 0x94000000#32, 0x6f00e400#32, 0x910083e0#32, 0x910082c4#32,
      0xaa1f03e1#32, 0xaa1503e3#32, 0x3d84b6e0#32, 0x3d84b2e0#32, 0x3d84aee0#32,
      0x3d84aae0#32, 0x3d84a6e0#32, 0x3d84a2e0#32, 0x94000000#32
    ] : List (BitVec 32)).flatMap leBytes32
    relocs := [
      { offset := 0x24, kind := .call26,
        target := .sym "memcpy" false,
        addend := 0 },
      { offset := 0x40, kind := .call26,
        target := .sym "memcpy" false,
        addend := 0 },
      { offset := 0x50, kind := .call26,
        target := .sym
          "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber11decapsulate"
          false,
        addend := 0 },
      { offset := 0x54, kind := .call26,
        target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2"
          false,
        addend := 0 },
      { offset := 0x60, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false,
        addend := 0 },
      { offset := 0xa4, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
        addend := 0 },
      { offset := 0xd4, kind := .call26,
        target := .atom bug05HkdfExtractId 0,
        addend := 0 }
    ] }

theorem b05Win039c_sub :
    checkSubCodeAtom bug05PqxdhAcceptAtom b05Win039cAtom 0x039c = true := by
  rfl_kernel

@[expose] def b05Win0474Atom : CodeAtom :=
  { id := { unit := "__pk_rej_b05", idx := 0x0474 }, align := 4
    bytes := ([
      0xad4386e0#32, 0x90000008#32, 0x91000108#32, 0x913203f6#32, 0x528005c9#32,
      0x913203e0#32, 0x910083e1#32, 0xd10183a2#32, 0x3d832ee0#32, 0xad448ae0#32,
      0x3d8332e1#32, 0x52800c03#32, 0x910102d8#32, 0xa90227e8#32, 0x3d8336e0#32,
      0xad4287e0#32, 0x3d833ae2#32, 0x3dc013e2#32, 0x3d831ee0#32, 0x3d8322e1#32,
      0xad4387e0#32, 0x3d831ae2#32, 0x3d8326e0#32, 0x3d832ae1#32, 0x94000000#32,
      0x6f00e400#32, 0xad0103e0#32, 0xad0203e0#32, 0x3dc00be0#32, 0x3dc00fe1#32,
      0x3dc013e2#32, 0x3dc017e3#32, 0x3d8326e3#32, 0x3d8322e2#32, 0x3d831ee1#32,
      0x3d831ae0#32, 0xb900667f#32, 0x3dc4aae2#32, 0x3dc4aee3#32, 0x3dc4b2e4#32,
      0x3dc4a6e0#32, 0x3dc4a2e1#32, 0xb900027f#32, 0xad020fe2#32, 0x3dc4b6e2#32,
      0xad0103e1#32, 0xad030be4#32, 0x3dc013e2#32, 0x3d831ee0#32, 0x3d831ae1#32,
      0xad4287e0#32, 0x3d832ae2#32, 0x3d832ee0#32, 0x3dc01fe0#32, 0x3d8322e1#32,
      0x3d8326e0#32, 0x3dc322e0#32, 0x3dc326e1#32, 0x3c824260#32, 0x3dc32ae0#32,
      0x3c834261#32, 0x3dc32ee1#32, 0x3c844260#32, 0x3dc31ae0#32, 0x3c854261#32,
      0x3dc31ee1#32, 0x3c804260#32, 0x3c814261#32, 0xb4000314#32, 0xaa1503e0#32,
      0xaa1403e1#32, 0x14000013#32
    ] : List (BitVec 32)).flatMap leBytes32
    relocs := [
      { offset := 0x4, kind := .adrpHi21,
        target := .atom bug05PqxdhInfoId 0,
        addend := 0 },
      { offset := 0x8, kind := .addLo12,
        target := .atom bug05PqxdhInfoId 0,
        addend := 0 },
      { offset := 0x60, kind := .call26,
        target := .atom bug05HkdfExpandId 0,
        addend := 0 }
    ] }

theorem b05Win0474_sub :
    checkSubCodeAtom bug05PqxdhAcceptAtom b05Win0474Atom 0x0474 = true := by
  rfl_kernel

@[expose] def b05Win05dcAtom : CodeAtom :=
  { id := { unit := "__pk_rej_b05", idx := 0x05dc }, align := 4
    bytes := ([
      0x52800022#32, 0x94000000#32, 0x914007ff#32, 0x910c03ff#32, 0xa9444ff4#32,
      0xf9400bfc#32, 0xa94357f6#32, 0xa9425ff8#32, 0xa8c57bfd#32, 0xd65f03c0#32
    ] : List (BitVec 32)).flatMap leBytes32
    relocs := [
      { offset := 0x4, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
        addend := 0 }
    ] }

theorem b05Win05dc_sub :
    checkSubCodeAtom bug05PqxdhAcceptAtom b05Win05dcAtom 0x05dc = true := by
  rfl_kernel

end BugInjection.Proofs.Computational.PrekeyReject.Bug05Atoms
