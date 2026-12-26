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
# `Natural/Bug21` Mutated `try_decrypt_with_state<ratchet::Coins>` Sub-Atom Windows

Pre-verified contiguous `CodeAtom` windows carved from `bug21TryDecryptAtom` (`3,168` B)
covering the single straight-line `pop()` eviction panic path (`+0x000 → +0x050 → +0x09c →
+0x160 → +0x1dc → +0x1ec → +0x2a8 → +0x398 → +0x4dc → +0x51c → +0x6f8 → +0x75c → +0x790 →
+0x7a0 → +0x7b4 → +0x880 → +0x8c8 → +0x9ac → +0x9e0 → +0xa44 → +0xa4c → +0xa64 → +0xab8 →
+0xad8 → +0xb38 → +0xb94 → +0x3d4 → +0x41c → +0x44c (SIGABRT)`).
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.NatTail.Bug21TryDecryptSubAtoms

open Arm64
open AtomSep.ObjLink (AtomId CodeAtom)
open scoped LibsignalBinary.Proofs.Common.RflKernel
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (checkSubCodeAtom)
open CryptoVerification.BugInjection.MutantAtoms (
  rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainECsc0EQJte0mPO_21libsignal_cli_ratchetAtomId
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_159AtomId
)

/-- Mutated `try_decrypt_with_state<ratchet::Coins>` atom (`3,168` B). -/
abbrev bug21TryDecryptAtom : CodeAtom :=
  rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom

/-- Mutant `AtomId` for `drop_glue<Chain>` (`libsignal_cli_ratchet`). -/
abbrev bug21DropChainAtomId : AtomId :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainECsc0EQJte0mPO_21libsignal_cli_ratchetAtomId

/-- Mutant `AtomId` for `fmt::Write for String` vtable (`lanon_159`). -/
abbrev bug21FmtWriteVtAtomId : AtomId :=
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_159AtomId

@[expose] def b21Win0000Atom : CodeAtom where
  id := { unit := "__b21_td", idx := 0x0000 }
  align := 4
  bytes := ([
    0xa9ba7bfd#32, 0xa9016ffc#32, 0xa90267fa#32, 0xa9035ff8#32, 0xa90457f6#32,
    0xa9054ff4#32, 0x910003fd#32, 0xd11543ff#32, 0xaa0003f3#32, 0x910643e8#32,
    0xaa0103e0#32, 0xf90003ff#32, 0x2a0603fa#32, 0x2a0503f8#32, 0xaa0403f6#32,
    0xaa0303fb#32, 0xf9001be2#32, 0xaa0103f5#32, 0x910b03f7#32, 0x910503f4#32,
    0x94000000#32, 0x394643e8#32, 0x7100051f#32, 0x54000280#32, 0xb8451288#32,
    0xb94197e9#32, 0xaa1503e0#32, 0xa95a2beb#32, 0xb90303e8#32, 0x3946c3e8#32,
    0xb80432e9#32, 0xf940cfe9#32, 0x381183a8#32, 0x390c7fe8#32, 0x910643e8#32,
    0xf81103aa#32, 0xf80472e9#32, 0xf804f2eb#32, 0xf80572ea#32, 0x94000000#32,
    0x394643e8#32, 0x7100051f#32, 0x540005c1#32
  ] : List (BitVec 32)).flatMap leBytes32
  relocs := [
    { offset := 0x50, kind := .call26, target := .sym "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState18local_identity_key" false, addend := 0 },
    { offset := 0x9c, kind := .call26, target := .sym "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState19remote_identity_key" false, addend := 0 }
  ]

theorem b21Win0000Atom_ok : checkSubCodeAtom bug21TryDecryptAtom b21Win0000Atom 0x0 = true := by
  rfl_kernel

@[expose] def b21Win0160Atom : CodeAtom where
  id := { unit := "__b21_td", idx := 0x0160 }
  align := 4
  bytes := ([
    0xb8452288#32, 0x79432fe9#32, 0x394647eb#32, 0xf846928c#32, 0x3946c7ed#32,
    0x3946a3ea#32, 0xb902d3e8#32, 0x7905abe9#32, 0xa959a7e8#32, 0xf901e3ec#32,
    0x390f23ed#32, 0x36001e2b#32, 0xb942d3eb#32, 0x390663e9#32, 0x93c92149#32,
    0xf900cbe8#32, 0x7945abec#32, 0xf9401be3#32, 0xb9003beb#32, 0x910c03e0#32,
    0x9100e3e2#32, 0xf845128b#32, 0x3900fbe8#32, 0xaa1b03e1#32, 0xf941e3e8#32,
    0xf80473e9#32, 0x394f23e9#32, 0x79007bec#32, 0xf803f3eb#32, 0xf804f3e8#32,
    0x39015fe9#32, 0x94000000#32
  ] : List (BitVec 32)).flatMap leBytes32
  relocs := [
    { offset := 0x7c, kind := .call26, target := .sym "_RNvMNtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB2_11IdentityKey15is_same_account" false, addend := 0 }
  ]

theorem b21Win0160Atom_ok : checkSubCodeAtom bug21TryDecryptAtom b21Win0160Atom 0x160 = true := by
  rfl_kernel

@[expose] def b21Win01e0Atom : CodeAtom where
  id := { unit := "__b21_td", idx := 0x01e0 }
  align := 4
  bytes := ([
    0x2a0003e1#32, 0x910643e8#32, 0xaa1503e0#32, 0x94000000#32, 0xf940cbe8#32,
    0x3cc58280#32, 0x3cc68281#32, 0x3cc78282#32, 0xb100051f#32, 0xad0206e0#32,
    0x3d801ae2#32, 0x54000ae0#32, 0x910643f9#32, 0x9100e3fc#32, 0xf9001fe8#32,
    0x3ccc8320#32, 0x3ccd8321#32, 0xf9401be8#32, 0x3cc38322#32, 0x9100e3e0#32,
    0x9100e2c1#32, 0x3c8c8380#32, 0x3cce8320#32, 0x3c8d8381#32, 0x3ccf8321#32,
    0x3c8e8380#32, 0x3cc88320#32, 0x3c8f8381#32, 0x3cc98321#32, 0x3c888380#32,
    0x3cca8320#32, 0x3c898381#32, 0x3ccb8321#32, 0x3c8a8380#32, 0x3cc48320#32,
    0x3c8b8381#32, 0x3cc58321#32, 0xf90153e8#32, 0xb9406ac8#32, 0xad0407e0#32,
    0x3cc68320#32, 0x3cc78321#32, 0xb9002be8#32, 0x910643e8#32, 0xad0507e0#32,
    0xad4202e1#32, 0x390ab3fa#32, 0xad0203e1#32, 0x3dc01ae1#32, 0xad030be1#32,
    0x94000000#32, 0xb94193ea#32, 0x7100095f#32, 0x54000721#32
  ] : List (BitVec 32)).flatMap leBytes32
  relocs := [
    { offset := 0xc, kind := .call26, target := .sym "_RNvMs_NtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB4_13TripleRatchet18from_session_state" false, addend := 0 },
    { offset := 0xc8, kind := .call26, target := .sym "_RNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState23find_receiver_chain_key" false, addend := 0 }
  ]

theorem b21Win01e0Atom_ok : checkSubCodeAtom bug21TryDecryptAtom b21Win01e0Atom 0x1e0 = true := by
  rfl_kernel

@[expose] def b21Win0398Atom : CodeAtom where
  id := { unit := "__b21_td", idx := 0x0398 }
  align := 4
  bytes := ([
    0xf90013fb#32, 0xb94197e8#32, 0xf940cfe9#32, 0x3cc18320#32, 0x7100055f#32,
    0x910f03fa#32, 0xb941a3ea#32, 0xb941a7fb#32, 0x3d801740#32, 0x54000901#32
  ] : List (BitVec 32)).flatMap leBytes32
  relocs := []

theorem b21Win0398Atom_ok : checkSubCodeAtom bug21TryDecryptAtom b21Win0398Atom 0x398 = true := by
  rfl_kernel

@[expose] def b21Win03d4Atom : CodeAtom where
  id := { unit := "__b21_td", idx := 0x03d4 }
  align := 4
  bytes := ([
    0x52800028#32, 0x3dc002e0#32, 0x3dc04b21#32, 0xa93c23bf#32, 0x52800408#32,
    0xf9401be0#32, 0x72ac0008#32, 0x90000009#32, 0x91000129#32, 0xf901ebe8#32,
    0xd10103a8#32, 0x910f03e1#32, 0xb902e3fb#32, 0x3d8006e0#32, 0x3c8242e1#32,
    0xf81d03bf#32, 0xf901e3e8#32, 0xf901e7e9#32, 0x94000000#32, 0x35004080#32,
    0xa97c6fbc#32, 0x910643e8#32, 0xf85d03a6#32, 0xb9402be3#32, 0x9100e3e0#32,
    0x9100e2c1#32, 0x910b43e2#32, 0x2a1803e4#32, 0xaa1b03e5#32, 0xb9001ff8#32,
    0x94000000#32
  ] : List (BitVec 32)).flatMap leBytes32
  relocs := [
    { offset := 0x1c, kind := .adrpHi21, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_159AtomId 0, addend := 0 },
    { offset := 0x20, kind := .addLo12, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_159AtomId 0, addend := 0 },
    { offset := 0x48, kind := .call26, target := .sym "_RNvXsm_NtCsam87zzszM7h_14libsignal_core7addressNtB5_15ProtocolAddressNtNtCs2kXltWtc1W_4core3fmt7Display3fmt" false, addend := 0 },
    { offset := 0x78, kind := .call26, target := .sym "_RNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_key" false, addend := 0 }
  ]

theorem b21Win03d4Atom_ok : checkSubCodeAtom bug21TryDecryptAtom b21Win03d4Atom 0x3d4 = true := by
  rfl_kernel

@[expose] def b21Win04dcAtom : CodeAtom where
  id := { unit := "__b21_td", idx := 0x04dc }
  align := 4
  bytes := ([
    0xb94053e8#32, 0x7100051f#32, 0x54000fe1#32, 0x3cc743e0#32, 0x3cc843e1#32,
    0x6f00e403#32, 0x3ccc83e2#32, 0x910643e8#32, 0x911103e0#32, 0xad030740#32,
    0x3ccb83e0#32, 0x9100e2c1#32, 0x911083e2#32, 0xad040b40#32, 0x3c8b83e3#32,
    0x3c8c83e3#32, 0x94000000#32, 0xb94193e8#32, 0x36000ea8#32
  ] : List (BitVec 32)).flatMap leBytes32
  relocs := [
    { offset := 0x40, kind := .call26, target := .sym "_RNvMs2_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_7RootKey12create_chain" false, addend := 0 }
  ]

theorem b21Win04dcAtom_ok : checkSubCodeAtom bug21TryDecryptAtom b21Win04dcAtom 0x4dc = true := by
  rfl_kernel

@[expose] def b21Win06f8Atom : CodeAtom where
  id := { unit := "__b21_td", idx := 0x06f8 }
  align := 4
  bytes := ([
    0x3cc24321#32, 0x3dc00720#32, 0x910643e0#32, 0x3cc38322#32, 0xf940cfe8#32,
    0x52800401#32, 0x3d805741#32, 0xb94197e9#32, 0xb941c7fb#32, 0x3d802b40#32,
    0x3c8fc340#32, 0x3dc05740#32, 0x3d803b42#32, 0x3d8042e0#32, 0x3dc03b40#32,
    0xf80f4348#32, 0xb941b3e8#32, 0x3c814340#32, 0x6f00e400#32, 0xb9001ff8#32,
    0xb81603a9#32, 0xb817c3a8#32, 0xad088742#32, 0xb903d3fb#32, 0xad000320#32,
    0x94000000#32, 0x3946bfe9#32, 0x394643e8#32, 0x5280080a#32, 0xd10103a0#32,
    0xd103c3b8#32, 0x3300152a#32, 0x121d1108#32, 0x390643e8#32, 0xd103c3a8#32,
    0x3906bfea#32, 0xad400720#32, 0xad0a8740#32, 0x94000000#32, 0xad4a8740#32,
    0xd10103a0#32, 0xad060740#32, 0x94000000#32, 0x910643e8#32, 0xd10283a0#32,
    0x9100e2c1#32, 0x91008302#32, 0x94000000#32, 0xb94193e8#32, 0x7100051f#32,
    0x54000601#32
  ] : List (BitVec 32)).flatMap leBytes32
  relocs := [
    { offset := 0x64, kind := .call26, target := .sym "signal_session_coins_fill" false, addend := 0 },
    { offset := 0x98, kind := .call26, target := .sym "_RNvMNtNtCsam87zzszM7h_14libsignal_core5curve10curve25519NtB2_10PrivateKey23derive_public_key_bytes" false, addend := 0 },
    { offset := 0xa8, kind := .call26, target := .sym "_RNvXsa_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_12StaticSecretNtNtNtCs2kXltWtc1W_4core3ops4drop4Drop4drop" false, addend := 0 },
    { offset := 0xbc, kind := .call26, target := .sym "_RNvMs2_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_7RootKey12create_chain" false, addend := 0 }
  ]

theorem b21Win06f8Atom_ok : checkSubCodeAtom bug21TryDecryptAtom b21Win06f8Atom 0x6f8 = true := by
  rfl_kernel

@[expose] def b21Win0880Atom : CodeAtom where
  id := { unit := "__b21_td", idx := 0x0880 }
  align := 4
  bytes := ([
    0xb940b7e8#32, 0x3cc38320#32, 0x9100e2c0#32, 0x3dc00721#32, 0x3cc24322#32,
    0xb941b3ea#32, 0x7100011f#32, 0xb941c7f8#32, 0x1a9f07e9#32, 0xad098b40#32,
    0x4b090108#32, 0xb94197e9#32, 0x3c88c381#32, 0xb900e3e8#32, 0xf940cfe8#32,
    0xb900d7ea#32, 0xb900bbe9#32, 0xf8084388#32, 0x94000000#32, 0xaa0103fc#32,
    0xb6f806e1#32
  ] : List (BitVec 32)).flatMap leBytes32
  relocs := [
    { offset := 0x48, kind := .call26, target := .sym "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serialize" false, addend := 0 }
  ]

theorem b21Win0880Atom_ok : checkSubCodeAtom bug21TryDecryptAtom b21Win0880Atom 0x880 = true := by
  rfl_kernel

@[expose] def b21Win09acAtom : CodeAtom where
  id := { unit := "__b21_td", idx := 0x09ac }
  align := 4
  bytes := ([
    0xb90013f8#32, 0xf90007e0#32, 0xb400047c#32, 0xaa0003f8#32, 0x94000000#32,
    0xaa1c03e0#32, 0x52800021#32, 0x5280003a#32, 0x94000000#32, 0xb4fff840#32,
    0xaa1803e1#32, 0xaa1c03e2#32, 0xaa0003fa#32, 0x94000000#32, 0x14000018#32
  ] : List (BitVec 32)).flatMap leBytes32
  relocs := [
    { offset := 0x10, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
    { offset := 0x20, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
    { offset := 0x34, kind := .call26, target := .sym "memcpy" false, addend := 0 }
  ]

theorem b21Win09acAtom_ok : checkSubCodeAtom bug21TryDecryptAtom b21Win09acAtom 0x9ac = true := by
  rfl_kernel

@[expose] def b21Win0a44Atom : CodeAtom where
  id := { unit := "__b21_td", idx := 0x0a44 }
  align := 4
  bytes := ([
    0x910643e8#32, 0x910f03e0#32, 0x94000000#32, 0xf94027f8#32, 0xf9401fe8#32,
    0xeb08031f#32, 0x54000061#32, 0x9100e3e0#32, 0x94000000#32, 0x52800d08#32,
    0xf94023e9#32, 0x9b082709#32, 0x52800028#32, 0xa9027d28#32, 0x52800108#32,
    0xa900693c#32, 0xa9017d3c#32, 0xa903213f#32, 0x91000708#32, 0xf900213f#32,
    0x3dc00320#32, 0x3c848120#32, 0x3dc00720#32, 0x3c858120#32, 0xf90027e8#32,
    0xb40000dc#32, 0xf94007e0#32, 0xaa1c03e1#32, 0x52800022#32, 0x94000000#32,
    0xf94027e8#32, 0xb94013fa#32, 0xf100191f#32, 0x9100e3f8#32, 0x540003c3#32,
    0x52800d1c#32, 0x14000003#32
  ] : List (BitVec 32)).flatMap leBytes32
  relocs := [
    { offset := 0x8, kind := .call26, target := .sym "_RNvMs0_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtNtNtB7_7ratchet4keys8ChainKey5to_pb" false, addend := 0 },
    { offset := 0x20, kind := .call26, target := .sym "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainE8grow_oneBU_" false, addend := 0 },
    { offset := 0x74, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }
  ]

theorem b21Win0a44Atom_ok : checkSubCodeAtom bug21TryDecryptAtom b21Win0a44Atom 0xa44 = true := by
  rfl_kernel

@[expose] def b21Win0ad8Atom : CodeAtom where
  id := { unit := "__b21_td", idx := 0x0ad8 }
  align := 4
  bytes := ([
    0xf100151f#32, 0x54000349#32, 0xd1000508#32, 0xf94023e9#32, 0x9b1c2509#32,
    0xf90027e8#32, 0x3dc00120#32, 0x3d800320#32, 0x3dc00d20#32, 0x3d800f20#32,
    0x3dc01120#32, 0x3d801320#32, 0x3dc01520#32, 0x3d801720#32, 0xf940312a#32,
    0xf900fbea#32, 0xf940cbea#32, 0x3dc00520#32, 0xb100055f#32, 0x3d800720#32,
    0x3dc00920#32, 0x3d800b20#32, 0x54fffd40#32, 0x910643e0#32, 0x94000000#32,
    0xf94027e8#32, 0x17ffffe6#32, 0x910f03e9#32, 0x52800028#32, 0xb900a7fa#32,
    0xad498924#32, 0xb90053e8#32, 0xad450520#32, 0x3d8022e2#32, 0x3c85c302#32,
    0xad460923#32, 0xad0206e0#32, 0x3c82c301#32, 0x3c81c300#32, 0xad488121#32,
    0x3c84c302#32, 0x3c83c303#32, 0xb9401ff8#32, 0xad030ae3#32, 0x3c8a83e4#32,
    0x3d8002e0#32, 0x3d804b21#32, 0x17fffe10#32
  ] : List (BitVec 32)).flatMap leBytes32
  relocs := [
    { offset := 0x60, kind := .call26, target := .atom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainECsc0EQJte0mPO_21libsignal_cli_ratchetAtomId 0, addend := 0 }
  ]

theorem b21Win0ad8Atom_ok : checkSubCodeAtom bug21TryDecryptAtom b21Win0ad8Atom 0xad8 = true := by
  rfl_kernel

end BugInjection.Proofs.Computational.NatTail.Bug21TryDecryptSubAtoms
