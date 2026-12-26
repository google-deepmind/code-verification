/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import

/-!
# Core Non-`SignalMessage` Codec Context (`Protocol.CodecsCoreCtx`)

Factors the 23 non-`SignalMessage` atoms of `ProtocolCodecsCtx` (`15` code + `8` `.rodata`,
excluding the 4 `SignalMessage::{compute_mac,serialize_addresses,verify_mac_with_addresses,new}`
code atoms and the unused `cst8_off90Atom`) into `ProtocolCodecsCoreCtx`, so mutant ELF proofs
that replace a single `SignalMessage` method can reuse all unchanged prost/PreKey/Session codec
proofs without duplicating them.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsCoreCtx

open AtomSep (SepProp SepPersistent Entails CodeAtomLoaded RODataAtomLoaded)
open AtomSep.ObjLink (LinkPlacement)
open LibsignalBinary.Generated.Protocol (
  rINvNtCslxaXlBbp2xk_5prost8encoding10skip_fieldQRShECsaH01afIOROt_18libsignal_protocolAtom
  rINvNtNtCslxaXlBbp2xk_5prost8encoding5bytes5mergeINtNtCshlmZ2E5RoO1_5alloc3vec3VechEQRShECsaH01afIOROt_18libsignal_protocolAtom
  rINvNtNtCslxaXlBbp2xk_5prost8encoding5int325mergeQRShECsaH01afIOROt_18libsignal_protocolAtom
  rINvNtNtCslxaXlBbp2xk_5prost8encoding6uint645mergeQRShECsaH01afIOROt_18libsignal_protocolAtom
  rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13encode_varintINtNtCshlmZ2E5RoO1_5alloc3vec3VechEECsaH01afIOROt_18libsignal_protocolAtom
  rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainQRShEBVAtom
  rINvNtNtCslxaXlBbp2xk_5prost8encoding7message6encodeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainINtNtCshlmZ2E5RoO1_5alloc3vec3VechEEBWAtom
  rNvMs3_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_19PreKeySignalMessage3newAtom
  rNvMs_NtNtCsaH01afIOROt_18libsignal_protocol5state6prekeyNtB4_12PreKeyRecord11deserializeAtom
  rNvMs_NtNtCsaH01afIOROt_18libsignal_protocol5state6prekeyNtB4_12PreKeyRecord8key_pairAtom
  rNvNtNtCslxaXlBbp2xk_5prost8encoding6varint19decode_varint_sliceAtom
  rNvXs1_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_13SignalMessageINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_fromAtom
  rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom
  rNvXs5_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_19PreKeySignalMessageINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_fromAtom
  rNvXsc_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_19PreKeySignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom
  cst16_off3e0Atom
  cst16_off500Atom
  cst16_off510Atom
  cst16_off520Atom
  cst16_off570Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_572Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_573Atom
)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolCodecsCtx)

/-- Persistent context of the `21` non-`SignalMessage` codec atoms (`14` code + `7` `.rodata`)
from `ProtocolCodecsCoreCtx`, excluding `SignalMessage::try_from` (for mutants that replace
`SignalMessage::try_from`). -/
@[expose] def ProtocolCodecsCoreNoTryFromCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rINvNtCslxaXlBbp2xk_5prost8encoding10skip_fieldQRShECsaH01afIOROt_18libsignal_protocolAtom pl ∗
  CodeAtomLoaded rINvNtNtCslxaXlBbp2xk_5prost8encoding5bytes5mergeINtNtCshlmZ2E5RoO1_5alloc3vec3VechEQRShECsaH01afIOROt_18libsignal_protocolAtom pl ∗
  CodeAtomLoaded rINvNtNtCslxaXlBbp2xk_5prost8encoding5int325mergeQRShECsaH01afIOROt_18libsignal_protocolAtom pl ∗
  CodeAtomLoaded rINvNtNtCslxaXlBbp2xk_5prost8encoding6uint645mergeQRShECsaH01afIOROt_18libsignal_protocolAtom pl ∗
  CodeAtomLoaded rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13encode_varintINtNtCshlmZ2E5RoO1_5alloc3vec3VechEECsaH01afIOROt_18libsignal_protocolAtom pl ∗
  CodeAtomLoaded rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainQRShEBVAtom pl ∗
  CodeAtomLoaded rINvNtNtCslxaXlBbp2xk_5prost8encoding7message6encodeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainINtNtCshlmZ2E5RoO1_5alloc3vec3VechEEBWAtom pl ∗
  CodeAtomLoaded rNvMs3_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_19PreKeySignalMessage3newAtom pl ∗
  CodeAtomLoaded rNvMs_NtNtCsaH01afIOROt_18libsignal_protocol5state6prekeyNtB4_12PreKeyRecord11deserializeAtom pl ∗
  CodeAtomLoaded rNvMs_NtNtCsaH01afIOROt_18libsignal_protocol5state6prekeyNtB4_12PreKeyRecord8key_pairAtom pl ∗
  CodeAtomLoaded rNvNtNtCslxaXlBbp2xk_5prost8encoding6varint19decode_varint_sliceAtom pl ∗
  CodeAtomLoaded rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom pl ∗
  CodeAtomLoaded rNvXs5_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_19PreKeySignalMessageINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_fromAtom pl ∗
  CodeAtomLoaded rNvXsc_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_19PreKeySignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom pl ∗
  RODataAtomLoaded cst16_off3e0Atom pl ∗
  RODataAtomLoaded cst16_off500Atom pl ∗
  RODataAtomLoaded cst16_off510Atom pl ∗
  RODataAtomLoaded cst16_off520Atom pl ∗
  RODataAtomLoaded cst16_off570Atom pl ∗
  RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_572Atom pl ∗
  RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_573Atom pl

instance instSepPersistentProtocolCodecsCoreNoTryFromCtx (pl : LinkPlacement) :
    SepPersistent (ProtocolCodecsCoreNoTryFromCtx pl) := by
  unfold ProtocolCodecsCoreNoTryFromCtx
  infer_instance

/-- Persistent context of the `22` non-`SignalMessage` codec atoms (`15` code + `7` `.rodata`)
from `ProtocolCodecsCtx` (excluding `cst16_off4d0Atom`, which lives in `ProtocolPqxdhCanonCtx`). -/
@[expose] def ProtocolCodecsCoreCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rINvNtCslxaXlBbp2xk_5prost8encoding10skip_fieldQRShECsaH01afIOROt_18libsignal_protocolAtom pl ∗
  CodeAtomLoaded rINvNtNtCslxaXlBbp2xk_5prost8encoding5bytes5mergeINtNtCshlmZ2E5RoO1_5alloc3vec3VechEQRShECsaH01afIOROt_18libsignal_protocolAtom pl ∗
  CodeAtomLoaded rINvNtNtCslxaXlBbp2xk_5prost8encoding5int325mergeQRShECsaH01afIOROt_18libsignal_protocolAtom pl ∗
  CodeAtomLoaded rINvNtNtCslxaXlBbp2xk_5prost8encoding6uint645mergeQRShECsaH01afIOROt_18libsignal_protocolAtom pl ∗
  CodeAtomLoaded rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13encode_varintINtNtCshlmZ2E5RoO1_5alloc3vec3VechEECsaH01afIOROt_18libsignal_protocolAtom pl ∗
  CodeAtomLoaded rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainQRShEBVAtom pl ∗
  CodeAtomLoaded rINvNtNtCslxaXlBbp2xk_5prost8encoding7message6encodeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainINtNtCshlmZ2E5RoO1_5alloc3vec3VechEEBWAtom pl ∗
  CodeAtomLoaded rNvMs3_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_19PreKeySignalMessage3newAtom pl ∗
  CodeAtomLoaded rNvMs_NtNtCsaH01afIOROt_18libsignal_protocol5state6prekeyNtB4_12PreKeyRecord11deserializeAtom pl ∗
  CodeAtomLoaded rNvMs_NtNtCsaH01afIOROt_18libsignal_protocol5state6prekeyNtB4_12PreKeyRecord8key_pairAtom pl ∗
  CodeAtomLoaded rNvNtNtCslxaXlBbp2xk_5prost8encoding6varint19decode_varint_sliceAtom pl ∗
  CodeAtomLoaded rNvXs1_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_13SignalMessageINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_fromAtom pl ∗
  CodeAtomLoaded rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom pl ∗
  CodeAtomLoaded rNvXs5_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_19PreKeySignalMessageINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_fromAtom pl ∗
  CodeAtomLoaded rNvXsc_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_19PreKeySignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom pl ∗
  RODataAtomLoaded cst16_off3e0Atom pl ∗
  RODataAtomLoaded cst16_off500Atom pl ∗
  RODataAtomLoaded cst16_off510Atom pl ∗
  RODataAtomLoaded cst16_off520Atom pl ∗
  RODataAtomLoaded cst16_off570Atom pl ∗
  RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_572Atom pl ∗
  RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_573Atom pl

instance instSepPersistentProtocolCodecsCoreCtx (pl : LinkPlacement) :
    SepPersistent (ProtocolCodecsCoreCtx pl) := by
  unfold ProtocolCodecsCoreCtx
  infer_instance

/-- Projects `ProtocolCodecsCoreNoTryFromCtx pl` from `ProtocolCodecsCoreCtx pl`. -/
theorem protocolCodecsCoreCtx_to_noTryFrom {pl : LinkPlacement} :
    ProtocolCodecsCoreCtx pl ⊢ ProtocolCodecsCoreNoTryFromCtx pl := by
  unfold ProtocolCodecsCoreCtx ProtocolCodecsCoreNoTryFromCtx
  sep_cancel

/-- Projects `ProtocolCodecsCoreCtx pl` from the full `ProtocolCodecsCtx pl`. -/
theorem protocolCodecsCtx_to_core {pl : LinkPlacement} :
    ProtocolCodecsCtx pl ⊢ ProtocolCodecsCoreCtx pl := by
  unfold ProtocolCodecsCtx ProtocolCodecsCoreCtx
  sep_cancel

/-- Projects `ProtocolCodecsCoreNoTryFromCtx pl` from the full `ProtocolCodecsCtx pl`. -/
theorem protocolCodecsCtx_to_coreNoTryFrom {pl : LinkPlacement} :
    ProtocolCodecsCtx pl ⊢ ProtocolCodecsCoreNoTryFromCtx pl :=
  Entails.trans protocolCodecsCtx_to_core protocolCodecsCoreCtx_to_noTryFrom

end LibsignalBinary.Proofs.Protocol.CodecsCoreCtx
