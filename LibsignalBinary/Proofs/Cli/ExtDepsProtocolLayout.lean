/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.RustStd
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Specifications.LibsignalTripleRatchetRepr
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Top
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import

/-!
# External `Protocol`, `Crypto`, & `Spqr` Symbols and Return Layouts (`Cli.ExtDepsProtocolLayout`)

Mangled symbol constants and AArch64 return-envelope memory ownership predicates (`rustc 1.98.1`,
`aarch64-unknown-linux-gnu`) for the external `libsignal-protocol`, `libsignal-core`, `spqr`, and
`libcrux-ml-kem` callees invoked by `Cli/Handshake*.lean`, `Cli/Ratchet*.lean`, and `Cli/Main*.lean`
in [LibsignalBinary](../../../README.md).

All ownership predicates are `rfl`-aligned with `Protocol.DefsLayout`, `Protocol.CoreCurve`,
`Cli.SpqrSendExtDeps`, and `Spqr.StatesRecvDefs` so whole-binary module composition requires zero bridge
conversion.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout

open Arm64
open AtomSep (
  SepProp Dfrac emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
)
open VerifiedLibraries.Common (clampScalarBytes)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.RFC7748 (x25519Ref)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.CBC (blockToBytesLE)
open CryptoGames.LibsignalSession (
  SignalProtocolError PublicKey PrivateKey IdentityKey KeyPair ChainKey
  MessageKeys MessageKeyGenerator djbType
)
open CryptoVerification.LibsignalTripleRatchetRepr (UuidParser serviceIdParse addrBytes)
open CryptoVerification.LibsignalSpqrV1 (
  Params Recv Error SpqrApiResult
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord
  RustBoxSliceOwn RustVecU8Own OptVecU8Own
  SignalProtocolErrorOwn ResultNeg2Own
  PublicKeyAt IdentityKeyAt KeyPairAt KemKeyPairOwn
  ChainKeyAt ProtocolAddressOwn SessionStructureOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  OptPreKeyIdAt CliAddressRef
)

/-! ## 1. External Mangled Symbol Constants (`Protocol`, `Crypto`, `Spqr`) -/

@[expose] def publicKeyEqSym : String :=
  "_RNvXs6_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKeyNtNtCs2kXltWtc1W_4core3cmp9PartialEq2eq"
@[expose] def publicKeyDeserializeSym : String :=
  "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey11deserialize"
@[expose] def publicKeySerializeSym : String :=
  "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serialize"
@[expose] def publicKeyVerifySigSym : String :=
  "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey16verify_signature"
@[expose] def privateKeyDerivePubBytesSym : String :=
  "_RNvMNtNtCsam87zzszM7h_14libsignal_core5curve10curve25519NtB2_10PrivateKey23derive_public_key_bytes"
@[expose] def privateKeyCalculateAgreementSym : String :=
  "_RNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreement"
@[expose] def curveKeyPairSerdeFromPubPrivSym : String :=
  "_RNvXs5_NtNtCsaH01afIOROt_18libsignal_protocol5state13signed_prekeyNtNtCsam87zzszM7h_14libsignal_core5curve7KeyPairNtB5_12KeyPairSerde23from_public_and_private"
@[expose] def kemKeyPairSerdeFromPubPrivSym : String :=
  "_RNvXs6_NtNtCsaH01afIOROt_18libsignal_protocol5state13signed_prekeyNtNtB9_3kem7KeyPairNtB5_12KeyPairSerde23from_public_and_private"
@[expose] def kemCiphertextSerializeSym : String :=
  "_RNvMsj_NtCsaH01afIOROt_18libsignal_protocol3kemNtB5_10Ciphertext9serialize"
@[expose] def identityKeyDecodeSym : String :=
  "_RNvMNtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB2_11IdentityKey6decode"
@[expose] def identityKeyIsSameAccountSym : String :=
  "_RNvMNtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB2_11IdentityKey15is_same_account"
@[expose] def preKeyRecordKeyPairSym : String :=
  "_RNvMs_NtNtCsaH01afIOROt_18libsignal_protocol5state6prekeyNtB4_12PreKeyRecord8key_pair"

@[expose] def signalMessageTryFromSym : String :=
  "_RNvXs1_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_13SignalMessageINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_from"
@[expose] def signalMessageVerifyMacSym : String :=
  "_RNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage25verify_mac_with_addresses"
@[expose] def pksmTryFromSym : String :=
  "_RNvXs5_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_19PreKeySignalMessageINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_from"
@[expose] def pksmNewSym : String :=
  "_RNvMs3_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_19PreKeySignalMessage3new"

@[expose] def sessionStateNewSym : String :=
  "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState3new"
@[expose] def sessionStateWithSenderChainSym : String :=
  "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState17with_sender_chain"
@[expose] def sessionStateWithReceiverChainSym : String :=
  "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState19with_receiver_chain"
@[expose] def sessionStateLocalIkSym : String :=
  "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState18local_identity_key"
@[expose] def sessionStateRemoteIkSym : String :=
  "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState19remote_identity_key"
@[expose] def sessionStateSetUnackPreKeyMsgSym : String :=
  "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState34set_unacknowledged_pre_key_message"
@[expose] def sessionStateSetUnackKyberIdSym : String :=
  "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState35set_unacknowledged_kyber_pre_key_id"
@[expose] def sessionStateSetKyberCtSym : String :=
  "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState20set_kyber_ciphertext"
@[expose] def sessionStateClearUnackSym : String :=
  "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState36clear_unacknowledged_pre_key_message"
@[expose] def sessionStateUnackItemsSym : String :=
  "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState36unacknowledged_pre_key_message_items"

@[expose] def sessionRecordSetSessionStateSym : String :=
  "_RNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord17set_session_state"
@[expose] def sessionRecordPromoteStateSym : String :=
  "_RNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord13promote_state"
@[expose] def sessionRecordPromoteOldSessionSym : String :=
  "_RNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord19promote_old_session"
@[expose] def sessionRecordPromoteMatchingSym : String :=
  "_RNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord24promote_matching_session"

@[expose] def handshakeKeysDeriveSym : String :=
  "_RNvMs_NtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB4_13HandshakeKeys6derive"
@[expose] def spqrChainParamsSym : String :=
  "_RNvNtCsaH01afIOROt_18libsignal_protocol7ratchet17spqr_chain_params"
@[expose] def initializeBobSessionSym : String :=
  "_RNvNtCsaH01afIOROt_18libsignal_protocol7ratchet22initialize_bob_session"
@[expose] def rootKeyCreateChainSym : String :=
  "_RNvMs2_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_7RootKey12create_chain"
@[expose] def chainKeyToPbSym : String :=
  "_RNvMs0_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtNtNtB7_7ratchet4keys8ChainKey5to_pb"
@[expose] def mkgGenerateKeysSym : String :=
  "_RNvMs_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB4_19MessageKeyGenerator13generate_keys"
@[expose] def ratchetFindRecvChainKeySym : String :=
  "_RNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState23find_receiver_chain_key"
@[expose] def ratchetConsumeMessageKeySym : String :=
  "_RNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_key"
@[expose] def otrFromSessionStateSym : String :=
  "_RNvMNtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB2_21OutgoingTripleRatchet18from_session_state"
@[expose] def otrApplyToSessionStateSym : String :=
  "_RNvMNtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB2_21OutgoingTripleRatchet22apply_to_session_state"
@[expose] def trFromSessionStateSym : String :=
  "_RNvMs_NtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB4_13TripleRatchet18from_session_state"
@[expose] def trApplyToSessionStateSym : String :=
  "_RNvMs_NtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB4_13TripleRatchet22apply_to_session_state"

@[expose] def growOneProtoChainSym : String :=
  "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainE8grow_oneBU_"
@[expose] def growOneProtoMessageKeySym : String :=
  "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5chain10MessageKeyE8grow_oneBW_"
@[expose] def growOneSpeSym : String :=
  "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorE8grow_oneBQ_"
@[expose] def allocFormatInnerSym : String :=
  "_RNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_inner"

@[expose] def kyber1024EncapsulateSym : String :=
  "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber11encapsulate"
@[expose] def x25519StaticSecretDropSym : String :=
  "_RNvXsa_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_12StaticSecretNtNtNtCs2kXltWtc1W_4core3ops4drop4Drop4drop"
@[expose] def spqrInitialStateSym : String :=
  "_RNvCs9vWyNfiRYgx_4spqr13initial_state"
@[expose] def spqrRecvSym : String :=
  "_RNvCs9vWyNfiRYgx_4spqr4recv"
@[expose] def spqrErrorFmtSym : String :=
  "_RNvXsc_Cs9vWyNfiRYgx_4spqrNtB5_5ErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmt"

/-! ## 2. Pure Decoding & Address Helpers (`rfl`-Aligned) -/

/-- Pure `IdentityKey::decode(bs)` (`rfl`-aligned with `Cli.StoresDefs.decodeIdentityKey`). -/
@[expose] def decodeIdentityKey (bs : List (BitVec 8)) :
    Except SignalProtocolError IdentityKey :=
  (PublicKey.deserialize bs).map IdentityKey.mk

/-- Pure `KeyPair::from_public_and_private` (`rfl`-aligned with `Protocol.CoreCurve.curveKeyPairDecode`). -/
@[expose] def curveKeyPairDecode (pubBs privBs : List (BitVec 8)) :
    Except SignalProtocolError KeyPair :=
  match PublicKey.deserialize pubBs with
  | .error err => .error err
  | .ok pk =>
    if h : privBs.length = 32 then
      .ok ⟨pk, ⟨⟨clampScalarBytes privBs, by simp [clampScalarBytes, h]⟩⟩⟩
    else .error (.badKeyLength privBs.length)

/-- Pure `kem::KeyPair::from_public_and_private` (`0x08 :: 1568` B and `0x08 :: 3168` B). -/
@[expose] def kemKeyPairDecode (pubBs privBs : List (BitVec 8)) :
    Except SignalProtocolError (List (BitVec 8) × List (BitVec 8)) :=
  match pubBs with
  | [] => .error .noKeyTypeIdentifier
  | tp :: pubRest =>
    if tp ≠ 8#8 then .error (.badKeyType tp)
    else if pubRest.length ≠ 1568 then .error (.badKeyLength pubBs.length)
    else
      match privBs with
      | [] => .error .noKeyTypeIdentifier
      | ts :: privRest =>
        if ts ≠ 8#8 then .error (.badKeyType ts)
        else if privRest.length ≠ 3168 then .error (.badKeyLength privBs.length)
        else .ok (pubRest, privRest)

/-- Pure `SignalMessage::serialize_addresses` (`rfl`-aligned with `SpqrSendExtDeps`). -/
@[expose] def serializeProtocolAddresses (uuidParse : UuidParser)
    (senderName : List (BitVec 8)) (senderDev : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev : BitVec 32) : Option (List (BitVec 8)) := do
  let s ← serviceIdParse uuidParse senderName
  let r ← serviceIdParse uuidParse recipientName
  return addrBytes s (senderDev.truncate 8) ++ addrBytes r (recipientDev.truncate 8)

/-! ## 3. Curve, KeyPair, & `SessionState` Result Envelopes -/

/-- `(x0, x1)` `Box<[u8]>` return (`rfl`-aligned with `Protocol.CoreCurve.BoxSliceRegsOwn`). -/
@[expose] def BoxSliceRegsOwn (block : BitVec 64 → Nat → SepProp)
    (ptrReg lenReg : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ⌜bs.length < 2 ^ 63 ∧ ptrReg ≠ 0#64 ∧ ptrReg.toNat + bs.length ≤ 2 ^ 64 ∧
    lenReg = BitVec.ofNat 64 bs.length⌝ ∗
  (if bs.length = 0 then emp else ptsTo ptrReg .full bs ∗ block ptrReg bs.length)

/-- `40`-byte `Result<PublicKey, SignalProtocolError>` (`rfl`-aligned with `Protocol.CoreCurve`). -/
@[expose] def CurvePubKeyResultOwn (sretPtr : BitVec 64) (dq : Dfrac)
    (res : Except SignalProtocolError PublicKey) : SepProp :=
  match res with
  | .ok pk =>
    ∃ₛ pad7 : List (BitVec 8),
      ⌜sretPtr.toNat + 40 ≤ 2 ^ 64 ∧ pad7.length = 7⌝ ∗
      ptsToU8 sretPtr dq 0#8 ∗ PublicKeyAt (sretPtr + 1#64) dq pk ∗ ptsTo (sretPtr + 33#64) dq pad7
  | .error .noKeyTypeIdentifier =>
    ∃ₛ pad7 tail24 : List (BitVec 8),
      ⌜sretPtr.toNat + 40 ≤ 2 ^ 64 ∧ pad7.length = 7 ∧ tail24.length = 24⌝ ∗
      ptsToU8 sretPtr dq 1#8 ∗ ptsTo (sretPtr + 1#64) dq pad7 ∗
      ptsToU64 (sretPtr + 8#64) dq 0#64 ∗ ptsTo (sretPtr + 16#64) dq tail24
  | .error (.badKeyType t) =>
    ∃ₛ pad7 tail30 : List (BitVec 8),
      ⌜sretPtr.toNat + 40 ≤ 2 ^ 64 ∧ pad7.length = 7 ∧ tail30.length = 30⌝ ∗
      ptsToU8 sretPtr dq 1#8 ∗ ptsTo (sretPtr + 1#64) dq pad7 ∗
      ptsTo (sretPtr + 8#64) dq [1#8, t] ∗ ptsTo (sretPtr + 10#64) dq tail30
  | .error (.badKeyLength n) =>
    ∃ₛ pad7 tail16 : List (BitVec 8),
      ⌜sretPtr.toNat + 40 ≤ 2 ^ 64 ∧ pad7.length = 7 ∧ tail16.length = 16⌝ ∗
      ptsToU8 sretPtr dq 1#8 ∗ ptsTo (sretPtr + 1#64) dq pad7 ∗
      ptsToU64 (sretPtr + 8#64) dq 2#64 ∗ ptsToU64 (sretPtr + 16#64) dq (BitVec.ofNat 64 n) ∗
      ptsTo (sretPtr + 24#64) dq tail16
  | .error _ => ⌜False⌝

/-- `24`-byte `Result<Box<[u8]>, CurveError>` (`rfl`-aligned with `Protocol.CoreCurve`). -/
@[expose] def CurveAgreementResultOwn (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (physAvail slotsAvail : Nat)
    (sretPtr : BitVec 64) (sk : PrivateKey) (pk : PublicKey) : SepProp :=
  let dhBytes := (x25519Ref sk.bytes pk.bytes).toList
  if dhBytes == List.replicate 32 0#8 then
    ∃ₛ pad15 : List (BitVec 8),
      ⌜sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ pad15.length = 15⌝ ∗
      ptsToU64 sretPtr .full 1#64 ∗ ptsTo (sretPtr + 8#64) .full (3#8 :: pad15) ∗
      heap physAvail slotsAvail
  else
    ⌜sretPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
    ptsToU64 sretPtr .full 0#64 ∗
    RustBoxSliceOwn block (sretPtr + 8#64) .full dhBytes ∗
    heap (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32)

/-- `72`-byte `Result<KeyPair, SignalProtocolError>` (`rfl`-aligned with `Protocol.CoreCurve`). -/
@[expose] def CurveKeyPairSerdeResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (dq : Dfrac) (res : Except SignalProtocolError KeyPair) : SepProp :=
  match res with
  | .ok kp =>
    ∃ₛ pad7 : List (BitVec 8),
      ⌜sretPtr.toNat + 72 ≤ 2 ^ 64 ∧ pad7.length = 7⌝ ∗
      ptsToU8 sretPtr dq 0#8 ∗ KeyPairAt (sretPtr + 1#64) dq kp ∗ ptsTo (sretPtr + 65#64) dq pad7
  | .error err =>
    ∃ₛ pad7 tail16 : List (BitVec 8),
      ⌜sretPtr.toNat + 72 ≤ 2 ^ 64 ∧ pad7.length = 7 ∧ tail16.length = 16⌝ ∗
      ptsToU8 sretPtr dq 1#8 ∗ ptsTo (sretPtr + 1#64) dq pad7 ∗
      SignalProtocolErrorOwn block (sretPtr + 8#64) dq err ∗ ptsTo (sretPtr + 56#64) dq tail16

/-- `48`-byte `Result<kem::KeyPair, SignalProtocolError>` (`-2` niche at `+0x00`, `KemKeyPairOwn`
`32` B at `+0x08..+0x28`, `8` B tail at `+0x28..+0x30`; `SPE` on `Err`). -/
@[expose] def KemKeyPairSerdeResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (dq : Dfrac)
    (res : Except SignalProtocolError (List (BitVec 8) × List (BitVec 8))) : SepProp :=
  ResultNeg2Own block 32 (fun p d (pub, sec) => KemKeyPairOwn block p d pub sec) sretPtr dq res

/-- `56`-byte `Result<IdentityKey, InvalidSessionError>` (`SessionState::local_identity_key`). -/
@[expose] def LocalIkResultOwn (_block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (dq : Dfrac) (res : Except SignalProtocolError IdentityKey) : SepProp :=
  match res with
  | .ok ik =>
    ∃ₛ pad23 : List (BitVec 8),
      ⌜sretPtr.toNat + 56 ≤ 2 ^ 64 ∧ pad23.length = 23⌝ ∗
      ptsToU8 sretPtr dq 0#8 ∗
      IdentityKeyAt (sretPtr + 1#64) dq ik ∗
      ptsTo (sretPtr + 0x21#64) dq pad23
  | .error _ =>
    ∃ₛ pad7 tail32 : List (BitVec 8), ∃ₛ w0 w1 : BitVec 64,
      ⌜sretPtr.toNat + 56 ≤ 2 ^ 64 ∧ pad7.length = 7 ∧ tail32.length = 32⌝ ∗
      ptsToU8 sretPtr dq 1#8 ∗
      ptsTo (sretPtr + 1#64) dq pad7 ∗
      ptsToU64 (sretPtr + 8#64) dq w0 ∗
      ptsToU64 (sretPtr + 16#64) dq w1 ∗
      ptsTo (sretPtr + 24#64) dq tail32

/-- `56`-byte `Result<Option<IdentityKey>, InvalidSessionError>` (`SessionState::remote_identity_key`). -/
@[expose] def RemoteIkResultOwn (_block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (dq : Dfrac)
    (res : Except SignalProtocolError (Option IdentityKey)) : SepProp :=
  match res with
  | .ok none =>
    ∃ₛ pad54 : List (BitVec 8),
      ⌜sretPtr.toNat + 56 ≤ 2 ^ 64 ∧ pad54.length = 54⌝ ∗
      ptsToU8 sretPtr dq 0#8 ∗
      ptsToU8 (sretPtr + 1#64) dq 0#8 ∗
      ptsTo (sretPtr + 2#64) dq pad54
  | .ok (some ik) =>
    ∃ₛ pad22 : List (BitVec 8),
      ⌜sretPtr.toNat + 56 ≤ 2 ^ 64 ∧ pad22.length = 22⌝ ∗
      ptsToU8 sretPtr dq 0#8 ∗
      ptsToU8 (sretPtr + 1#64) dq 1#8 ∗
      IdentityKeyAt (sretPtr + 2#64) dq ik ∗
      ptsTo (sretPtr + 0x22#64) dq pad22
  | .error _ =>
    ∃ₛ pad7 tail32 : List (BitVec 8), ∃ₛ w0 w1 : BitVec 64,
      ⌜sretPtr.toNat + 56 ≤ 2 ^ 64 ∧ pad7.length = 7 ∧ tail32.length = 32⌝ ∗
      ptsToU8 sretPtr dq 1#8 ∗
      ptsTo (sretPtr + 1#64) dq pad7 ∗
      ptsToU64 (sretPtr + 8#64) dq w0 ∗
      ptsToU64 (sretPtr + 16#64) dq w1 ∗
      ptsTo (sretPtr + 24#64) dq tail32

/-- `16`-byte `Result<bool, InvalidSessionError>` (`SessionRecord::promote_matching_session`). -/
@[expose] def PromoteMatchingResultOwn (sretPtr : BitVec 64) (res : Option Bool) : SepProp :=
  match res with
  | some b =>
    ∃ₛ pad7 : List (BitVec 8),
      ⌜sretPtr.toNat + 16 ≤ 2 ^ 64 ∧ pad7.length = 7⌝ ∗
      ptsToU64 sretPtr .full 0#64 ∗
      ptsToU8 (sretPtr + 8#64) .full (if b then 1#8 else 0#8) ∗
      ptsTo (sretPtr + 9#64) .full pad7
  | none =>
    ∃ₛ sPtr : BitVec 64, ∃ₛ sBs : List (BitVec 8),
      ⌜sretPtr.toNat + 16 ≤ 2 ^ 64 ∧ sPtr ≠ 0#64 ∧ sBs.length < 2 ^ 63 ∧
        sPtr.toNat + sBs.length ≤ 2 ^ 64⌝ ∗
      ptsToU64 sretPtr .full sPtr ∗
      ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 sBs.length) ∗
      ptsTo sPtr .discarded sBs

/-- Borrowed `UnacknowledgedPreKeyMessageItems<'a>` payload (`88 = 0x58` B, `align 8`). -/
structure UnackItemsVal where
  preKeyId : Option (BitVec 32)
  kyberPreKeyId : Option (BitVec 32)
  tvSec : BitVec 64
  tvNsec : BitVec 32
  baseKey : PublicKey
  kyberCtSlice : Option (BitVec 64 × List (BitVec 8))
  signedPreKeyId : BitVec 32

/-- `88 = 0x58`-byte `Result<Option<UnacknowledgedPreKeyMessageItems<'a>>, InvalidSessionError>`:
- `Ok(Some it)`: `pre_key_id @ +0x00`, `kyber_pre_key_id @ +0x08`, `timestamp @ +0x10..+0x20`,
  `base_key @ +0x20..+0x40`, `kyber_ciphertext: Option<&[u8]> @ +0x40..+0x50`, `spk_id @ +0x50`;
- `Ok(None)`: `2#32` at `+0x00` + `84` B tail;
- `Err(InvalidSessionError(s))`: `0xffff_ffff#32` (`-1`) at `+0x00`, `&'static str` at `+0x08..+0x18`,
  and `64` B tail at `+0x18..+0x58`. -/
@[expose] def UnackItemsResultOwn (sretPtr : BitVec 64)
    (res : Option (Option UnackItemsVal)) : SepProp :=
  match res with
  | some (some it) =>
    ∃ₛ padTs4 padEnd4 : List (BitVec 8),
      ⌜sretPtr.toNat + 0x58 ≤ 2 ^ 64 ∧ padTs4.length = 4 ∧ padEnd4.length = 4⌝ ∗
      OptPreKeyIdAt sretPtr .full it.preKeyId ∗
      OptPreKeyIdAt (sretPtr + 8#64) .full it.kyberPreKeyId ∗
      ptsToU64 (sretPtr + 0x10#64) .full it.tvSec ∗
      ptsToU32 (sretPtr + 0x18#64) .full it.tvNsec ∗
      ptsTo (sretPtr + 0x1c#64) .full padTs4 ∗
      PublicKeyAt (sretPtr + 0x20#64) .full it.baseKey ∗
      (match it.kyberCtSlice with
       | none =>
         ∃ₛ tail8 : List (BitVec 8),
           ⌜tail8.length = 8⌝ ∗
           ptsToU64 (sretPtr + 0x40#64) .full 0#64 ∗
           ptsTo (sretPtr + 0x48#64) .full tail8
       | some (ctPtr, ctBs) =>
         ⌜ctPtr ≠ 0#64 ∧ ctBs.length < 2 ^ 63 ∧ ctPtr.toNat + ctBs.length ≤ 2 ^ 64⌝ ∗
         ptsToU64 (sretPtr + 0x40#64) .full ctPtr ∗
         ptsToU64 (sretPtr + 0x48#64) .full (BitVec.ofNat 64 ctBs.length)) ∗
      ptsToU32 (sretPtr + 0x50#64) .full it.signedPreKeyId ∗
      ptsTo (sretPtr + 0x54#64) .full padEnd4
  | some none =>
    ∃ₛ tail84 : List (BitVec 8),
      ⌜sretPtr.toNat + 0x58 ≤ 2 ^ 64 ∧ tail84.length = 84⌝ ∗
      ptsToU32 sretPtr .full 2#32 ∗
      ptsTo (sretPtr + 4#64) .full tail84
  | none =>
    ∃ₛ pad4 tail64 : List (BitVec 8), ∃ₛ sPtr : BitVec 64, ∃ₛ sBs : List (BitVec 8),
      ⌜sretPtr.toNat + 0x58 ≤ 2 ^ 64 ∧ pad4.length = 4 ∧ tail64.length = 64 ∧
        sPtr ≠ 0#64 ∧ sBs.length < 2 ^ 63 ∧ sPtr.toNat + sBs.length ≤ 2 ^ 64⌝ ∗
      ptsToU32 sretPtr .full 0xffffffff#32 ∗
      ptsTo (sretPtr + 4#64) .full pad4 ∗
      ptsToU64 (sretPtr + 8#64) .full sPtr ∗
      ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 sBs.length) ∗
      ptsTo (sretPtr + 24#64) .full tail64 ∗
      ptsTo sPtr .discarded sBs

/-! ## 4. Double/Triple Ratchet & `spqr` Result Envelopes -/

/-- `40 = 0x28`-byte `Result<Option<ChainKey>, InvalidSessionError>`
(`RatchetState::find_receiver_chain_key`):
- `Ok(None)`: `0#32` at `+0x00` + `36` B tail;
- `Ok(Some ck)`: `1#32` at `+0x00` + `ChainKeyAt (sretPtr + 4)` (`36` B);
- `Err(InvalidSessionError(s))`: `2#32` at `+0x00`, `4` B pad, `&'static str` at `+0x08..+0x18`,
  and `16` B tail at `+0x18..+0x28`. -/
@[expose] def FindRecvChainKeyResultOwn (sretPtr : BitVec 64)
    (res : Option (Option ChainKey)) : SepProp :=
  match res with
  | some none =>
    ∃ₛ tail36 : List (BitVec 8),
      ⌜sretPtr.toNat + 40 ≤ 2 ^ 64 ∧ tail36.length = 36⌝ ∗
      ptsToU32 sretPtr .full 0#32 ∗
      ptsTo (sretPtr + 4#64) .full tail36
  | some (some ck) =>
    ⌜sretPtr.toNat + 40 ≤ 2 ^ 64⌝ ∗
    ptsToU32 sretPtr .full 1#32 ∗
    ChainKeyAt (sretPtr + 4#64) .full ck
  | none =>
    ∃ₛ pad4 tail16 : List (BitVec 8), ∃ₛ sPtr : BitVec 64, ∃ₛ sBs : List (BitVec 8),
      ⌜sretPtr.toNat + 40 ≤ 2 ^ 64 ∧ pad4.length = 4 ∧ tail16.length = 16 ∧
        sPtr ≠ 0#64 ∧ sBs.length < 2 ^ 63 ∧ sPtr.toNat + sBs.length ≤ 2 ^ 64⌝ ∗
      ptsToU32 sretPtr .full 2#32 ∗
      ptsTo (sretPtr + 4#64) .full pad4 ∗
      ptsToU64 (sretPtr + 8#64) .full sPtr ∗
      ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 sBs.length) ∗
      ptsTo (sretPtr + 24#64) .full tail16 ∗
      ptsTo sPtr .discarded sBs

/-- `84 = 0x54`-byte `MessageKeys` (`rfl`-aligned with `SpqrSendExtDeps.MessageKeysAt`). -/
@[expose] def MessageKeysAt (ptr : BitVec 64) (dq : Dfrac) (mk : MessageKeys) : SepProp :=
  ⌜ptr.toNat + 0x54 ≤ 2 ^ 64⌝ ∗
  ptsTo ptr dq (keyToBytes32 mk.cipherKey) ∗
  ptsTo (ptr + 0x20#64) dq (keyToBytes32 mk.macKey) ∗
  ptsTo (ptr + 0x40#64) dq (blockToBytesLE mk.iv) ∗
  ptsToU32 (ptr + 0x50#64) dq mk.counter

/-- Runtime variants of `MessageKeyGenerator` (`Keys(MessageKeys)` vs `Seed((Vec<u8>, u32))`). -/
inductive MessageKeyGenVal where
  | keys (mk : MessageKeys)
  | seed (g : MessageKeyGenerator)

/-- `88 = 0x58`-byte `MessageKeyGenerator` (`tag = 0` for `Keys`, `tag = 1` for `Seed`, where the
`Seed` branch is `rfl`-identical to `SpqrSendExtDeps.MessageKeyGeneratorOwn`). -/
@[expose] def MessageKeyGenValOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (v : MessageKeyGenVal) : SepProp :=
  match v with
  | .keys mk =>
    ⌜ptr.toNat % 8 = 0 ∧ ptr.toNat + 0x58 ≤ 2 ^ 64⌝ ∗
    ptsToU32 ptr dq 0#32 ∗
    MessageKeysAt (ptr + 4#64) dq mk
  | .seed g =>
    ∃ₛ pad4 tail52 : List (BitVec 8),
      ⌜ptr.toNat % 8 = 0 ∧ ptr.toNat + 0x58 ≤ 2 ^ 64 ∧
        pad4.length = 4 ∧ tail52.length = 52⌝ ∗
      ptsToU32 ptr dq 1#32 ∗
      ptsTo (ptr + 4#64) dq pad4 ∗
      RustVecU8Own block (ptr + 8#64) dq g.seed ∗
      ptsToU32 (ptr + 0x20#64) dq g.counter ∗
      ptsTo (ptr + 0x24#64) dq tail52

/-- `88 = 0x58`-byte `Result<MessageKeyGenerator, SignalProtocolError>`
(`RatchetState::consume_message_key`): `Ok` has tag `0` or `1`; `Err` has `2#32` at `+0x00`,
`4` B pad, `SPE` at `+0x08..+0x38`, and `32` B tail at `+0x38..+0x58`. -/
@[expose] def ConsumeMessageKeyResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (dq : Dfrac)
    (res : Except SignalProtocolError MessageKeyGenVal) : SepProp :=
  match res with
  | .ok v => MessageKeyGenValOwn block sretPtr dq v
  | .error err =>
    ∃ₛ pad4 tail32 : List (BitVec 8),
      ⌜sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x58 ≤ 2 ^ 64 ∧
        pad4.length = 4 ∧ tail32.length = 32⌝ ∗
      ptsToU32 sretPtr dq 2#32 ∗
      ptsTo (sretPtr + 4#64) dq pad4 ∗
      SignalProtocolErrorOwn block (sretPtr + 8#64) dq err ∗
      ptsTo (sretPtr + 0x38#64) dq tail32

/-- `72 = 0x48`-byte `Result<(RootKey, ChainKey), SignalProtocolError>` (`RootKey::create_chain`):
`Ok(rk, ck)` has `0#32` at `+0x00`, `rk` (`32` B) at `+0x04..+0x24`, and `ChainKeyAt (ptr + 0x24)`
(`36` B); `Err(err)` has `1#32` at `+0x00`, `4` B pad, `SPE` at `+0x08..+0x38`, and `16` B tail. -/
@[expose] def CreateChainResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (dq : Dfrac)
    (res : Except SignalProtocolError (List (BitVec 8) × ChainKey)) : SepProp :=
  match res with
  | .ok (rk, ck) =>
    ⌜sretPtr.toNat + 0x48 ≤ 2 ^ 64 ∧ rk.length = 32⌝ ∗
    ptsToU32 sretPtr dq 0#32 ∗
    ptsTo (sretPtr + 4#64) dq rk ∗
    ChainKeyAt (sretPtr + 0x24#64) dq ck
  | .error err =>
    ∃ₛ pad4 tail16 : List (BitVec 8),
      ⌜sretPtr.toNat + 0x48 ≤ 2 ^ 64 ∧ pad4.length = 4 ∧ tail16.length = 16⌝ ∗
      ptsToU32 sretPtr dq 1#32 ∗
      ptsTo (sretPtr + 4#64) dq pad4 ∗
      SignalProtocolErrorOwn block (sretPtr + 8#64) dq err ∗
      ptsTo (sretPtr + 0x38#64) dq tail16

/-- `344 = 0x158`-byte `Result<SessionState, SignalProtocolError>` (`initialize_bob_session`):
`Ok(sd)` is `SessionStructureOwn`; `Err(err)` stores `-1` at `+0x00`, `SPE` at `+0x08..+0x38`,
and `288` B tail at `+0x38..+0x158`. -/
@[expose] def SessionStructureResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (dq : Dfrac)
    (res : Except SignalProtocolError LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoSessionData) :
    SepProp :=
  match res with
  | .ok sd => SessionStructureOwn block sretPtr dq sd
  | .error err =>
    ∃ₛ tail288 : List (BitVec 8),
      ⌜sretPtr.toNat + 344 ≤ 2 ^ 64 ∧ tail288.length = 288⌝ ∗
      ptsToU64 sretPtr dq vecNoneNicheWord ∗
      SignalProtocolErrorOwn block (sretPtr + 8#64) dq err ∗
      ptsTo (sretPtr + 0x38#64) dq tail288

/-- Canonical `addrOwn` instantiation (`rfl`-aligned with `SpqrSendExtDeps.OtrAddressesOwn`). -/
@[expose] def OtrAddressesOwn (block : BitVec 64 → Nat → SepProp) (uuidParse : UuidParser)
    (localAddrOptPtr remoteAddrPtr : BitVec 64)
    (serializedAddrs : Option (List (BitVec 8))) : SepProp :=
  if localAddrOptPtr = 0#64 then
    ⌜serializedAddrs = none⌝
  else
    ∃ₛ dqL dqR : Dfrac, ∃ₛ lName rName : List (BitVec 8), ∃ₛ lDev rDev : BitVec 32,
      ⌜serializedAddrs = serializeProtocolAddresses uuidParse lName lDev rName rDev⌝ ∗
      ProtocolAddressOwn block localAddrOptPtr dqL lName lDev ∗
      ProtocolAddressOwn block remoteAddrPtr dqR rName rDev

/-- Variant discriminant byte (`0..15`) of `spqr::Error` (`rfl`-aligned with `Spqr.Defs.spqrErrorTag`). -/
@[expose] def spqrErrorTag : Error → BitVec 8
  | .stateDecode => 0#8
  | .notImplemented => 1#8
  | .msgDecode => 2#8
  | .macVerifyFailed => 3#8
  | .epochOutOfRange _ => 4#8
  | .encodingDecoding => 5#8
  | .serialization => 6#8
  | .versionMismatch => 7#8
  | .minimumVersion => 8#8
  | .keyJump _ _ => 9#8
  | .keyTrimmed _ => 10#8
  | .keyAlreadyRequested _ => 11#8
  | .erroneousDataReceived => 12#8
  | .sendKeyEpochDecreased _ _ => 13#8
  | .invalidParams _ => 14#8
  | .chainNotAvailable => 15#8

/-- Payload predicate on `24`-byte `spqr::Error` (`rfl`-aligned with `Spqr.Defs.SpqrErrorBytesMatch`). -/
@[expose] def SpqrErrorBytesMatch (bs : List (BitVec 8)) (err : Error) : Prop :=
  bs.length = 24 ∧ bs[0]? = some (spqrErrorTag err) ∧
  match err with
  | .epochOutOfRange ep => bs.extract 8 16 = leBytes64 ep
  | .keyJump ctr atIdx =>
    bs.extract 4 8 = leBytes32 ctr ∧ bs.extract 8 12 = leBytes32 atIdx
  | .keyTrimmed atIdx => bs.extract 4 8 = leBytes32 atIdx
  | .keyAlreadyRequested atIdx => bs.extract 4 8 = leBytes32 atIdx
  | .sendKeyEpochDecreased sendEp ep =>
    bs.extract 8 16 = leBytes64 sendEp ∧ bs.extract 16 24 = leBytes64 ep
  | .encodingDecoding => ∃ sub : BitVec 8, sub.toNat ≤ 3 ∧ bs[1]? = some sub
  | .serialization => ∃ sub : BitVec 8, sub.toNat ≤ 1 ∧ bs[1]? = some sub
  | _ => True

/-- `24`-byte `spqr::Error` (`rfl`-aligned with `Spqr.Defs.SpqrErrorOwn`). -/
@[expose] def SpqrErrorOwn (ptr : BitVec 64) (dq : Dfrac) (err : Error) : SepProp :=
  ∃ₛ bs : List (BitVec 8),
    ⌜ptr.toNat + 0x18 ≤ 2 ^ 64 ∧ SpqrErrorBytesMatch bs err⌝ ∗
    ptsTo ptr dq bs ∗
    match err with
    | .invalidParams msg =>
      ∃ₛ sPtr : BitVec 64,
        let msgBytes := msg.toUTF8.data.toList.map fun b => BitVec.ofNat 8 b.toNat
        ⌜bs.extract 8 16 = leBytes64 sPtr ∧
          bs.extract 16 24 = leBytes64 (BitVec.ofNat 64 msgBytes.length) ∧
          sPtr.toNat + msgBytes.length ≤ 2 ^ 64⌝ ∗
        ptsTo sPtr .discarded msgBytes
    | _ => emp

/-- `40`-byte `spqr::Params<'a>` (`rfl`-aligned with `Spqr.Defs.ParamsOwn`). -/
@[expose] def SpqrParamsOwn (ptr authKeyPtr : BitVec 64) (dqParams dqKey : Dfrac)
    (p : Params) : SepProp :=
  ∃ₛ pad : List (BitVec 8),
    ⌜ptr.toNat + 0x28 ≤ 2 ^ 64 ∧ pad.length = 4 ∧
      authKeyPtr ≠ 0#64 ∧ p.authKey.length < 2 ^ 63 ∧
      authKeyPtr.toNat + p.authKey.length ≤ 2 ^ 64⌝ ∗
    ptsToU64 ptr dqParams authKeyPtr ∗
    ptsToU64 (ptr + 8#64) dqParams (BitVec.ofNat 64 p.authKey.length) ∗
    ptsToU32 (ptr + 0x10#64) dqParams p.chainParams.maxJump ∗
    ptsToU32 (ptr + 0x14#64) dqParams p.chainParams.maxOooKeys ∗
    ptsToU32 (ptr + 0x18#64) dqParams p.direction.toI32 ∗
    ptsToU32 (ptr + 0x1c#64) dqParams p.version.toI32 ∗
    ptsToU32 (ptr + 0x20#64) dqParams p.minVersion.toI32 ∗
    ptsTo (ptr + 0x24#64) dqParams pad ∗
    ptsTo authKeyPtr dqKey p.authKey

/-- `32`-byte `Result<Vec<u8>, spqr::Error>` (`rfl`-aligned with `Spqr.Defs.ByteVecResultOwn`). -/
@[expose] def SpqrByteVecResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (dq : Dfrac) (res : Except Error (List (BitVec 8))) : SepProp :=
  match res with
  | .ok bs =>
    ⌜sretPtr.toNat + 0x20 ≤ 2 ^ 64⌝ ∗
    ptsToU64 sretPtr dq 0#64 ∗
    RustVecU8Own block (sretPtr + 8#64) dq bs
  | .error err =>
    ⌜sretPtr.toNat + 0x20 ≤ 2 ^ 64⌝ ∗
    ptsToU64 sretPtr dq 1#64 ∗
    SpqrErrorOwn (sretPtr + 8#64) dq err

/-- `48`-byte `Result<spqr::Recv, spqr::Error>` (`rfl`-aligned with `Spqr.StatesRecvDefs.RecvResultOwn`). -/
@[expose] def SpqrRecvResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (dq : Dfrac) (res : SpqrApiResult Recv) : SepProp :=
  match res with
  | .ok r =>
    ⌜sretPtr.toNat + 0x30 ≤ 2 ^ 64⌝ ∗
    RustVecU8Own block sretPtr dq r.state ∗
    OptVecU8Own block (sretPtr + 0x18#64) dq r.key
  | .error (.err err) =>
    ∃ₛ tail : List (BitVec 8),
      ⌜sretPtr.toNat + 0x30 ≤ 2 ^ 64 ∧ tail.length = 16⌝ ∗
      ptsToU64 sretPtr dq vecNoneNicheWord ∗
      SpqrErrorOwn (sretPtr + 8#64) dq err ∗
      ptsTo (sretPtr + 0x20#64) dq tail
  | .error (.panic _) => ⌜False⌝

end LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
