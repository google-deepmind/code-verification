/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSessionApi
public import LibsignalBinary.Specifications.LibsignalE2E.PqxdhCorrectModel
public import LibsignalBinary.Specifications.LibsignalSignalMessage

/-!
# Total Parse Specification for `PreKeySignalMessage::try_from`

**Trusted: definitions used by the statement.** Read with `PqDir.lean`, `CliBinaryPq.lean`, and
`Computational/Specifications/Game/BinaryHarnessNative/WireRouting.lean` (see
`Computational/docs/TRUSTED_BASE.md`).

Defines `pksmParse b`, the pure functional specification of
`<PreKeySignalMessage as TryFrom<&[u8]>>::try_from(b)` on every input byte list `b`, together with
the version-4 / 1568-byte-Kyber extractor `pkToE?`.
-/

@[expose] public section

set_option autoImplicit false

namespace CryptoVerification.SignalSession

open CryptoGames CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification.E2E (PreKeyMessageFields)
open CryptoVerification.LibsignalProtoCodec

/-! ## `prost` decoder for `proto::wire::PreKeySignalMessage` -/

/-- `PreKeySignalMessage::default()`: every field `None`. -/
def emptyProto : ProtoPreKeySignalMessage :=
  { registrationId := none, preKeyId := none, signedPreKeyId := none, kyberPreKeyId := none,
    kyberCiphertext := none, baseKey := none, identityKey := none, message := none }

/-- `PreKeySignalMessage::merge_field(tag, wire_type, buf, ctx)` (prost-derive, `proto/wire.proto:19-28`):
the updated message and the rest of the input. Unknown tags are skipped. -/
def mergeProtoField (m : ProtoPreKeySignalMessage) (tag : ℕ) (wt : WireType)
    (bs : List (BitVec 8)) : Option (ProtoPreKeySignalMessage × List (BitVec 8)) :=
  match tag with
  | 1 => (mergeUint32 wt bs).map fun (v, r) => ({ m with preKeyId := some v }, r)
  | 2 => (mergeBytes wt bs).map fun (v, r) => ({ m with baseKey := some v }, r)
  | 3 => (mergeBytes wt bs).map fun (v, r) => ({ m with identityKey := some v }, r)
  | 4 => (mergeBytes wt bs).map fun (v, r) => ({ m with message := some v }, r)
  | 5 => (mergeUint32 wt bs).map fun (v, r) => ({ m with registrationId := some v }, r)
  | 6 => (mergeUint32 wt bs).map fun (v, r) => ({ m with signedPreKeyId := some v }, r)
  | 7 => (mergeUint32 wt bs).map fun (v, r) => ({ m with kyberPreKeyId := some v }, r)
  | 8 => (mergeBytes wt bs).map fun (v, r) => ({ m with kyberCiphertext := some v }, r)
  | _ => (skipField (2 * bs.length + 2) recursionLimit tag wt bs).map fun r => (m, r)

/-- The `while buf.has_remaining()` loop of `Message::merge`, as `LibsignalProtoCodec.decodeLoop`. -/
def decodeProtoLoop :
    ℕ → ProtoPreKeySignalMessage → List (BitVec 8) → Option ProtoPreKeySignalMessage
  | _, m, [] => some m
  | 0, _, _ :: _ => none
  | fuel + 1, m, bs@(_ :: _) =>
    match decodeKey bs with
    | none => none
    | some ((tag, wt), rest) =>
      match mergeProtoField m tag wt rest with
      | none => none
      | some (m', rest') => decodeProtoLoop fuel m' rest'

/-- `<proto::wire::PreKeySignalMessage as Message>::decode(&[u8])`; `none` = `Err`. -/
def decodeProto (bs : List (BitVec 8)) : Option ProtoPreKeySignalMessage :=
  decodeProtoLoop bs.length emptyProto bs

/-! ## `try_from` and typed PQXDH field extraction -/

/-- The Kyber fields are acceptable: both present, or both absent at version
`PRE_KYBER_MESSAGE_VERSION` or below. -/
def kyberOk (ver : BitVec 8) (m : ProtoPreKeySignalMessage) : Bool :=
  (m.kyberPreKeyId.isSome && m.kyberCiphertext.isSome) ||
    (m.kyberPreKeyId.isNone && m.kyberCiphertext.isNone && decide (ver ≤ preKyberVersion))

/-- `kyber_payload`: `Some` iff both the Kyber id and the ciphertext are present. -/
def kyberPayloadOf : Option (BitVec 32) → Option (List (BitVec 8)) → Option KyberPayload
  | some k, some ct => some { preKeyId := k, ciphertext := ct }
  | _, _ => none

/-- Functional specification of `<PreKeySignalMessage as TryFrom<&[u8]>>::try_from(b)`
on every input byte slice (`some m` for `Ok(m)`, `none` for `Err(_)`). -/
def pksmParse : List (BitVec 8) → Option PreKeySignalMessage
  | [] => none
  | vb :: body =>
    let ver := vb >>> 4
    if ver < preKyberVersion ∨ currentVersion < ver then none else
    match decodeProto body with
    | none => none
    | some m =>
      match m.baseKey, m.identityKey, m.message, m.signedPreKeyId with
      | some bk, some ik, some msg, some sid =>
        if kyberOk ver m then
          match PublicKey.deserialize bk, PublicKey.deserialize ik,
              SignalMessage.tryFrom protoSignalCodec msg with
          | .ok baseKey, .ok idKey, .ok inner =>
            some { messageVersion := ver
                   registrationId := m.registrationId.getD 0#32
                   preKeyId := m.preKeyId
                   signedPreKeyId := sid
                   kyberPayload := kyberPayloadOf m.kyberPreKeyId m.kyberCiphertext
                   baseKey := baseKey
                   identityKey := ⟨idKey⟩
                   message := inner
                   serialized := vb :: body }
          | _, _, _ => none
        else none
      | _, _, _, _ => none

/-- Strips leading tag byte `tag` and packages the remaining `n` bytes as a vector, or `none` on
mismatch. -/
def pkVecTag? (tag : BitVec 8) (n : Nat) (l : List (BitVec 8)) :
    Option (List.Vector (BitVec 8) n) :=
  match l with
  | t :: rest => if h : t = tag ∧ rest.length = n then some ⟨rest, h.2⟩ else none
  | [] => none

/-- Extracts `PreKeyMessageFields` from a version-4 `PreKeySignalMessage` carrying a 1568-byte
`0x08`-prefixed Kyber ciphertext. -/
def pkToE? (pm : PreKeySignalMessage) : Option PreKeyMessageFields :=
  if pm.messageVersion ≠ 4#8 then none
  else
    match pm.kyberPayload with
    | none => none
    | some kp =>
      match pkVecTag? 8#8 1568 kp.ciphertext with
      | none => none
      | some ct =>
        some { regId := pm.registrationId, opkId := pm.preKeyId, spkId := pm.signedPreKeyId,
               kpkId := kp.preKeyId, kyberCt := ct, baseKey := pm.baseKey.bytes,
               idPub := pm.identityKey.publicKey.bytes, inner := pm.message.serialized }

end CryptoVerification.SignalSession
