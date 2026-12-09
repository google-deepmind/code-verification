/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto.Wire

/-!
# SPQR V1: Chain, Polynomial, Message, and Authenticator Protobuf Codecs

**Trusted in part.** Part 3 of `LibsignalSpqrV1/Proto.lean`: per-message `mergeField`/`encodeRaw`/`decode`/`encode` codecs for `Polynomial*`, `Chain*`, `VersionNegotiation*`, `ProtoChunk`, `V1Msg`, and `ProtoAuthenticator`.
-/

@[expose] public section

namespace CryptoVerification.LibsignalSpqrV1

/-! ## 3. Per-message `mergeField`, `decode`, `encodeRaw`, `encodedLen`, `encode` -/

namespace PolynomialEncoder
open Proto in
def mergeField (m : PolynomialEncoder) (tag : BitVec 32) (wt : WireType) (bs : Bytes) (depth : Nat) :
    Except DecodeErr (PolynomialEncoder × Bytes) := do
  if tag == 1#32 then let (v, bs') ← mergeUint32 wt bs; .ok ({ m with idx := v }, bs')
  else if tag == 2#32 then let (v, bs') ← mergeRepeatedBytes wt m.pts bs; .ok ({ m with pts := v }, bs')
  else if tag == 3#32 then let (v, bs') ← mergeRepeatedBytes wt m.polys bs; .ok ({ m with polys := v }, bs')
  else let bs' ← skipField wt tag bs depth; .ok (m, bs')
def merge (m : PolynomialEncoder) (bs : Bytes) : Except DecodeErr PolynomialEncoder := Proto.mergeTopLevelMessage mergeField m bs
def decode (bs : Bytes) : Except DecodeErr PolynomialEncoder := Proto.decodeTopLevelMessage mergeField bs
def encodeRaw (m : PolynomialEncoder) : Bytes :=
  Proto.encodeUint32Field 1#32 m.idx ++ Proto.encodeRepeatedBytes 2#32 m.pts ++ Proto.encodeRepeatedBytes 3#32 m.polys
def encodedLen (m : PolynomialEncoder) : Nat := (encodeRaw m).length
def encode (m : PolynomialEncoder) : Bytes := encodeRaw m
end PolynomialEncoder

namespace PolynomialDecoder
open Proto in
def mergeField (m : PolynomialDecoder) (tag : BitVec 32) (wt : WireType) (bs : Bytes) (depth : Nat) :
    Except DecodeErr (PolynomialDecoder × Bytes) := do
  if tag == 1#32 then let (v, bs') ← mergeUint32 wt bs; .ok ({ m with ptsNeeded := v }, bs')
  else if tag == 2#32 then let (v, bs') ← mergeUint32 wt bs; .ok ({ m with polys := v }, bs')
  else if tag == 3#32 then let (v, bs') ← mergeRepeatedBytes wt m.pts bs; .ok ({ m with pts := v }, bs')
  else if tag == 4#32 then let (v, bs') ← mergeBool wt bs; .ok ({ m with isComplete := v }, bs')
  else let bs' ← skipField wt tag bs depth; .ok (m, bs')
def merge (m : PolynomialDecoder) (bs : Bytes) : Except DecodeErr PolynomialDecoder := Proto.mergeTopLevelMessage mergeField m bs
def decode (bs : Bytes) : Except DecodeErr PolynomialDecoder := Proto.decodeTopLevelMessage mergeField bs
def encodeRaw (m : PolynomialDecoder) : Bytes :=
  Proto.encodeUint32Field 1#32 m.ptsNeeded ++ Proto.encodeUint32Field 2#32 m.polys ++
  Proto.encodeRepeatedBytes 3#32 m.pts ++ Proto.encodeBoolField 4#32 m.isComplete
def encodedLen (m : PolynomialDecoder) : Nat := (encodeRaw m).length
def encode (m : PolynomialDecoder) : Bytes := encodeRaw m
end PolynomialDecoder

namespace ChainParamsPB
open Proto in
def mergeField (m : ChainParamsPB) (tag : BitVec 32) (wt : WireType) (bs : Bytes) (depth : Nat) :
    Except DecodeErr (ChainParamsPB × Bytes) := do
  if tag == 1#32 then let (v, bs') ← mergeUint32 wt bs; .ok ({ m with maxJump := v }, bs')
  else if tag == 2#32 then let (v, bs') ← mergeUint32 wt bs; .ok ({ m with maxOooKeys := v }, bs')
  else let bs' ← skipField wt tag bs depth; .ok (m, bs')
def merge (m : ChainParamsPB) (bs : Bytes) : Except DecodeErr ChainParamsPB := Proto.mergeTopLevelMessage mergeField m bs
def decode (bs : Bytes) : Except DecodeErr ChainParamsPB := Proto.decodeTopLevelMessage mergeField bs
def encodeRaw (m : ChainParamsPB) : Bytes := Proto.encodeUint32Field 1#32 m.maxJump ++ Proto.encodeUint32Field 2#32 m.maxOooKeys
def encodedLen (m : ChainParamsPB) : Nat := (encodeRaw m).length
def encode (m : ChainParamsPB) : Bytes := encodeRaw m
end ChainParamsPB

namespace ProtoChainParams
abbrev mergeField := ChainParamsPB.mergeField
abbrev merge := ChainParamsPB.merge
abbrev decode := ChainParamsPB.decode
abbrev encodeRaw := ChainParamsPB.encodeRaw
abbrev encodedLen := ChainParamsPB.encodedLen
abbrev encode := ChainParamsPB.encode
end ProtoChainParams

namespace EpochDirectionPB
open Proto in
def mergeField (m : EpochDirectionPB) (tag : BitVec 32) (wt : WireType) (bs : Bytes) (depth : Nat) :
    Except DecodeErr (EpochDirectionPB × Bytes) := do
  if tag == 1#32 then let (v, bs') ← mergeUint32 wt bs; .ok ({ m with ctr := v }, bs')
  else if tag == 2#32 then let (v, bs') ← mergeBytes wt bs; .ok ({ m with next := v }, bs')
  else if tag == 3#32 then let (v, bs') ← mergeBytes wt bs; .ok ({ m with prev := v }, bs')
  else let bs' ← skipField wt tag bs depth; .ok (m, bs')
def merge (m : EpochDirectionPB) (bs : Bytes) : Except DecodeErr EpochDirectionPB := Proto.mergeTopLevelMessage mergeField m bs
def decode (bs : Bytes) : Except DecodeErr EpochDirectionPB := Proto.decodeTopLevelMessage mergeField bs
def encodeRaw (m : EpochDirectionPB) : Bytes :=
  Proto.encodeUint32Field 1#32 m.ctr ++ Proto.encodeBytesField 2#32 m.next ++ Proto.encodeBytesField 3#32 m.prev
def encodedLen (m : EpochDirectionPB) : Nat := (encodeRaw m).length
def encode (m : EpochDirectionPB) : Bytes := encodeRaw m
end EpochDirectionPB

namespace ProtoEpochDirection
abbrev mergeField := EpochDirectionPB.mergeField
abbrev merge := EpochDirectionPB.merge
abbrev decode := EpochDirectionPB.decode
abbrev encodeRaw := EpochDirectionPB.encodeRaw
abbrev encodedLen := EpochDirectionPB.encodedLen
abbrev encode := EpochDirectionPB.encode
end ProtoEpochDirection

namespace ChainEpochPB
open Proto in
def mergeField (m : ChainEpochPB) (tag : BitVec 32) (wt : WireType) (bs : Bytes) (depth : Nat) :
    Except DecodeErr (ChainEpochPB × Bytes) := do
  if tag == 1#32 then let (v, bs') ← mergeOptMessage EpochDirectionPB.mergeField wt m.send bs depth; .ok ({ m with send := v }, bs')
  else if tag == 2#32 then let (v, bs') ← mergeOptMessage EpochDirectionPB.mergeField wt m.recv bs depth; .ok ({ m with recv := v }, bs')
  else let bs' ← skipField wt tag bs depth; .ok (m, bs')
def merge (m : ChainEpochPB) (bs : Bytes) : Except DecodeErr ChainEpochPB := Proto.mergeTopLevelMessage mergeField m bs
def decode (bs : Bytes) : Except DecodeErr ChainEpochPB := Proto.decodeTopLevelMessage mergeField bs
def encodeRaw (m : ChainEpochPB) : Bytes :=
  Proto.encodeOptMessage EpochDirectionPB.encodeRaw 1#32 m.send ++ Proto.encodeOptMessage EpochDirectionPB.encodeRaw 2#32 m.recv
def encodedLen (m : ChainEpochPB) : Nat := (encodeRaw m).length
def encode (m : ChainEpochPB) : Bytes := encodeRaw m
end ChainEpochPB

namespace ProtoChainEpoch
abbrev mergeField := ChainEpochPB.mergeField
abbrev merge := ChainEpochPB.merge
abbrev decode := ChainEpochPB.decode
abbrev encodeRaw := ChainEpochPB.encodeRaw
abbrev encodedLen := ChainEpochPB.encodedLen
abbrev encode := ChainEpochPB.encode
end ProtoChainEpoch

namespace ChainPB
open Proto in
def mergeField (m : ChainPB) (tag : BitVec 32) (wt : WireType) (bs : Bytes) (depth : Nat) :
    Except DecodeErr (ChainPB × Bytes) := do
  if tag == 1#32 then let (v, bs') ← mergeInt32 wt bs; .ok ({ m with direction := v }, bs')
  else if tag == 2#32 then let (v, bs') ← mergeUint64 wt bs; .ok ({ m with currentEpoch := v }, bs')
  else if tag == 3#32 then let (v, bs') ← mergeRepeatedMessage ChainEpochPB.mergeField wt m.links bs depth; .ok ({ m with links := v }, bs')
  else if tag == 4#32 then let (v, bs') ← mergeBytes wt bs; .ok ({ m with nextRoot := v }, bs')
  else if tag == 5#32 then let (v, bs') ← mergeUint64 wt bs; .ok ({ m with sendEpoch := v }, bs')
  else if tag == 6#32 then let (v, bs') ← mergeOptMessage ChainParamsPB.mergeField wt m.params bs depth; .ok ({ m with params := v }, bs')
  else let bs' ← skipField wt tag bs depth; .ok (m, bs')
def merge (m : ChainPB) (bs : Bytes) : Except DecodeErr ChainPB := Proto.mergeTopLevelMessage mergeField m bs
def decode (bs : Bytes) : Except DecodeErr ChainPB := Proto.decodeTopLevelMessage mergeField bs
def encodeRaw (m : ChainPB) : Bytes :=
  Proto.encodeInt32Field 1#32 m.direction ++ Proto.encodeUint64Field 2#32 m.currentEpoch ++
  Proto.encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 m.links ++
  Proto.encodeBytesField 4#32 m.nextRoot ++ Proto.encodeUint64Field 5#32 m.sendEpoch ++
  Proto.encodeOptMessage ChainParamsPB.encodeRaw 6#32 m.params
def encodedLen (m : ChainPB) : Nat := (encodeRaw m).length
def encode (m : ChainPB) : Bytes := encodeRaw m
end ChainPB

namespace ProtoChain
abbrev mergeField := ChainPB.mergeField
abbrev merge := ChainPB.merge
abbrev decode := ChainPB.decode
abbrev encodeRaw := ChainPB.encodeRaw
abbrev encodedLen := ChainPB.encodedLen
abbrev encode := ChainPB.encode
end ProtoChain

namespace VersionNegotiationPB
open Proto in
def mergeField (m : VersionNegotiationPB) (tag : BitVec 32) (wt : WireType) (bs : Bytes) (depth : Nat) :
    Except DecodeErr (VersionNegotiationPB × Bytes) := do
  if tag == 1#32 then let (v, bs') ← mergeBytes wt bs; .ok ({ m with authKey := v }, bs')
  else if tag == 2#32 then let (v, bs') ← mergeInt32 wt bs; .ok ({ m with direction := v }, bs')
  else if tag == 3#32 then let (v, bs') ← mergeInt32 wt bs; .ok ({ m with minVersion := v }, bs')
  else if tag == 4#32 then let (v, bs') ← mergeOptMessage ChainParamsPB.mergeField wt m.chainParams bs depth; .ok ({ m with chainParams := v }, bs')
  else let bs' ← skipField wt tag bs depth; .ok (m, bs')
def merge (m : VersionNegotiationPB) (bs : Bytes) : Except DecodeErr VersionNegotiationPB := Proto.mergeTopLevelMessage mergeField m bs
def decode (bs : Bytes) : Except DecodeErr VersionNegotiationPB := Proto.decodeTopLevelMessage mergeField bs
def encodeRaw (m : VersionNegotiationPB) : Bytes :=
  Proto.encodeBytesField 1#32 m.authKey ++ Proto.encodeInt32Field 2#32 m.direction ++
  Proto.encodeInt32Field 3#32 m.minVersion ++ Proto.encodeOptMessage ChainParamsPB.encodeRaw 4#32 m.chainParams
def encodedLen (m : VersionNegotiationPB) : Nat := (encodeRaw m).length
def encode (m : VersionNegotiationPB) : Bytes := encodeRaw m
end VersionNegotiationPB

namespace ProtoVersionNegotiation
abbrev mergeField := VersionNegotiationPB.mergeField
abbrev merge := VersionNegotiationPB.merge
abbrev decode := VersionNegotiationPB.decode
abbrev encodeRaw := VersionNegotiationPB.encodeRaw
abbrev encodedLen := VersionNegotiationPB.encodedLen
abbrev encode := VersionNegotiationPB.encode
end ProtoVersionNegotiation

namespace ProtoChunk
open Proto in
def mergeField (m : ProtoChunk) (tag : BitVec 32) (wt : WireType) (bs : Bytes) (depth : Nat) :
    Except DecodeErr (ProtoChunk × Bytes) := do
  if tag == 1#32 then let (v, bs') ← mergeUint32 wt bs; .ok ({ m with index := v }, bs')
  else if tag == 2#32 then let (v, bs') ← mergeBytes wt bs; .ok ({ m with data := v }, bs')
  else let bs' ← skipField wt tag bs depth; .ok (m, bs')
def merge (m : ProtoChunk) (bs : Bytes) : Except DecodeErr ProtoChunk := Proto.mergeTopLevelMessage mergeField m bs
def decode (bs : Bytes) : Except DecodeErr ProtoChunk := Proto.decodeTopLevelMessage mergeField bs
def encodeRaw (m : ProtoChunk) : Bytes := Proto.encodeUint32Field 1#32 m.index ++ Proto.encodeBytesField 2#32 m.data
def encodedLen (m : ProtoChunk) : Nat := (encodeRaw m).length
def encode (m : ProtoChunk) : Bytes := encodeRaw m
end ProtoChunk

namespace V1Msg.InnerMsg
open Proto in
def merge (cur : Option V1Msg.InnerMsg) (tag : BitVec 32) (wt : WireType) (bs : Bytes) (depth : Nat) :
    Except DecodeErr (Option V1Msg.InnerMsg × Bytes) := do
  if tag == 3#32 then
    let prev := match cur with | some (.hdr v) => v | _ => default
    let (v, rest) ← mergeMessage ProtoChunk.mergeField wt prev bs depth; .ok (some (.hdr v), rest)
  else if tag == 4#32 then
    let prev := match cur with | some (.ek v) => v | _ => default
    let (v, rest) ← mergeMessage ProtoChunk.mergeField wt prev bs depth; .ok (some (.ek v), rest)
  else if tag == 5#32 then
    let prev := match cur with | some (.ekCt1Ack v) => v | _ => default
    let (v, rest) ← mergeMessage ProtoChunk.mergeField wt prev bs depth; .ok (some (.ekCt1Ack v), rest)
  else if tag == 6#32 then let (v, rest) ← mergeBool wt bs; .ok (some (.ct1Ack v), rest)
  else if tag == 7#32 then
    let prev := match cur with | some (.ct1 v) => v | _ => default
    let (v, rest) ← mergeMessage ProtoChunk.mergeField wt prev bs depth; .ok (some (.ct1 v), rest)
  else if tag == 8#32 then
    let prev := match cur with | some (.ct2 v) => v | _ => default
    let (v, rest) ← mergeMessage ProtoChunk.mergeField wt prev bs depth; .ok (some (.ct2 v), rest)
  else let rest ← skipField wt tag bs depth; .ok (cur, rest)
def encode : V1Msg.InnerMsg → Bytes
  | .hdr v => Proto.encodeMessage ProtoChunk.encodeRaw 3#32 v | .ek v => Proto.encodeMessage ProtoChunk.encodeRaw 4#32 v
  | .ekCt1Ack v => Proto.encodeMessage ProtoChunk.encodeRaw 5#32 v | .ct1Ack v => Proto.encodeBoolOneof 6#32 v
  | .ct1 v => Proto.encodeMessage ProtoChunk.encodeRaw 7#32 v | .ct2 v => Proto.encodeMessage ProtoChunk.encodeRaw 8#32 v
def encodedLen (im : V1Msg.InnerMsg) : Nat := (encode im).length
end V1Msg.InnerMsg

namespace V1Msg
open Proto in
def mergeField (m : V1Msg) (tag : BitVec 32) (wt : WireType) (bs : Bytes) (depth : Nat) :
    Except DecodeErr (V1Msg × Bytes) := do
  if tag == 1#32 then let (v, bs') ← mergeUint64 wt bs; .ok ({ m with epoch := v }, bs')
  else if tag == 2#32 then let (v, bs') ← mergeUint32 wt bs; .ok ({ m with index := v }, bs')
  else if tag ≥ 3#32 && tag ≤ 8#32 then
    let (im', bs') ← V1Msg.InnerMsg.merge m.innerMsg tag wt bs depth; .ok ({ m with innerMsg := im' }, bs')
  else let bs' ← skipField wt tag bs depth; .ok (m, bs')
def merge (m : V1Msg) (bs : Bytes) : Except DecodeErr V1Msg := Proto.mergeTopLevelMessage mergeField m bs
def decode (bs : Bytes) : Except DecodeErr V1Msg := Proto.decodeTopLevelMessage mergeField bs
def encodeRaw (m : V1Msg) : Bytes :=
  Proto.encodeUint64Field 1#32 m.epoch ++ Proto.encodeUint32Field 2#32 m.index ++
  match m.innerMsg with | none => [] | some im => V1Msg.InnerMsg.encode im
def encodedLen (m : V1Msg) : Nat := (encodeRaw m).length
def encode (m : V1Msg) : Bytes := encodeRaw m
end V1Msg

namespace ProtoAuthenticator
open Proto in
def mergeField (m : ProtoAuthenticator) (tag : BitVec 32) (wt : WireType) (bs : Bytes) (depth : Nat) :
    Except DecodeErr (ProtoAuthenticator × Bytes) := do
  if tag == 1#32 then let (v, bs') ← mergeBytes wt bs; .ok ({ m with rootKey := v }, bs')
  else if tag == 2#32 then let (v, bs') ← mergeBytes wt bs; .ok ({ m with macKey := v }, bs')
  else let bs' ← skipField wt tag bs depth; .ok (m, bs')
def merge (m : ProtoAuthenticator) (bs : Bytes) : Except DecodeErr ProtoAuthenticator := Proto.mergeTopLevelMessage mergeField m bs
def decode (bs : Bytes) : Except DecodeErr ProtoAuthenticator := Proto.decodeTopLevelMessage mergeField bs
def encodeRaw (m : ProtoAuthenticator) : Bytes := Proto.encodeBytesField 1#32 m.rootKey ++ Proto.encodeBytesField 2#32 m.macKey
def encodedLen (m : ProtoAuthenticator) : Nat := (encodeRaw m).length
def encode (m : ProtoAuthenticator) : Bytes := encodeRaw m
end ProtoAuthenticator

end CryptoVerification.LibsignalSpqrV1
