/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.LibsignalSpqrV1.ProtoPB
public import Batteries.Lean.Except

/-!
# SPQR V1: Protobuf Message Structures (`pq_ratchet.proto`)

**Trusted in part.** See `Computational/docs/TRUSTED_BASE.md`. Part 1 of `LibsignalSpqrV1/Proto.lean`: protobuf enum and message structures (`Version`, `Direction`, `V1State`, `PqRatchetState`, etc.).
-/

@[expose] public section

namespace CryptoVerification.LibsignalSpqrV1

/-! ## 1. Enums and message structures (`src/proto/pq_ratchet.proto`) -/

namespace Version
end Version

namespace Direction
end Direction

abbrev ProtoChainParams := ChainParamsPB
abbrev ProtoEpochDirection := EpochDirectionPB
abbrev ProtoChainEpoch := ChainEpochPB
abbrev ProtoChain := ChainPB
abbrev ProtoVersionNegotiation := VersionNegotiationPB
abbrev AuthenticatorPB := ProtoAuthenticator

/-- `message PolynomialEncoder` (`src/proto/pq_ratchet.proto:8–16`). -/
structure PolynomialEncoder where
  idx : BitVec 32 := 0#32
  pts : List Bytes := []
  polys : List Bytes := []
  deriving DecidableEq, Repr, Inhabited

abbrev PolynomialEncoderPB := PolynomialEncoder

/-- `message PolynomialDecoder` (`src/proto/pq_ratchet.proto:18–23`). -/
structure PolynomialDecoder where
  ptsNeeded : BitVec 32 := 0#32
  polys : BitVec 32 := 0#32
  pts : List Bytes := []
  isComplete : Bool := false
  deriving DecidableEq, Repr, Inhabited

abbrev PolynomialDecoderPB := PolynomialDecoder

/-- `message Chunk` (`src/proto/pq_ratchet.proto:40–43`). -/
structure ProtoChunk where
  index : BitVec 32 := 0#32
  data : Bytes := []
  deriving DecidableEq, Repr, Inhabited

/-- `oneof V1Msg.inner_msg` (`src/proto/pq_ratchet.proto:48–58`). -/
inductive V1Msg.InnerMsg where
  | hdr (v : ProtoChunk)
  | ek (v : ProtoChunk)
  | ekCt1Ack (v : ProtoChunk)
  | ct1Ack (v : Bool)
  | ct1 (v : ProtoChunk)
  | ct2 (v : ProtoChunk)
  deriving DecidableEq, Repr

/-- `message V1Msg` (`src/proto/pq_ratchet.proto:45–59`). -/
structure V1Msg where
  epoch : Epoch := 0#64
  index : BitVec 32 := 0#32
  innerMsg : Option V1Msg.InnerMsg := none
  deriving DecidableEq, Repr, Inhabited

/-- `message V1State.Unchunked` (`src/proto/pq_ratchet.proto:67–125`). -/
structure V1State.Unchunked where
  deriving DecidableEq, Repr, Inhabited

namespace V1State.Unchunked
structure KeysUnsampled where
  epoch : Epoch := 0#64
  auth : Option ProtoAuthenticator := none
  deriving DecidableEq, Repr, Inhabited
structure HeaderSent where
  epoch : Epoch := 0#64
  auth : Option ProtoAuthenticator := none
  ek : Bytes := []
  dk : Bytes := []
  deriving DecidableEq, Repr, Inhabited
structure EkSent where
  epoch : Epoch := 0#64
  auth : Option ProtoAuthenticator := none
  dk : Bytes := []
  deriving DecidableEq, Repr, Inhabited
structure EkSentCt1Received where
  epoch : Epoch := 0#64
  auth : Option ProtoAuthenticator := none
  dk : Bytes := []
  ct1 : Bytes := []
  deriving DecidableEq, Repr, Inhabited
structure NoHeaderReceived where
  epoch : Epoch := 0#64
  auth : Option ProtoAuthenticator := none
  deriving DecidableEq, Repr, Inhabited
structure HeaderReceived where
  epoch : Epoch := 0#64
  auth : Option ProtoAuthenticator := none
  hdr : Bytes := []
  deriving DecidableEq, Repr, Inhabited
structure EkReceived where
  epoch : Epoch := 0#64
  auth : Option ProtoAuthenticator := none
  hdr : Bytes := []
  ek : Bytes := []
  deriving DecidableEq, Repr, Inhabited
structure Ct1Sent where
  epoch : Epoch := 0#64
  auth : Option ProtoAuthenticator := none
  hdr : Bytes := []
  es : Bytes := []
  ct1 : Bytes := []
  deriving DecidableEq, Repr, Inhabited
structure Ct1SentEkReceived where
  epoch : Epoch := 0#64
  auth : Option ProtoAuthenticator := none
  es : Bytes := []
  ek : Bytes := []
  ct1 : Bytes := []
  deriving DecidableEq, Repr, Inhabited
structure Ct2Sent where
  epoch : Epoch := 0#64
  auth : Option ProtoAuthenticator := none
  deriving DecidableEq, Repr, Inhabited
end V1State.Unchunked

/-- `message V1State.Chunked` (`src/proto/pq_ratchet.proto:126–175`). -/
structure V1State.Chunked where
  deriving DecidableEq, Repr, Inhabited

namespace V1State.Chunked
structure KeysUnsampled where
  uc : Option V1State.Unchunked.KeysUnsampled := none
  deriving DecidableEq, Repr, Inhabited
structure KeysSampled where
  uc : Option V1State.Unchunked.HeaderSent := none
  sendingHdr : Option PolynomialEncoder := none
  deriving DecidableEq, Repr, Inhabited
structure HeaderSent where
  uc : Option V1State.Unchunked.EkSent := none
  sendingEk : Option PolynomialEncoder := none
  receivingCt1 : Option PolynomialDecoder := none
  deriving DecidableEq, Repr, Inhabited
structure Ct1Received where
  uc : Option V1State.Unchunked.EkSentCt1Received := none
  sendingEk : Option PolynomialEncoder := none
  deriving DecidableEq, Repr, Inhabited
/-- `V1State.Chunked.EkSentCt1Received` (`pq_ratchet.proto:144–147`): tags `uc = 1`, `receiving_ct2 = 3`. -/
structure EkSentCt1Received where
  uc : Option V1State.Unchunked.EkSentCt1Received := none
  receivingCt2 : Option PolynomialDecoder := none
  deriving DecidableEq, Repr, Inhabited
structure NoHeaderReceived where
  uc : Option V1State.Unchunked.NoHeaderReceived := none
  receivingHdr : Option PolynomialDecoder := none
  deriving DecidableEq, Repr, Inhabited
structure HeaderReceived where
  uc : Option V1State.Unchunked.HeaderReceived := none
  receivingEk : Option PolynomialDecoder := none
  deriving DecidableEq, Repr, Inhabited
structure Ct1Sampled where
  uc : Option V1State.Unchunked.Ct1Sent := none
  sendingCt1 : Option PolynomialEncoder := none
  receivingEk : Option PolynomialDecoder := none
  deriving DecidableEq, Repr, Inhabited
structure EkReceivedCt1Sampled where
  uc : Option V1State.Unchunked.Ct1SentEkReceived := none
  sendingCt1 : Option PolynomialEncoder := none
  deriving DecidableEq, Repr, Inhabited
structure Ct1Acknowledged where
  uc : Option V1State.Unchunked.Ct1Sent := none
  receivingEk : Option PolynomialDecoder := none
  deriving DecidableEq, Repr, Inhabited
structure Ct2Sampled where
  uc : Option V1State.Unchunked.Ct2Sent := none
  sendingCt2 : Option PolynomialEncoder := none
  deriving DecidableEq, Repr, Inhabited
end V1State.Chunked

namespace V1State
/-- `oneof V1State.inner_state` (`src/proto/pq_ratchet.proto:177–192`). -/
inductive InnerState where
  | keysUnsampled (v : Chunked.KeysUnsampled)
  | keysSampled (v : Chunked.KeysSampled)
  | headerSent (v : Chunked.HeaderSent)
  | ct1Received (v : Chunked.Ct1Received)
  | ekSentCt1Received (v : Chunked.EkSentCt1Received)
  | noHeaderReceived (v : Chunked.NoHeaderReceived)
  | headerReceived (v : Chunked.HeaderReceived)
  | ct1Sampled (v : Chunked.Ct1Sampled)
  | ekReceivedCt1Sampled (v : Chunked.EkReceivedCt1Sampled)
  | ct1Acknowledged (v : Chunked.Ct1Acknowledged)
  | ct2Sampled (v : Chunked.Ct2Sampled)
  deriving DecidableEq, Repr
end V1State

/-- `message V1State` (`src/proto/pq_ratchet.proto:66–193`). -/
structure V1State where
  innerState : Option V1State.InnerState := none
  deriving DecidableEq, Repr, Inhabited

abbrev V1StatePB := V1State

/-- `oneof PqRatchetState.inner` (`src/proto/pq_ratchet.proto:35–37`). -/
inductive PqRatchetState.Inner where
  | v1 (v : V1State)
  deriving DecidableEq, Repr

/-- `message PqRatchetState` (`src/proto/pq_ratchet.proto:25–38`). -/
structure PqRatchetState where
  versionNegotiation : Option VersionNegotiationPB := none
  chain : Option ChainPB := none
  inner : Option PqRatchetState.Inner := none
  deriving DecidableEq, Repr, Inhabited

end CryptoVerification.LibsignalSpqrV1
