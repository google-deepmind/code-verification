/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.LibsignalSpqrV1.States.Core
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States.Unchunked
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States.ChunkedSendEk
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States.ChunkedSendCt

/-!
# SPQR V1: Top-Level Braid `States` and `Message` (`src/v1/chunked/states.rs`)

**Trusted in part.** Re-exports `States/{Core,Unchunked,ChunkedSendEk,ChunkedSendCt}` and defines
the top-level 11-variant `States` braid machine (`States.init_a`, `States.init_b`, `States.send`,
`States.recv`, `States.into_pb`, `States.from_pb`) and SCKA wire messages (`Message`,
`MessageType`). See `Computational/docs/TRUSTED_BASE.md`.
-/

@[expose] public section

namespace CryptoVerification.LibsignalSpqrV1

/-! ## Top-level `States` and `Message` (`src/v1/chunked/states.rs`) -/

/-- SCKA message payload (`pub enum MessagePayload`, `src/v1/chunked/states.rs:31–39`). -/
inductive MessagePayload (P : PolyApi) where
  | none
  | hdr (c : P.Chunk)
  | ek (c : P.Chunk)
  | ekCt1Ack (c : P.Chunk)
  | ct1Ack (b : Bool)
  | ct1 (c : P.Chunk)
  | ct2 (c : P.Chunk)
  deriving DecidableEq, Repr, Inhabited

/-- SCKA message (`pub struct Message`, `src/v1/chunked/states.rs:41–44`). -/
structure Message (P : PolyApi) where
  epoch : Epoch
  payload : MessagePayload P
  deriving DecidableEq, Repr, Inhabited

/-- One-byte wire tag of `MessagePayload` (`enum MessageType`, `src/v1/chunked/states/serialize.rs:95–103`). -/
inductive MessageType where
  | none
  | hdr
  | ek
  | ekCt1Ack
  | ct1Ack
  | ct1
  | ct2
  deriving DecidableEq, Repr, Inhabited

namespace MessageType

def toU8 : MessageType → BitVec 8
  | .none => 0#8
  | .hdr => 1#8
  | .ek => 2#8
  | .ekCt1Ack => 3#8
  | .ct1Ack => 4#8
  | .ct1 => 5#8
  | .ct2 => 6#8

def tryFromU8 (v : BitVec 8) : Option MessageType :=
  if v == 0#8 then some .none
  else if v == 1#8 then some .hdr
  else if v == 2#8 then some .ek
  else if v == 3#8 then some .ekCt1Ack
  else if v == 4#8 then some .ct1Ack
  else if v == 5#8 then some .ct1
  else if v == 6#8 then some .ct2
  else Option.none

def from_payload {P : PolyApi} : MessagePayload P → MessageType
  | .none => .none
  | .hdr _ => .hdr
  | .ek _ => .ek
  | .ekCt1Ack _ => .ekCt1Ack
  | .ct1Ack _ => .ct1Ack
  | .ct1 _ => .ct1
  | .ct2 _ => .ct2

end MessageType

def encode_chunk {P : PolyApi} (c : P.Chunk) (into : SerializedMessage := []) : SerializedMessage :=
  encode_varint ((P.chunkIndex c).zeroExtend 64) into ++ (P.chunkData c).toList

def decode_chunk (P : PolyApi) (fromSlice : Bytes) : Except Error (P.Chunk × Bytes) := do
  let (index, rest) ← decode_varint fromSlice
  if rest.length < 32 || index.toNat > 65535 then
    .error .msgDecode
  else
    match bytesToVector? 32 (rest.take 32) with
    | some dataVec => .ok (P.mkChunk (index.truncate 16) dataVec, rest.drop 32)
    | none => .error .msgDecode

namespace Message

/-- `Message::serialize` (`src/v1/chunked/states/serialize.rs:172–197`). -/
def serialize {P : PolyApi} (self : Message P) (index : BitVec 32) : SerializedMessage :=
  let into : SerializedMessage := [1#8]
  let into := encode_varint self.epoch into
  let into := encode_varint (index.zeroExtend 64) into
  let into := into ++ [(MessageType.from_payload self.payload).toU8]
  match self.payload with
  | .hdr chunk | .ek chunk | .ekCt1Ack chunk | .ct1 chunk | .ct2 chunk =>
    encode_chunk chunk into
  | .none | .ct1Ack _ =>
    into

/-- `Message::deserialize` (`src/v1/chunked/states/serialize.rs:200–219`). -/
def deserialize (P : PolyApi) (epoch : Epoch) (fromBytes : Bytes) : Except Error (Message P) :=
  match fromBytes with
  | [] => .error .msgDecode
  | b0 :: rest =>
    match MessageType.tryFromU8 b0 with
    | Option.none => .error .msgDecode
    | some msgType => do
      let payload ← match msgType with
        | .none => .ok MessagePayload.none
        | .ct1Ack => .ok (MessagePayload.ct1Ack true)
        | .hdr => do
          let (c, _) ← decode_chunk P rest
          .ok (MessagePayload.hdr c)
        | .ek => do
          let (c, _) ← decode_chunk P rest
          .ok (MessagePayload.ek c)
        | .ekCt1Ack => do
          let (c, _) ← decode_chunk P rest
          .ok (MessagePayload.ekCt1Ack c)
        | .ct1 => do
          let (c, _) ← decode_chunk P rest
          .ok (MessagePayload.ct1 c)
        | .ct2 => do
          let (c, _) ← decode_chunk P rest
          .ok (MessagePayload.ct2 c)
      .ok { epoch := epoch, payload := payload }

end Message

/-- Top-level 11-variant SPQR V1 SCKA state (`pub enum States`, `src/v1/chunked/states.rs:16–29`). -/
inductive States (P : PolyApi) (Au : AuthApi) where
  | keysUnsampled (s : Chunked.SendEk.KeysUnsampled Au)
  | keysSampled (s : Chunked.SendEk.KeysSampled P Au)
  | headerSent (s : Chunked.SendEk.HeaderSent P Au)
  | ct1Received (s : Chunked.SendEk.Ct1Received P Au)
  | ekSentCt1Received (s : Chunked.SendEk.EkSentCt1Received P Au)
  | noHeaderReceived (s : Chunked.SendCt.NoHeaderReceived P Au)
  | headerReceived (s : Chunked.SendCt.HeaderReceived P Au)
  | ct1Sampled (s : Chunked.SendCt.Ct1Sampled P Au)
  | ekReceivedCt1Sampled (s : Chunked.SendCt.EkReceivedCt1Sampled P Au)
  | ct1Acknowledged (s : Chunked.SendCt.Ct1Acknowledged P Au)
  | ct2Sampled (s : Chunked.SendCt.Ct2Sampled P Au)
  deriving DecidableEq, Repr

/-- Output of `States.send` (`pub struct Send`, `src/v1/chunked/states.rs:46–50`). -/
structure V1Send (P : PolyApi) (Au : AuthApi) where
  msg : Message P
  key : Option EpochSecret
  state : States P Au
  deriving DecidableEq, Repr

/-- Output of `States.recv` (`pub struct Recv`, `src/v1/chunked/states.rs:52–55`). -/
structure V1Recv (P : PolyApi) (Au : AuthApi) where
  key : Option EpochSecret
  state : States P Au
  deriving DecidableEq, Repr

namespace States

/-- Initial `send_ek` state (`States::init_a`, `src/v1/chunked/states.rs:58–60`). -/
def init_a (P : PolyApi) (Au : AuthApi) (authKey : Bytes) :
    Except StatesPanic (States P Au) := do
  let s ← Chunked.SendEk.KeysUnsampled.new Au authKey
  .ok (.keysUnsampled s)

/-- Initial `send_ct` state (`States::init_b`, `src/v1/chunked/states.rs:62–64`). -/
def init_b (P : PolyApi) (Au : AuthApi) (authKey : Bytes) :
    Except StatesPanic (States P Au) := do
  let s ← Chunked.SendCt.NoHeaderReceived.new P Au authKey
  .ok (.noHeaderReceived s)

def epoch {P : PolyApi} {Au : AuthApi} : States P Au → Epoch
  | .keysUnsampled s => s.epoch
  | .keysSampled s => s.epoch
  | .headerSent s => s.epoch
  | .ct1Received s => s.epoch
  | .ekSentCt1Received s => s.epoch
  | .noHeaderReceived s => s.epoch
  | .headerReceived s => s.epoch
  | .ct1Sampled s => s.epoch
  | .ekReceivedCt1Sampled s => s.epoch
  | .ct1Acknowledged s => s.epoch
  | .ct2Sampled s => s.epoch

def into_pb {P : PolyApi} {Au : AuthApi} (self : States P Au) : V1State :=
  { innerState := some <| match self with
      | .keysUnsampled s => .keysUnsampled s.into_pb
      | .keysSampled s => .keysSampled s.into_pb
      | .headerSent s => .headerSent s.into_pb
      | .ct1Received s => .ct1Received s.into_pb
      | .ekSentCt1Received s => .ekSentCt1Received s.into_pb
      | .noHeaderReceived s => .noHeaderReceived s.into_pb
      | .headerReceived s => .headerReceived s.into_pb
      | .ct1Sampled s => .ct1Sampled s.into_pb
      | .ekReceivedCt1Sampled s => .ekReceivedCt1Sampled s.into_pb
      | .ct1Acknowledged s => .ct1Acknowledged s.into_pb
      | .ct2Sampled s => .ct2Sampled s.into_pb }

def from_pb (P : PolyApi) (Au : AuthApi) (pb : V1State) : StatesResult (States P Au) :=
  match pb.innerState with
  | none => .error (.err .stateDecode)
  | some (.keysUnsampled s) => .keysUnsampled <$> Chunked.SendEk.KeysUnsampled.from_pb Au s
  | some (.keysSampled s) => .keysSampled <$> Chunked.SendEk.KeysSampled.from_pb P Au s
  | some (.headerSent s) => .headerSent <$> Chunked.SendEk.HeaderSent.from_pb P Au s
  | some (.ct1Received s) => .ct1Received <$> Chunked.SendEk.Ct1Received.from_pb P Au s
  | some (.ekSentCt1Received s) =>
    .ekSentCt1Received <$> Chunked.SendEk.EkSentCt1Received.from_pb P Au s
  | some (.noHeaderReceived s) =>
    .noHeaderReceived <$> Chunked.SendCt.NoHeaderReceived.from_pb P Au s
  | some (.headerReceived s) =>
    .headerReceived <$> Chunked.SendCt.HeaderReceived.from_pb P Au s
  | some (.ct1Sampled s) => .ct1Sampled <$> Chunked.SendCt.Ct1Sampled.from_pb P Au s
  | some (.ekReceivedCt1Sampled s) =>
    .ekReceivedCt1Sampled <$> Chunked.SendCt.EkReceivedCt1Sampled.from_pb P Au s
  | some (.ct1Acknowledged s) =>
    .ct1Acknowledged <$> Chunked.SendCt.Ct1Acknowledged.from_pb P Au s
  | some (.ct2Sampled s) => .ct2Sampled <$> Chunked.SendCt.Ct2Sampled.from_pb P Au s

/-- `States::send` (`src/v1/chunked/states.rs:115–273`), threading the RNG `tape`. -/
def send (K : MlKem) {P : PolyApi} {Au : AuthApi} (self : States P Au) (tape : Bytes) :
    StatesResult (V1Send P Au × Bytes) :=
  match self with
  | .keysUnsampled state => do
    let epoch := state.epoch
    let (state', chunk, tape') ← StatesResult.ofPanic (state.send_hdr_chunk K P tape)
    .ok ({ state := .keysSampled state',
           msg := { epoch := epoch, payload := .hdr chunk },
           key := none }, tape')
  | .keysSampled state => do
    let epoch := state.epoch
    let (state', chunk) ← StatesResult.ofPanic state.send_hdr_chunk
    .ok ({ state := .keysSampled state',
           msg := { epoch := epoch, payload := .hdr chunk },
           key := none }, tape)
  | .headerSent state => do
    let epoch := state.epoch
    let (state', chunk) ← StatesResult.ofPanic state.send_ek_chunk
    .ok ({ state := .headerSent state',
           msg := { epoch := epoch, payload := .ek chunk },
           key := none }, tape)
  | .ct1Received state => do
    let epoch := state.epoch
    let (state', chunk) ← StatesResult.ofPanic state.send_ek_chunk
    .ok ({ state := .ct1Received state',
           msg := { epoch := epoch, payload := .ekCt1Ack chunk },
           key := none }, tape)
  | .ekSentCt1Received state =>
    let epoch := state.epoch
    .ok ({ state := .ekSentCt1Received state,
           msg := { epoch := epoch, payload := .ct1Ack true },
           key := none }, tape)
  | .noHeaderReceived state =>
    let epoch := state.epoch
    .ok ({ state := .noHeaderReceived state,
           msg := { epoch := epoch, payload := .none },
           key := none }, tape)
  | .headerReceived state => do
    let epoch := state.epoch
    let (state', chunk, epochSecret, tape') ← StatesResult.ofPanic (state.send_ct1_chunk K tape)
    .ok ({ state := .ct1Sampled state',
           msg := { epoch := epoch, payload := .ct1 chunk },
           key := some epochSecret }, tape')
  | .ct1Sampled state => do
    let epoch := state.epoch
    let (state', chunk) ← StatesResult.ofPanic state.send_ct1_chunk
    .ok ({ state := .ct1Sampled state',
           msg := { epoch := epoch, payload := .ct1 chunk },
           key := none }, tape)
  | .ekReceivedCt1Sampled state => do
    let epoch := state.epoch
    let (state', chunk) ← StatesResult.ofPanic state.send_ct1_chunk
    .ok ({ state := .ekReceivedCt1Sampled state',
           msg := { epoch := epoch, payload := .ct1 chunk },
           key := none }, tape)
  | .ct1Acknowledged state =>
    let epoch := state.epoch
    .ok ({ state := .ct1Acknowledged state,
           msg := { epoch := epoch, payload := .none },
           key := none }, tape)
  | .ct2Sampled state => do
    let epoch := state.epoch
    let (state', chunk) ← StatesResult.ofPanic state.send_ct2_chunk
    .ok ({ state := .ct2Sampled state',
           msg := { epoch := epoch, payload := .ct2 chunk },
           key := none }, tape)

/-- `States::recv` (`src/v1/chunked/states.rs:275–533`). -/
def recv (K : MlKem) {P : PolyApi} {Au : AuthApi} (self : States P Au) (msg : Message P) :
    StatesResult (V1Recv P Au) :=
  match self with
  | .keysUnsampled state =>
    if msg.epoch > state.epoch then
      .error (.err (.epochOutOfRange msg.epoch))
    else
      .ok { key := none, state := .keysUnsampled state }
  | .keysSampled state =>
    if msg.epoch > state.epoch then
      .error (.err (.epochOutOfRange msg.epoch))
    else if msg.epoch < state.epoch then
      .ok { key := none, state := .keysSampled state }
    else
      match msg.payload with
      | .ct1 chunk => do
        let s' ← StatesResult.ofPanic (state.recv_ct1_chunk msg.epoch chunk)
        .ok { key := none, state := .headerSent s' }
      | _ => .ok { key := none, state := .keysSampled state }
  | .headerSent state =>
    if msg.epoch > state.epoch then
      .error (.err (.epochOutOfRange msg.epoch))
    else if msg.epoch < state.epoch then
      .ok { key := none, state := .headerSent state }
    else
      match msg.payload with
      | .ct1 chunk => do
        let res ← StatesResult.ofPanic (state.recv_ct1_chunk msg.epoch chunk)
        match res with
        | .stillReceiving s' => .ok { key := none, state := .headerSent s' }
        | .done s' => .ok { key := none, state := .ct1Received s' }
      | _ => .ok { key := none, state := .headerSent state }
  | .ct1Received state =>
    if msg.epoch > state.epoch then
      .error (.err (.epochOutOfRange msg.epoch))
    else if msg.epoch < state.epoch then
      .ok { key := none, state := .ct1Received state }
    else
      match msg.payload with
      | .ct2 chunk => do
        let s' ← StatesResult.ofPanic (state.recv_ct2_chunk msg.epoch chunk)
        .ok { key := none, state := .ekSentCt1Received s' }
      | _ => .ok { key := none, state := .ct1Received state }
  | .ekSentCt1Received state =>
    if msg.epoch > state.epoch then
      .error (.err (.epochOutOfRange msg.epoch))
    else if msg.epoch < state.epoch then
      .ok { key := none, state := .ekSentCt1Received state }
    else
      match msg.payload with
      | .ct2 chunk => do
        let res ← state.recv_ct2_chunk K msg.epoch chunk
        match res with
        | .stillReceiving s' => .ok { key := none, state := .ekSentCt1Received s' }
        | .done (s', sec) => .ok { key := some sec, state := .noHeaderReceived s' }
      | _ => .ok { key := none, state := .ekSentCt1Received state }
  | .noHeaderReceived state =>
    if msg.epoch > state.epoch then
      .error (.err (.epochOutOfRange msg.epoch))
    else if msg.epoch < state.epoch then
      .ok { key := none, state := .noHeaderReceived state }
    else
      match msg.payload with
      | .hdr chunk => do
        let res ← state.recv_hdr_chunk msg.epoch chunk
        match res with
        | .stillReceiving s' => .ok { key := none, state := .noHeaderReceived s' }
        | .done s' => .ok { key := none, state := .headerReceived s' }
      | _ => .ok { key := none, state := .noHeaderReceived state }
  | .headerReceived state =>
    if msg.epoch > state.epoch then
      .error (.err (.epochOutOfRange msg.epoch))
    else
      .ok { key := none, state := .headerReceived state }
  | .ct1Sampled state =>
    if msg.epoch > state.epoch then
      .error (.err (.epochOutOfRange msg.epoch))
    else if msg.epoch < state.epoch then
      .ok { key := none, state := .ct1Sampled state }
    else
      let chunkAck? : Option (P.Chunk × Bool) := match msg.payload with
        | .ek chunk => some (chunk, false)
        | .ekCt1Ack chunk => some (chunk, true)
        | _ => none
      match chunkAck? with
      | none => .ok { key := none, state := .ct1Sampled state }
      | some (chunk, ack) => do
        let res ← state.recv_ek_chunk K msg.epoch chunk ack
        match res with
        | .stillReceivingStillSending s' => .ok { key := none, state := .ct1Sampled s' }
        | .stillReceiving s' => .ok { key := none, state := .ct1Acknowledged s' }
        | .stillSending s' => .ok { key := none, state := .ekReceivedCt1Sampled s' }
        | .done s' => .ok { key := none, state := .ct2Sampled s' }
  | .ekReceivedCt1Sampled state =>
    if msg.epoch > state.epoch then
      .error (.err (.epochOutOfRange msg.epoch))
    else if msg.epoch < state.epoch then
      .ok { key := none, state := .ekReceivedCt1Sampled state }
    else
      let isAck := match msg.payload with
        | .ct1Ack true => true
        | .ekCt1Ack _ => true
        | _ => false
      if isAck then do
        let s' ← StatesResult.ofPanic (state.recv_ct1_ack K msg.epoch)
        .ok { key := none, state := .ct2Sampled s' }
      else
        .ok { key := none, state := .ekReceivedCt1Sampled state }
  | .ct1Acknowledged state =>
    if msg.epoch > state.epoch then
      .error (.err (.epochOutOfRange msg.epoch))
    else if msg.epoch < state.epoch then
      .ok { key := none, state := .ct1Acknowledged state }
    else
      let chunk? : Option P.Chunk := match msg.payload with
        | .ek chunk => some chunk
        | .ekCt1Ack chunk => some chunk
        | _ => none
      match chunk? with
      | none => .ok { key := none, state := .ct1Acknowledged state }
      | some chunk => do
        let res ← state.recv_ek_chunk K msg.epoch chunk
        match res with
        | .stillReceiving s' => .ok { key := none, state := .ct1Acknowledged s' }
        | .done s' => .ok { key := none, state := .ct2Sampled s' }
  | .ct2Sampled state =>
    if msg.epoch > state.epoch then
      -- `msg.epoch > state.epoch` implies `state.epoch < u64::MAX`, so `state.epoch + 1` cannot overflow.
      if msg.epoch == state.epoch + 1#64 then do
        let s' ← StatesResult.ofPanic (state.recv_next_epoch msg.epoch)
        .ok { key := none, state := .keysUnsampled s' }
      else
        .error (.err (.epochOutOfRange msg.epoch))
    else
      .ok { key := none, state := .ct2Sampled state }

end States

end CryptoVerification.LibsignalSpqrV1
