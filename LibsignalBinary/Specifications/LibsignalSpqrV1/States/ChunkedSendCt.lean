/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.LibsignalSpqrV1.States.ChunkedSendEk

/-!
# SPQR V1: Chunked Braid `SendCt` State Machine (`src/v1/chunked/send_ct.rs`)

**Trusted: definitions used by the statement.** Part 4 of `LibsignalSpqrV1/States.lean`: `Chunked.SendCt` transitions and protobuf conversions.
-/

@[expose] public section

namespace CryptoVerification.LibsignalSpqrV1

namespace Chunked

namespace SendCt

inductive NoHeaderReceivedRecvChunk (P : PolyApi) (Au : AuthApi) where
  | stillReceiving (s : NoHeaderReceived P Au)
  | done (s : HeaderReceived P Au)
  deriving DecidableEq, Repr

inductive Ct1SampledRecvChunk (P : PolyApi) (Au : AuthApi) where
  | stillReceivingStillSending (s : Ct1Sampled P Au)
  | stillReceiving (s : Ct1Acknowledged P Au)
  | stillSending (s : EkReceivedCt1Sampled P Au)
  | done (s : Ct2Sampled P Au)
  deriving DecidableEq, Repr

inductive Ct1AcknowledgedRecvChunk (P : PolyApi) (Au : AuthApi) where
  | stillReceiving (s : Ct1Acknowledged P Au)
  | done (s : Ct2Sampled P Au)
  deriving DecidableEq, Repr

def send_ct2_encoder (P : PolyApi) (ct2 mac : Bytes) : Except StatesPanic P.PolyEncoder :=
  expectEncodeBytes P "v1/chunked/send_ct.rs:162" (ct2 ++ mac)

namespace NoHeaderReceived

/-- `NoHeaderReceived::new` (`src/v1/chunked/send_ct.rs:71–79`), preserving Rust evaluation order:
`PolyDecoder::new`, `unchunked::NoHeaderReceived::new`, then `decoder.expect(...)`. -/
def new (P : PolyApi) (Au : AuthApi) (authKey : Bytes) :
    Except StatesPanic (NoHeaderReceived P Au) := do
  let decoderRes ← P.decoder_new (HEADER_SIZE + AUTHENTICATOR_MACSIZE)
  let uc ← Unchunked.SendCt.NoHeaderReceived.new Au authKey
  match decoderRes with
  | .ok decoder => .ok { uc := uc, receiving_hdr := decoder }
  | .error _ => .error (.polyExpectFailed "v1/chunked/send_ct.rs:77")

def epoch {P : PolyApi} {Au : AuthApi} (self : NoHeaderReceived P Au) : Epoch := self.uc.epoch

/-- `NoHeaderReceived::recv_hdr_chunk` (`src/v1/chunked/send_ct.rs:82–110`). -/
def recv_hdr_chunk {P : PolyApi} {Au : AuthApi} (self : NoHeaderReceived P Au)
    (epoch : Epoch) (chunk : P.Chunk) : StatesResult (NoHeaderReceivedRecvChunk P Au) := do
  if epoch != self.uc.epoch then
    .error (.panic (.chunkedEpochMismatch "v1/chunked/send_ct.rs:87" epoch self.uc.epoch))
  else
    let receivingHdr ← StatesResult.ofPanic (P.add_chunk self.receiving_hdr chunk)
    let decoded? ← StatesResult.ofPanic (P.decoded_message receivingHdr)
    match decoded? with
    | some hdrFull =>
      if hdrFull.length < HEADER_SIZE then
        .error (.panic (.decodedSliceBounds "v1/chunked/send_ct.rs:96" hdrFull.length HEADER_SIZE))
      else
        let mac := hdrFull.drop HEADER_SIZE
        let hdr := hdrFull.take HEADER_SIZE
        let receivingEkRes ← StatesResult.ofPanic (P.decoder_new ENCAPSULATION_KEY_SIZE)
        let uc ← self.uc.recv_header epoch hdr mac
        match receivingEkRes with
        | .ok receivingEk =>
          .ok (.done { uc := uc, receiving_ek := receivingEk })
        | .error _ =>
          .error (.panic (.polyExpectFailed "v1/chunked/send_ct.rs:102"))
    | none =>
      .ok (.stillReceiving { uc := self.uc, receiving_hdr := receivingHdr })

def into_pb {P : PolyApi} {Au : AuthApi} (self : NoHeaderReceived P Au) :
    V1State.Chunked.NoHeaderReceived :=
  { uc := some self.uc.into_pb, receivingHdr := some (P.decoder_into_pb self.receiving_hdr) }

def from_pb (P : PolyApi) (Au : AuthApi) (pb : V1State.Chunked.NoHeaderReceived) :
    StatesResult (NoHeaderReceived P Au) := do
  match pb.receivingHdr with
  | some rhdr =>
    if rhdr.ptsNeeded != BitVec.ofNat 32 ((HEADER_SIZE + AUTHENTICATOR_MACSIZE) / 2) then
      .error (.err .msgDecode)
    else
      .ok ()
  | none => .ok ()
  let u ← match pb.uc with
    | none => .error (.err .stateDecode)
    | some u => .ok u
  let uc ← Unchunked.SendCt.NoHeaderReceived.from_pb Au u
  let receivingHdr ← decoderFromPbStateDecode P pb.receivingHdr
  .ok { uc := uc, receiving_hdr := receivingHdr }

end NoHeaderReceived

namespace HeaderReceived

def epoch {P : PolyApi} {Au : AuthApi} (self : HeaderReceived P Au) : Epoch := self.uc.epoch

/-- `HeaderReceived::send_ct1_chunk` (`src/v1/chunked/send_ct.rs:123–142`). -/
def send_ct1_chunk (K : MlKem) {P : PolyApi} {Au : AuthApi}
    (self : HeaderReceived P Au) (tape : Bytes) :
    Except StatesPanic (Ct1Sampled P Au × P.Chunk × EpochSecret × Bytes) := do
  let (uc, ct1, epochSecret, tape') ← self.uc.send_ct1 K tape
  let sendingCt1 ← expectEncodeBytes P "v1/chunked/send_ct.rs:131" ct1
  let (sendingCt1, chunk) ← P.next_chunk sendingCt1
  .ok ({ uc := uc, sending_ct1 := sendingCt1, receiving_ek := self.receiving_ek },
    chunk, epochSecret, tape')

def into_pb {P : PolyApi} {Au : AuthApi} (self : HeaderReceived P Au) :
    V1State.Chunked.HeaderReceived :=
  { uc := some self.uc.into_pb, receivingEk := some (P.decoder_into_pb self.receiving_ek) }

def from_pb (P : PolyApi) (Au : AuthApi) (pb : V1State.Chunked.HeaderReceived) :
    StatesResult (HeaderReceived P Au) := do
  match pb.receivingEk with
  | some d =>
    if d.ptsNeeded.toNat != ENCAPSULATION_KEY_SIZE / 2 then
      .error (.err .msgDecode)
    else
      .ok ()
  | none => .ok ()
  let u ← match pb.uc with
    | none => .error (.err .stateDecode)
    | some u => .ok u
  let uc ← Unchunked.SendCt.HeaderReceived.from_pb Au u
  let receivingEk ← decoderFromPbStateDecode P pb.receivingEk
  .ok { uc := uc, receiving_ek := receivingEk }

end HeaderReceived

namespace Ct1Sampled

def epoch {P : PolyApi} {Au : AuthApi} (self : Ct1Sampled P Au) : Epoch := self.uc.epoch

/-- `Ct1Sampled::recv_ek_chunk` (`src/v1/chunked/send_ct.rs:168–200`; no chunk-level epoch assert). -/
def recv_ek_chunk (K : MlKem) {P : PolyApi} {Au : AuthApi} (self : Ct1Sampled P Au)
    (epoch : Epoch) (chunk : P.Chunk) (ct1Ack : Bool) :
    StatesResult (Ct1SampledRecvChunk P Au) := do
  let receivingEk ← StatesResult.ofPanic (P.add_chunk self.receiving_ek chunk)
  let decoded? ← StatesResult.ofPanic (P.decoded_message receivingEk)
  match decoded? with
  | some decoded =>
    let uc ← self.uc.recv_ek K epoch decoded
    if ct1Ack then
      let (uc, ct2, mac) ← StatesResult.ofPanic (uc.send_ct2 K)
      let sendingCt2 ← StatesResult.ofPanic (send_ct2_encoder P ct2 mac)
      .ok (.done { uc := uc, sending_ct2 := sendingCt2 })
    else
      .ok (.stillSending { uc := uc, sending_ct1 := self.sending_ct1 })
  | none =>
    if ct1Ack then
      .ok (.stillReceiving { uc := self.uc, receiving_ek := receivingEk })
    else
      .ok (.stillReceivingStillSending
        { uc := self.uc, sending_ct1 := self.sending_ct1, receiving_ek := receivingEk })

def send_ct1_chunk {P : PolyApi} {Au : AuthApi} (self : Ct1Sampled P Au) :
    Except StatesPanic (Ct1Sampled P Au × P.Chunk) := do
  let (sendingCt1, chunk) ← P.next_chunk self.sending_ct1
  .ok ({ uc := self.uc, sending_ct1 := sendingCt1, receiving_ek := self.receiving_ek }, chunk)

def into_pb {P : PolyApi} {Au : AuthApi} (self : Ct1Sampled P Au) : V1State.Chunked.Ct1Sampled :=
  { uc := some self.uc.into_pb,
    sendingCt1 := some (P.encoder_into_pb self.sending_ct1),
    receivingEk := some (P.decoder_into_pb self.receiving_ek) }

def from_pb (P : PolyApi) (Au : AuthApi) (pb : V1State.Chunked.Ct1Sampled) :
    StatesResult (Ct1Sampled P Au) := do
  match pb.receivingEk with
  | some d =>
    if d.ptsNeeded.toNat != ENCAPSULATION_KEY_SIZE / 2 then
      .error (.err .msgDecode)
    else
      .ok ()
  | none => .ok ()
  let u ← match pb.uc with
    | none => .error (.err .stateDecode)
    | some u => .ok u
  let uc ← Unchunked.SendCt.Ct1Sent.from_pb Au u
  let sendingCt1 ← encoderFromPbStateDecode P pb.sendingCt1
  let receivingEk ← decoderFromPbStateDecode P pb.receivingEk
  .ok { uc := uc, sending_ct1 := sendingCt1, receiving_ek := receivingEk }

end Ct1Sampled

namespace EkReceivedCt1Sampled

def epoch {P : PolyApi} {Au : AuthApi} (self : EkReceivedCt1Sampled P Au) : Epoch := self.uc.epoch

def send_ct1_chunk {P : PolyApi} {Au : AuthApi} (self : EkReceivedCt1Sampled P Au) :
    Except StatesPanic (EkReceivedCt1Sampled P Au × P.Chunk) := do
  let (sendingCt1, chunk) ← P.next_chunk self.sending_ct1
  .ok ({ uc := self.uc, sending_ct1 := sendingCt1 }, chunk)

/-- `EkReceivedCt1Sampled::recv_ct1_ack` (`src/v1/chunked/send_ct.rs:236–243`). -/
def recv_ct1_ack (K : MlKem) {P : PolyApi} {Au : AuthApi}
    (self : EkReceivedCt1Sampled P Au) (epoch : Epoch) :
    Except StatesPanic (Ct2Sampled P Au) := do
  if epoch != self.uc.epoch then
    .error (.chunkedEpochMismatch "v1/chunked/send_ct.rs:237" epoch self.uc.epoch)
  else
    let (uc, ct2, mac) ← self.uc.send_ct2 K
    let sendingCt2 ← send_ct2_encoder P ct2 mac
    .ok { uc := uc, sending_ct2 := sendingCt2 }

def into_pb {P : PolyApi} {Au : AuthApi} (self : EkReceivedCt1Sampled P Au) :
    V1State.Chunked.EkReceivedCt1Sampled :=
  { uc := some self.uc.into_pb, sendingCt1 := some (P.encoder_into_pb self.sending_ct1) }

def from_pb (P : PolyApi) (Au : AuthApi) (pb : V1State.Chunked.EkReceivedCt1Sampled) :
    StatesResult (EkReceivedCt1Sampled P Au) := do
  let u ← match pb.uc with
    | none => .error (.err .stateDecode)
    | some u => .ok u
  let uc ← Unchunked.SendCt.Ct1SentEkReceived.from_pb Au u
  let sendingCt1 ← encoderFromPbStateDecode P pb.sendingCt1
  .ok { uc := uc, sending_ct1 := sendingCt1 }

end EkReceivedCt1Sampled

namespace Ct1Acknowledged

def epoch {P : PolyApi} {Au : AuthApi} (self : Ct1Acknowledged P Au) : Epoch := self.uc.epoch

/-- `Ct1Acknowledged::recv_ek_chunk` (`src/v1/chunked/send_ct.rs:259–279`; no chunk-level epoch assert). -/
def recv_ek_chunk (K : MlKem) {P : PolyApi} {Au : AuthApi} (self : Ct1Acknowledged P Au)
    (epoch : Epoch) (chunk : P.Chunk) : StatesResult (Ct1AcknowledgedRecvChunk P Au) := do
  let receivingEk ← StatesResult.ofPanic (P.add_chunk self.receiving_ek chunk)
  let decoded? ← StatesResult.ofPanic (P.decoded_message receivingEk)
  match decoded? with
  | some decoded =>
    let uc ← self.uc.recv_ek K epoch decoded
    let (uc, ct2, mac) ← StatesResult.ofPanic (uc.send_ct2 K)
    let sendingCt2 ← StatesResult.ofPanic (send_ct2_encoder P ct2 mac)
    .ok (.done { uc := uc, sending_ct2 := sendingCt2 })
  | none =>
    .ok (.stillReceiving { uc := self.uc, receiving_ek := receivingEk })

def into_pb {P : PolyApi} {Au : AuthApi} (self : Ct1Acknowledged P Au) :
    V1State.Chunked.Ct1Acknowledged :=
  { uc := some self.uc.into_pb, receivingEk := some (P.decoder_into_pb self.receiving_ek) }

def from_pb (P : PolyApi) (Au : AuthApi) (pb : V1State.Chunked.Ct1Acknowledged) :
    StatesResult (Ct1Acknowledged P Au) := do
  match pb.receivingEk with
  | some d =>
    if d.ptsNeeded.toNat != ENCAPSULATION_KEY_SIZE / 2 then
      .error (.err .msgDecode)
    else
      .ok ()
  | none => .ok ()
  let u ← match pb.uc with
    | none => .error (.err .stateDecode)
    | some u => .ok u
  let uc ← Unchunked.SendCt.Ct1Sent.from_pb Au u
  let receivingEk ← decoderFromPbStateDecode P pb.receivingEk
  .ok { uc := uc, receiving_ek := receivingEk }

end Ct1Acknowledged

namespace Ct2Sampled

def epoch {P : PolyApi} {Au : AuthApi} (self : Ct2Sampled P Au) : Epoch := self.uc.epoch

def send_ct2_chunk {P : PolyApi} {Au : AuthApi} (self : Ct2Sampled P Au) :
    Except StatesPanic (Ct2Sampled P Au × P.Chunk) := do
  let (sendingCt2, chunk) ← P.next_chunk self.sending_ct2
  .ok ({ uc := self.uc, sending_ct2 := sendingCt2 }, chunk)

def recv_next_epoch {P : PolyApi} {Au : AuthApi} (self : Ct2Sampled P Au) (epoch : Epoch) :
    Except StatesPanic (SendEk.KeysUnsampled Au) := do
  let uc ← self.uc.recv_next_epoch epoch
  .ok { uc := uc }

def into_pb {P : PolyApi} {Au : AuthApi} (self : Ct2Sampled P Au) : V1State.Chunked.Ct2Sampled :=
  { uc := some self.uc.into_pb, sendingCt2 := some (P.encoder_into_pb self.sending_ct2) }

def from_pb (P : PolyApi) (Au : AuthApi) (pb : V1State.Chunked.Ct2Sampled) :
    StatesResult (Ct2Sampled P Au) := do
  let u ← match pb.uc with
    | none => .error (.err .stateDecode)
    | some u => .ok u
  let uc ← Unchunked.SendCt.Ct2Sent.from_pb Au u
  let sendingCt2 ← encoderFromPbStateDecode P pb.sendingCt2
  .ok { uc := uc, sending_ct2 := sendingCt2 }

end Ct2Sampled

end SendCt

end Chunked

end CryptoVerification.LibsignalSpqrV1
