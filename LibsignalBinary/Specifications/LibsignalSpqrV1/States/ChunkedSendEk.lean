/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.LibsignalSpqrV1.States.Unchunked

/-!
# SPQR V1: Chunked Braid `SendEk` State Machine (`src/v1/chunked/send_ek.rs`)

**Trusted: definitions used by the statement.** Part 3 of `LibsignalSpqrV1/States.lean`: chunked braid helpers, `Chunked.SendCt` state records, and `Chunked.SendEk` transitions and protobuf conversions.
-/

@[expose] public section

namespace CryptoVerification.LibsignalSpqrV1

/-! ## Chunked braid state machine (`src/v1/chunked/{send_ek, send_ct}`) -/

def expectEncodeBytes (P : PolyApi) (site : String) (msg : Bytes) :
    Except StatesPanic P.PolyEncoder := do
  let res ← P.encode_bytes msg
  match res with
  | .ok enc => .ok enc
  | .error _ => .error (.polyExpectFailed site)

def expectDecoderNew (P : PolyApi) (site : String) (lenBytes : Nat) :
    Except StatesPanic P.PolyDecoder := do
  let res ← P.decoder_new lenBytes
  match res with
  | .ok dec => .ok dec
  | .error _ => .error (.polyExpectFailed site)

def encoderFromPbStateDecode (P : PolyApi) (pb? : Option PolynomialEncoder) :
    StatesResult P.PolyEncoder :=
  match pb? with
  | none => .error (.err .stateDecode)
  | some pb => do
    let res ← StatesResult.ofPanic (P.encoder_from_pb pb)
    match res with
    | .ok enc => .ok enc
    | .error _ => .error (.err .stateDecode)

def decoderFromPbStateDecode (P : PolyApi) (pb? : Option PolynomialDecoder) :
    StatesResult P.PolyDecoder :=
  match pb? with
  | none => .error (.err .stateDecode)
  | some pb => do
    let res ← StatesResult.ofPanic (P.decoder_from_pb pb)
    match res with
    | .ok dec => .ok dec
    | .error _ => .error (.err .stateDecode)

namespace Chunked

namespace SendCt

structure NoHeaderReceived (P : PolyApi) (Au : AuthApi) where
  uc : Unchunked.SendCt.NoHeaderReceived Au
  receiving_hdr : P.PolyDecoder
  deriving DecidableEq, Repr

structure HeaderReceived (P : PolyApi) (Au : AuthApi) where
  uc : Unchunked.SendCt.HeaderReceived Au
  receiving_ek : P.PolyDecoder
  deriving DecidableEq, Repr

structure Ct1Sampled (P : PolyApi) (Au : AuthApi) where
  uc : Unchunked.SendCt.Ct1Sent Au
  sending_ct1 : P.PolyEncoder
  receiving_ek : P.PolyDecoder
  deriving DecidableEq, Repr

structure EkReceivedCt1Sampled (P : PolyApi) (Au : AuthApi) where
  uc : Unchunked.SendCt.Ct1SentEkReceived Au
  sending_ct1 : P.PolyEncoder
  deriving DecidableEq, Repr

structure Ct1Acknowledged (P : PolyApi) (Au : AuthApi) where
  uc : Unchunked.SendCt.Ct1Sent Au
  receiving_ek : P.PolyDecoder
  deriving DecidableEq, Repr

structure Ct2Sampled (P : PolyApi) (Au : AuthApi) where
  uc : Unchunked.SendCt.Ct2Sent Au
  sending_ct2 : P.PolyEncoder
  deriving DecidableEq, Repr

end SendCt

namespace SendEk

structure KeysUnsampled (Au : AuthApi) where
  uc : Unchunked.SendEk.KeysUnsampled Au
  deriving DecidableEq, Repr

structure KeysSampled (P : PolyApi) (Au : AuthApi) where
  uc : Unchunked.SendEk.HeaderSent Au
  sending_hdr : P.PolyEncoder
  deriving DecidableEq, Repr

structure HeaderSent (P : PolyApi) (Au : AuthApi) where
  uc : Unchunked.SendEk.EkSent Au
  sending_ek : P.PolyEncoder
  receiving_ct1 : P.PolyDecoder
  deriving DecidableEq, Repr

structure Ct1Received (P : PolyApi) (Au : AuthApi) where
  uc : Unchunked.SendEk.EkSentCt1Received Au
  sending_ek : P.PolyEncoder
  deriving DecidableEq, Repr

structure EkSentCt1Received (P : PolyApi) (Au : AuthApi) where
  uc : Unchunked.SendEk.EkSentCt1Received Au
  receiving_ct2 : P.PolyDecoder
  deriving DecidableEq, Repr

inductive HeaderSentRecvChunk (P : PolyApi) (Au : AuthApi) where
  | stillReceiving (s : HeaderSent P Au)
  | done (s : Ct1Received P Au)
  deriving DecidableEq, Repr

inductive EkSentCt1ReceivedRecvChunk (P : PolyApi) (Au : AuthApi) where
  | stillReceiving (s : EkSentCt1Received P Au)
  | done (res : SendCt.NoHeaderReceived P Au × EpochSecret)
  deriving DecidableEq, Repr

namespace KeysUnsampled

def new (Au : AuthApi) (authKey : Bytes) : Except StatesPanic (KeysUnsampled Au) := do
  let uc ← Unchunked.SendEk.KeysUnsampled.new Au authKey
  .ok { uc := uc }

def epoch {Au : AuthApi} (self : KeysUnsampled Au) : Epoch := self.uc.epoch

/-- `KeysUnsampled::send_hdr_chunk` (`src/v1/chunked/send_ek.rs:59–66`). -/
def send_hdr_chunk (K : MlKem) (P : PolyApi) {Au : AuthApi}
    (self : KeysUnsampled Au) (tape : Bytes) :
    Except StatesPanic (KeysSampled P Au × P.Chunk × Bytes) := do
  let (uc, toSend, mac, tape') ← self.uc.send_header K tape
  let toSendFull := toSend ++ mac
  let sendingHdr ← expectEncodeBytes P "v1/chunked/send_ek.rs:63" toSendFull
  let (sendingHdr, chunk) ← P.next_chunk sendingHdr
  .ok ({ uc := uc, sending_hdr := sendingHdr }, chunk, tape')

def into_pb {Au : AuthApi} (self : KeysUnsampled Au) : V1State.Chunked.KeysUnsampled :=
  { uc := some self.uc.into_pb }

def from_pb (Au : AuthApi) (pb : V1State.Chunked.KeysUnsampled) : StatesResult (KeysUnsampled Au) :=
  match pb.uc with
  | none => .error (.err .stateDecode)
  | some u => do
    let uc ← Unchunked.SendEk.KeysUnsampled.from_pb Au u
    .ok { uc := uc }

end KeysUnsampled

namespace KeysSampled

def epoch {P : PolyApi} {Au : AuthApi} (self : KeysSampled P Au) : Epoch := self.uc.epoch

def send_hdr_chunk {P : PolyApi} {Au : AuthApi} (self : KeysSampled P Au) :
    Except StatesPanic (KeysSampled P Au × P.Chunk) := do
  let (sendingHdr, chunk) ← P.next_chunk self.sending_hdr
  .ok ({ uc := self.uc, sending_hdr := sendingHdr }, chunk)

/-- `KeysSampled::recv_ct1_chunk` (`src/v1/chunked/send_ek.rs:85–98`). -/
def recv_ct1_chunk {P : PolyApi} {Au : AuthApi} (self : KeysSampled P Au)
    (epoch : Epoch) (chunk : P.Chunk) : Except StatesPanic (HeaderSent P Au) := do
  if epoch != self.uc.epoch then
    .error (.chunkedEpochMismatch "v1/chunked/send_ek.rs:86" epoch self.uc.epoch)
  else
    let receivingCt1 ← expectDecoderNew P "v1/chunked/send_ek.rs:88" CIPHERTEXT1_SIZE
    let receivingCt1 ← P.add_chunk receivingCt1 chunk
    let (uc, ek) := self.uc.send_ek
    let sendingEk ← expectEncodeBytes P "v1/chunked/send_ek.rs:92" ek
    .ok { uc := uc, sending_ek := sendingEk, receiving_ct1 := receivingCt1 }

def into_pb {P : PolyApi} {Au : AuthApi} (self : KeysSampled P Au) : V1State.Chunked.KeysSampled :=
  { uc := some self.uc.into_pb, sendingHdr := some (P.encoder_into_pb self.sending_hdr) }

def from_pb (P : PolyApi) (Au : AuthApi) (pb : V1State.Chunked.KeysSampled) :
    StatesResult (KeysSampled P Au) := do
  let u ← match pb.uc with
    | none => .error (.err .stateDecode)
    | some u => .ok u
  let uc ← Unchunked.SendEk.HeaderSent.from_pb Au u
  let sendingHdr ← encoderFromPbStateDecode P pb.sendingHdr
  .ok { uc := uc, sending_hdr := sendingHdr }

end KeysSampled

namespace HeaderSent

def epoch {P : PolyApi} {Au : AuthApi} (self : HeaderSent P Au) : Epoch := self.uc.epoch

def send_ek_chunk {P : PolyApi} {Au : AuthApi} (self : HeaderSent P Au) :
    Except StatesPanic (HeaderSent P Au × P.Chunk) := do
  let (sendingEk, chunk) ← P.next_chunk self.sending_ek
  .ok ({ uc := self.uc, sending_ek := sendingEk, receiving_ct1 := self.receiving_ct1 }, chunk)

/-- `HeaderSent::recv_ct1_chunk` (`src/v1/chunked/send_ek.rs:131–149`). -/
def recv_ct1_chunk {P : PolyApi} {Au : AuthApi} (self : HeaderSent P Au)
    (epoch : Epoch) (chunk : P.Chunk) : Except StatesPanic (HeaderSentRecvChunk P Au) := do
  if epoch != self.uc.epoch then
    .error (.chunkedEpochMismatch "v1/chunked/send_ek.rs:132" epoch self.uc.epoch)
  else
    let receivingCt1 ← P.add_chunk self.receiving_ct1 chunk
    let decoded? ← P.decoded_message receivingCt1
    match decoded? with
    | some decoded =>
      let uc ← self.uc.recv_ct1 epoch decoded
      .ok (.done { uc := uc, sending_ek := self.sending_ek })
    | none =>
      .ok (.stillReceiving
        { uc := self.uc, sending_ek := self.sending_ek, receiving_ct1 := receivingCt1 })

def into_pb {P : PolyApi} {Au : AuthApi} (self : HeaderSent P Au) : V1State.Chunked.HeaderSent :=
  { uc := some self.uc.into_pb,
    sendingEk := some (P.encoder_into_pb self.sending_ek),
    receivingCt1 := some (P.decoder_into_pb self.receiving_ct1) }

/-- `HeaderSent::from_pb` (`src/v1/chunked/send_ek/serialize.rs:52–67`; returns `MsgDecode` if
`receiving_ct1.pts_needed != 480`). -/
def from_pb (P : PolyApi) (Au : AuthApi) (pb : V1State.Chunked.HeaderSent) :
    StatesResult (HeaderSent P Au) := do
  match pb.receivingCt1 with
  | some d =>
    if d.ptsNeeded.toNat != CIPHERTEXT1_SIZE / 2 then
      .error (.err .msgDecode)
    else
      .ok ()
  | none => .ok ()
  let u ← match pb.uc with
    | none => .error (.err .stateDecode)
    | some u => .ok u
  let uc ← Unchunked.SendEk.EkSent.from_pb Au u
  let sendingEk ← encoderFromPbStateDecode P pb.sendingEk
  let receivingCt1 ← decoderFromPbStateDecode P pb.receivingCt1
  .ok { uc := uc, sending_ek := sendingEk, receiving_ct1 := receivingCt1 }

end HeaderSent

namespace Ct1Received

def epoch {P : PolyApi} {Au : AuthApi} (self : Ct1Received P Au) : Epoch := self.uc.epoch

def send_ek_chunk {P : PolyApi} {Au : AuthApi} (self : Ct1Received P Au) :
    Except StatesPanic (Ct1Received P Au × P.Chunk) := do
  let (sendingEk, chunk) ← P.next_chunk self.sending_ek
  .ok ({ uc := self.uc, sending_ek := sendingEk }, chunk)

/-- `Ct1Received::recv_ct2_chunk` (`src/v1/chunked/send_ek.rs:165–180`). -/
def recv_ct2_chunk {P : PolyApi} {Au : AuthApi} (self : Ct1Received P Au)
    (epoch : Epoch) (chunk : P.Chunk) : Except StatesPanic (EkSentCt1Received P Au) := do
  if epoch != self.uc.epoch then
    .error (.chunkedEpochMismatch "v1/chunked/send_ek.rs:166" epoch self.uc.epoch)
  else
    let receivingCt2 ←
      expectDecoderNew P "v1/chunked/send_ek.rs:174" (CIPHERTEXT2_SIZE + AUTHENTICATOR_MACSIZE)
    let receivingCt2 ← P.add_chunk receivingCt2 chunk
    .ok { uc := self.uc, receiving_ct2 := receivingCt2 }

def into_pb {P : PolyApi} {Au : AuthApi} (self : Ct1Received P Au) : V1State.Chunked.Ct1Received :=
  { uc := some self.uc.into_pb, sendingEk := some (P.encoder_into_pb self.sending_ek) }

def from_pb (P : PolyApi) (Au : AuthApi) (pb : V1State.Chunked.Ct1Received) :
    StatesResult (Ct1Received P Au) := do
  let u ← match pb.uc with
    | none => .error (.err .stateDecode)
    | some u => .ok u
  let uc ← Unchunked.SendEk.EkSentCt1Received.from_pb Au u
  let sendingEk ← encoderFromPbStateDecode P pb.sendingEk
  .ok { uc := uc, sending_ek := sendingEk }

end Ct1Received

namespace EkSentCt1Received

def epoch {P : PolyApi} {Au : AuthApi} (self : EkSentCt1Received P Au) : Epoch := self.uc.epoch

/-- `EkSentCt1Received::recv_ct2_chunk` (`src/v1/chunked/send_ek.rs:195–227`). -/
def recv_ct2_chunk (K : MlKem) {P : PolyApi} {Au : AuthApi} (self : EkSentCt1Received P Au)
    (epoch : Epoch) (chunk : P.Chunk) : StatesResult (EkSentCt1ReceivedRecvChunk P Au) := do
  if epoch != self.uc.epoch then
    .error (.panic (.chunkedEpochMismatch "v1/chunked/send_ek.rs:200" epoch self.uc.epoch))
  else
    let receivingCt2 ← StatesResult.ofPanic (P.add_chunk self.receiving_ct2 chunk)
    let decoded? ← StatesResult.ofPanic (P.decoded_message receivingCt2)
    match decoded? with
    | some ct2Full =>
      if ct2Full.length < CIPHERTEXT2_SIZE then
        .error (.panic (.decodedSliceBounds "v1/chunked/send_ek.rs:209" ct2Full.length CIPHERTEXT2_SIZE))
      else
        let mac := ct2Full.drop CIPHERTEXT2_SIZE
        let ct2 := ct2Full.take CIPHERTEXT2_SIZE
        let (uc, sec) ← self.uc.recv_ct2 K ct2 mac
        let receivingHdr ← StatesResult.ofPanic
          (expectDecoderNew P "v1/chunked/send_ek.rs:218" (HEADER_SIZE + AUTHENTICATOR_MACSIZE))
        .ok (.done ({ uc := uc, receiving_hdr := receivingHdr }, sec))
    | none =>
      .ok (.stillReceiving { uc := self.uc, receiving_ct2 := receivingCt2 })

def into_pb {P : PolyApi} {Au : AuthApi} (self : EkSentCt1Received P Au) :
    V1State.Chunked.EkSentCt1Received :=
  { uc := some self.uc.into_pb, receivingCt2 := some (P.decoder_into_pb self.receiving_ct2) }

/-- `EkSentCt1Received::from_pb` (`src/v1/chunked/send_ek/serialize.rs:95–111`; returns `MsgDecode`
if `receiving_ct2.pts_needed != 80`). -/
def from_pb (P : PolyApi) (Au : AuthApi) (pb : V1State.Chunked.EkSentCt1Received) :
    StatesResult (EkSentCt1Received P Au) := do
  match pb.receivingCt2 with
  | some d =>
    if d.ptsNeeded.toNat != (CIPHERTEXT2_SIZE + AUTHENTICATOR_MACSIZE) / 2 then
      .error (.err .msgDecode)
    else
      .ok ()
  | none => .ok ()
  let u ← match pb.uc with
    | none => .error (.err .stateDecode)
    | some u => .ok u
  let uc ← Unchunked.SendEk.EkSentCt1Received.from_pb Au u
  let receivingCt2 ← decoderFromPbStateDecode P pb.receivingCt2
  .ok { uc := uc, receiving_ct2 := receivingCt2 }

end EkSentCt1Received

end SendEk

end Chunked

end CryptoVerification.LibsignalSpqrV1
