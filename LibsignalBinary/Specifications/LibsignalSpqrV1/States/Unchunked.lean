/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.LibsignalSpqrV1.States.Core

/-!
# SPQR V1: Unchunked State Machine (`src/v1/unchunked/`)

**Trusted: definitions used by the statement.** Part 2 of `LibsignalSpqrV1/States.lean`: unchunked `SendEk` and `SendCt` state types, transitions, and protobuf conversions.
-/

@[expose] public section

namespace CryptoVerification.LibsignalSpqrV1

/-! ## Unchunked state machine (`src/v1/unchunked/{send_ek, send_ct}`) -/

def sckaKeyInfoPrefix : Bytes :=
  asciiBytes "Signal_PQCKA_V1_MLKEM768:SCKA Key"

namespace Unchunked

namespace SendCt

structure NoHeaderReceived (Au : AuthApi) where
  epoch : Epoch
  auth : Au.Authenticator
  deriving DecidableEq, Repr

structure HeaderReceived (Au : AuthApi) where
  epoch : Epoch
  auth : Au.Authenticator
  hdr : Header
  deriving DecidableEq, Repr

structure Ct1Sent (Au : AuthApi) where
  epoch : Epoch
  auth : Au.Authenticator
  hdr : Header
  es : EncapsulationState
  ct1 : Ciphertext1
  deriving DecidableEq, Repr

structure Ct1SentEkReceived (Au : AuthApi) where
  epoch : Epoch
  auth : Au.Authenticator
  es : EncapsulationState
  ek : EncapsulationKey
  ct1 : Ciphertext1
  deriving DecidableEq, Repr

structure Ct2Sent (Au : AuthApi) where
  epoch : Epoch
  auth : Au.Authenticator
  deriving DecidableEq, Repr

end SendCt

namespace SendEk

structure KeysUnsampled (Au : AuthApi) where
  epoch : Epoch
  auth : Au.Authenticator
  deriving DecidableEq, Repr

structure HeaderSent (Au : AuthApi) where
  epoch : Epoch
  auth : Au.Authenticator
  ek : EncapsulationKey
  dk : DecapsulationKey
  deriving DecidableEq, Repr

structure EkSent (Au : AuthApi) where
  epoch : Epoch
  auth : Au.Authenticator
  dk : DecapsulationKey
  deriving DecidableEq, Repr

structure EkSentCt1Received (Au : AuthApi) where
  epoch : Epoch
  auth : Au.Authenticator
  dk : DecapsulationKey
  ct1 : Ciphertext1
  deriving DecidableEq, Repr

namespace KeysUnsampled

def new (Au : AuthApi) (authKey : Bytes) : Except StatesPanic (KeysUnsampled Au) := do
  let auth ← Au.new authKey 1#64
  .ok { epoch := 1#64, auth := auth }

/-- `KeysUnsampled::send_header` (`src/v1/unchunked/send_ek.rs:84–100`). -/
def send_header (K : MlKem) {Au : AuthApi} (self : KeysUnsampled Au) (tape : Bytes) :
    Except StatesPanic (HeaderSent Au × Header × Mac × Bytes) := do
  let (keys, tape') ← generate K tape
  let mac ← Au.mac_hdr self.auth self.epoch keys.hdr
  .ok ({ epoch := self.epoch, auth := self.auth, ek := keys.ek, dk := keys.dk },
    keys.hdr, mac, tape')

def into_pb {Au : AuthApi} (self : KeysUnsampled Au) : V1State.Unchunked.KeysUnsampled :=
  { epoch := self.epoch, auth := some (Au.into_pb self.auth) }

def from_pb (Au : AuthApi) (pb : V1State.Unchunked.KeysUnsampled) : StatesResult (KeysUnsampled Au) :=
  match pb.auth with
  | none => .error (.err .stateDecode)
  | some a => .ok { epoch := pb.epoch, auth := Au.from_pb a }

end KeysUnsampled

namespace HeaderSent

/-- `HeaderSent::send_ek` (`src/v1/unchunked/send_ek.rs:106–115`). -/
def send_ek {Au : AuthApi} (self : HeaderSent Au) : EkSent Au × EncapsulationKey :=
  ({ epoch := self.epoch, auth := self.auth, dk := self.dk }, self.ek)

def into_pb {Au : AuthApi} (self : HeaderSent Au) : V1State.Unchunked.HeaderSent :=
  { epoch := self.epoch, auth := some (Au.into_pb self.auth), ek := self.ek, dk := self.dk }

def from_pb (Au : AuthApi) (pb : V1State.Unchunked.HeaderSent) : StatesResult (HeaderSent Au) :=
  if pb.dk.length == DECAPSULATION_KEY_SIZE && pb.ek.length == ENCAPSULATION_KEY_SIZE then
    match pb.auth with
    | none => .error (.err .stateDecode)
    | some a => .ok { epoch := pb.epoch, auth := Au.from_pb a, ek := pb.ek, dk := pb.dk }
  else
    .error (.err .stateDecode)

end HeaderSent

namespace EkSent

/-- `EkSent::recv_ct1` (`src/v1/unchunked/send_ek.rs:121–133`). -/
def recv_ct1 {Au : AuthApi} (self : EkSent Au) (epoch : Epoch) (ct1 : Ciphertext1) :
    Except StatesPanic (EkSentCt1Received Au) :=
  if epoch != self.epoch then
    .error (.unchunkedRecvCt1EpochMismatch epoch self.epoch)
  else
    .ok { epoch := self.epoch, auth := self.auth, dk := self.dk, ct1 := ct1 }

def into_pb {Au : AuthApi} (self : EkSent Au) : V1State.Unchunked.EkSent :=
  { epoch := self.epoch, auth := some (Au.into_pb self.auth), dk := self.dk }

def from_pb (Au : AuthApi) (pb : V1State.Unchunked.EkSent) : StatesResult (EkSent Au) :=
  if pb.dk.length == DECAPSULATION_KEY_SIZE then
    match pb.auth with
    | none => .error (.err .stateDecode)
    | some a => .ok { epoch := pb.epoch, auth := Au.from_pb a, dk := pb.dk }
  else
    .error (.err .stateDecode)

end EkSent

namespace EkSentCt1Received

/-- `EkSentCt1Received::recv_ct2` (`src/v1/unchunked/send_ek.rs:139–172`). -/
def recv_ct2 (K : MlKem) {Au : AuthApi} (self : EkSentCt1Received Au)
    (ct2 : Ciphertext2) (mac : Mac) : StatesResult (SendCt.NoHeaderReceived Au × EpochSecret) := do
  let ss ← StatesResult.ofPanic (decaps K self.dk self.ct1 ct2)
  let info := sckaKeyInfoPrefix ++ u64ToBeBytes self.epoch
  let ss ← StatesResult.ofPanic (Au.hkdf_to_vec (List.replicate 32 0#8) ss info 32)
  let auth ← StatesResult.ofPanic (Au.update self.auth self.epoch ss)
  let ct1Full := self.ct1 ++ ct2
  let verifyRes ← StatesResult.ofPanic (Au.verify_ct auth self.epoch ct1Full mac)
  match verifyRes with
  | .error _ => .error (.err .macVerifyFailed)
  | .ok () =>
    if self.epoch == BitVec.allOnes 64 then
      .error (.panic .unchunkedRecvCt2EpochOverflow)
    else
      .ok ({ epoch := self.epoch + 1#64, auth := auth },
        { epoch := self.epoch, secret := ss })

def into_pb {Au : AuthApi} (self : EkSentCt1Received Au) : V1State.Unchunked.EkSentCt1Received :=
  { epoch := self.epoch, auth := some (Au.into_pb self.auth), dk := self.dk, ct1 := self.ct1 }

def from_pb (Au : AuthApi) (pb : V1State.Unchunked.EkSentCt1Received) :
    StatesResult (EkSentCt1Received Au) :=
  if pb.dk.length == DECAPSULATION_KEY_SIZE && pb.ct1.length == CIPHERTEXT1_SIZE then
    match pb.auth with
    | none => .error (.err .stateDecode)
    | some a => .ok { epoch := pb.epoch, auth := Au.from_pb a, dk := pb.dk, ct1 := pb.ct1 }
  else
    .error (.err .stateDecode)

end EkSentCt1Received

end SendEk

namespace SendCt

namespace NoHeaderReceived

def new (Au : AuthApi) (authKey : Bytes) : Except StatesPanic (NoHeaderReceived Au) := do
  let auth ← Au.new authKey 1#64
  .ok { epoch := 1#64, auth := auth }

/-- `NoHeaderReceived::recv_header` (`src/v1/unchunked/send_ct.rs:100–113`). -/
def recv_header {Au : AuthApi} (self : NoHeaderReceived Au)
    (epoch : Epoch) (hdr : Header) (mac : Mac) : StatesResult (HeaderReceived Au) := do
  if epoch != self.epoch then
    .error (.panic (.unchunkedRecvHeaderEpochMismatch epoch self.epoch))
  else
    let verifyRes ← StatesResult.ofPanic (Au.verify_hdr self.auth self.epoch hdr mac)
    match verifyRes with
    | .error _ => .error (.err .macVerifyFailed)
    | .ok () => .ok { epoch := self.epoch, auth := self.auth, hdr := hdr }

def into_pb {Au : AuthApi} (self : NoHeaderReceived Au) : V1State.Unchunked.NoHeaderReceived :=
  { epoch := self.epoch, auth := some (Au.into_pb self.auth) }

def from_pb (Au : AuthApi) (pb : V1State.Unchunked.NoHeaderReceived) :
    StatesResult (NoHeaderReceived Au) :=
  match pb.auth with
  | none => .error (.err .stateDecode)
  | some a => .ok { epoch := pb.epoch, auth := Au.from_pb a }

end NoHeaderReceived

namespace HeaderReceived

/-- `HeaderReceived::send_ct1` (`src/v1/unchunked/send_ct.rs:120–148`). -/
def send_ct1 (K : MlKem) {Au : AuthApi} (self : HeaderReceived Au) (tape : Bytes) :
    Except StatesPanic (Ct1Sent Au × Ciphertext1 × EpochSecret × Bytes) := do
  let ((ct1, es, secret), tape') ← encaps1 K self.hdr tape
  let info := sckaKeyInfoPrefix ++ u64ToBeBytes self.epoch
  let secret ← Au.hkdf_to_vec (List.replicate 32 0#8) secret info 32
  let auth ← Au.update self.auth self.epoch secret
  .ok ({ epoch := self.epoch, auth := auth, hdr := self.hdr, es := es, ct1 := ct1 },
    ct1, { epoch := self.epoch, secret := secret }, tape')

def into_pb {Au : AuthApi} (self : HeaderReceived Au) : V1State.Unchunked.HeaderReceived :=
  { epoch := self.epoch, auth := some (Au.into_pb self.auth), hdr := self.hdr }

def from_pb (Au : AuthApi) (pb : V1State.Unchunked.HeaderReceived) :
    StatesResult (HeaderReceived Au) :=
  if pb.hdr.length == HEADER_SIZE then
    match pb.auth with
    | none => .error (.err .stateDecode)
    | some a => .ok { epoch := pb.epoch, auth := Au.from_pb a, hdr := pb.hdr }
  else
    .error (.err .stateDecode)

end HeaderReceived

namespace Ct1Sent

/-- `Ct1Sent::recv_ek` (`src/v1/unchunked/send_ct.rs:154–171`). -/
def recv_ek (K : MlKem) {Au : AuthApi} (self : Ct1Sent Au)
    (epoch : Epoch) (ek : EncapsulationKey) : StatesResult (Ct1SentEkReceived Au) :=
  if epoch != self.epoch then
    .error (.panic (.unchunkedRecvEkEpochMismatch epoch self.epoch))
  else if ek_matches_header K ek self.hdr then
    .ok { epoch := self.epoch, auth := self.auth, es := self.es, ek := ek, ct1 := self.ct1 }
  else
    .error (.err .erroneousDataReceived)

def into_pb {Au : AuthApi} (self : Ct1Sent Au) : V1State.Unchunked.Ct1Sent :=
  { epoch := self.epoch, auth := some (Au.into_pb self.auth),
    hdr := self.hdr, es := self.es, ct1 := self.ct1 }

def from_pb (Au : AuthApi) (pb : V1State.Unchunked.Ct1Sent) : StatesResult (Ct1Sent Au) :=
  if pb.hdr.length == HEADER_SIZE &&
     pb.es.length == ENCAPSULATION_STATE_SIZE &&
     pb.ct1.length == CIPHERTEXT1_SIZE then
    match pb.auth with
    | none => .error (.err .stateDecode)
    | some a =>
      .ok { epoch := pb.epoch, auth := Au.from_pb a, hdr := pb.hdr, es := pb.es, ct1 := pb.ct1 }
  else
    .error (.err .stateDecode)

end Ct1Sent

namespace Ct1SentEkReceived

/-- `Ct1SentEkReceived::send_ct2` (`src/v1/unchunked/send_ct.rs:177–195`). -/
def send_ct2 (K : MlKem) {Au : AuthApi} (self : Ct1SentEkReceived Au) :
    Except StatesPanic (Ct2Sent Au × Ciphertext2 × Mac) := do
  let ct2 ← encaps2 K self.ek self.es
  let ct1Full := self.ct1 ++ ct2
  let mac ← Au.mac_ct self.auth self.epoch ct1Full
  .ok ({ epoch := self.epoch, auth := self.auth }, ct2, mac)

def into_pb {Au : AuthApi} (self : Ct1SentEkReceived Au) : V1State.Unchunked.Ct1SentEkReceived :=
  { epoch := self.epoch, auth := some (Au.into_pb self.auth),
    es := self.es, ek := self.ek, ct1 := self.ct1 }

def from_pb (Au : AuthApi) (pb : V1State.Unchunked.Ct1SentEkReceived) :
    StatesResult (Ct1SentEkReceived Au) :=
  if pb.es.length == ENCAPSULATION_STATE_SIZE &&
     pb.ct1.length == CIPHERTEXT1_SIZE &&
     pb.ek.length == ENCAPSULATION_KEY_SIZE then
    match pb.auth with
    | none => .error (.err .stateDecode)
    | some a =>
      .ok { epoch := pb.epoch, auth := Au.from_pb a, es := pb.es, ek := pb.ek, ct1 := pb.ct1 }
  else
    .error (.err .stateDecode)

end Ct1SentEkReceived

namespace Ct2Sent

/-- `Ct2Sent::recv_next_epoch` (`src/v1/unchunked/send_ct.rs:201–208`). -/
def recv_next_epoch {Au : AuthApi} (self : Ct2Sent Au) (nextEpoch : Epoch) :
    Except StatesPanic (SendEk.KeysUnsampled Au) :=
  if self.epoch == BitVec.allOnes 64 then
    .error .unchunkedRecvNextEpochOverflow
  else
    let next := self.epoch + 1#64
    if next != nextEpoch then
      .error (.unchunkedRecvNextEpochMismatch next nextEpoch)
    else
      .ok { epoch := next, auth := self.auth }

def into_pb {Au : AuthApi} (self : Ct2Sent Au) : V1State.Unchunked.Ct2Sent :=
  { epoch := self.epoch, auth := some (Au.into_pb self.auth) }

def from_pb (Au : AuthApi) (pb : V1State.Unchunked.Ct2Sent) : StatesResult (Ct2Sent Au) :=
  match pb.auth with
  | none => .error (.err .stateDecode)
  | some a => .ok { epoch := pb.epoch, auth := Au.from_pb a }

end Ct2Sent

end SendCt

end Unchunked

end CryptoVerification.LibsignalSpqrV1
