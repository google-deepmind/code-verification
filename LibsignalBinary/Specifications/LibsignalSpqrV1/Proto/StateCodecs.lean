/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto.Codecs

/-!
# SPQR V1: Unchunked/Chunked State Codecs and Top-Level Entry Points

**Trusted in part.** See `Computational/docs/TRUSTED_BASE.md`. Part 4 of `LibsignalSpqrV1/Proto.lean`: per-state `V1State.{Unchunked,Chunked,InnerState}` and `PqRatchetState` codecs plus top-level `Proto.{decodeState,encodeState,decodeV1Msg,encodeV1Msg}`.
-/

@[expose] public section

namespace CryptoVerification.LibsignalSpqrV1

namespace V1State.Unchunked
open Proto
def mergeField (m : V1State.Unchunked) (tag : BitVec 32) (wt : WireType) (bs : Bytes) (depth : Nat) :
    Except DecodeErr (V1State.Unchunked × Bytes) := do let bs' ← skipField wt tag bs depth; .ok (m, bs')
def decode (bs : Bytes) : Except DecodeErr V1State.Unchunked := decodeTopLevelMessage mergeField bs
def encodeRaw (_ : V1State.Unchunked) : Bytes := []
def encodedLen (_ : V1State.Unchunked) : Nat := 0
def encode (m : V1State.Unchunked) : Bytes := encodeRaw m

namespace KeysUnsampled
def mergeField (m : KeysUnsampled) (tag : BitVec 32) (wt : WireType) (bs : Bytes) (depth : Nat) : Except DecodeErr (KeysUnsampled × Bytes) := do
  if tag == 1#32 then let (v, bs') ← mergeUint64 wt bs; .ok ({ m with epoch := v }, bs')
  else if tag == 2#32 then let (v, bs') ← mergeOptMessage ProtoAuthenticator.mergeField wt m.auth bs depth; .ok ({ m with auth := v }, bs')
  else let bs' ← skipField wt tag bs depth; .ok (m, bs')
def decode (bs : Bytes) : Except DecodeErr KeysUnsampled := decodeTopLevelMessage mergeField bs
def encodeRaw (m : KeysUnsampled) : Bytes := encodeUint64Field 1#32 m.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 m.auth
def encodedLen (m : KeysUnsampled) : Nat := (encodeRaw m).length
end KeysUnsampled

namespace HeaderSent
def mergeField (m : HeaderSent) (tag : BitVec 32) (wt : WireType) (bs : Bytes) (depth : Nat) : Except DecodeErr (HeaderSent × Bytes) := do
  if tag == 1#32 then let (v, bs') ← mergeUint64 wt bs; .ok ({ m with epoch := v }, bs')
  else if tag == 2#32 then let (v, bs') ← mergeOptMessage ProtoAuthenticator.mergeField wt m.auth bs depth; .ok ({ m with auth := v }, bs')
  else if tag == 3#32 then let (v, bs') ← mergeBytes wt bs; .ok ({ m with ek := v }, bs')
  else if tag == 4#32 then let (v, bs') ← mergeBytes wt bs; .ok ({ m with dk := v }, bs')
  else let bs' ← skipField wt tag bs depth; .ok (m, bs')
def decode (bs : Bytes) : Except DecodeErr HeaderSent := decodeTopLevelMessage mergeField bs
def encodeRaw (m : HeaderSent) : Bytes := encodeUint64Field 1#32 m.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 m.auth ++ encodeBytesField 3#32 m.ek ++ encodeBytesField 4#32 m.dk
def encodedLen (m : HeaderSent) : Nat := (encodeRaw m).length
end HeaderSent

namespace EkSent
def mergeField (m : EkSent) (tag : BitVec 32) (wt : WireType) (bs : Bytes) (depth : Nat) : Except DecodeErr (EkSent × Bytes) := do
  if tag == 1#32 then let (v, bs') ← mergeUint64 wt bs; .ok ({ m with epoch := v }, bs')
  else if tag == 2#32 then let (v, bs') ← mergeOptMessage ProtoAuthenticator.mergeField wt m.auth bs depth; .ok ({ m with auth := v }, bs')
  else if tag == 3#32 then let (v, bs') ← mergeBytes wt bs; .ok ({ m with dk := v }, bs')
  else let bs' ← skipField wt tag bs depth; .ok (m, bs')
def decode (bs : Bytes) : Except DecodeErr EkSent := decodeTopLevelMessage mergeField bs
def encodeRaw (m : EkSent) : Bytes := encodeUint64Field 1#32 m.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 m.auth ++ encodeBytesField 3#32 m.dk
def encodedLen (m : EkSent) : Nat := (encodeRaw m).length
end EkSent

namespace EkSentCt1Received
def mergeField (m : EkSentCt1Received) (tag : BitVec 32) (wt : WireType) (bs : Bytes) (depth : Nat) : Except DecodeErr (EkSentCt1Received × Bytes) := do
  if tag == 1#32 then let (v, bs') ← mergeUint64 wt bs; .ok ({ m with epoch := v }, bs')
  else if tag == 2#32 then let (v, bs') ← mergeOptMessage ProtoAuthenticator.mergeField wt m.auth bs depth; .ok ({ m with auth := v }, bs')
  else if tag == 3#32 then let (v, bs') ← mergeBytes wt bs; .ok ({ m with dk := v }, bs')
  else if tag == 4#32 then let (v, bs') ← mergeBytes wt bs; .ok ({ m with ct1 := v }, bs')
  else let bs' ← skipField wt tag bs depth; .ok (m, bs')
def decode (bs : Bytes) : Except DecodeErr EkSentCt1Received := decodeTopLevelMessage mergeField bs
def encodeRaw (m : EkSentCt1Received) : Bytes := encodeUint64Field 1#32 m.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 m.auth ++ encodeBytesField 3#32 m.dk ++ encodeBytesField 4#32 m.ct1
def encodedLen (m : EkSentCt1Received) : Nat := (encodeRaw m).length
end EkSentCt1Received

namespace NoHeaderReceived
def mergeField (m : NoHeaderReceived) (tag : BitVec 32) (wt : WireType) (bs : Bytes) (depth : Nat) : Except DecodeErr (NoHeaderReceived × Bytes) := do
  if tag == 1#32 then let (v, bs') ← mergeUint64 wt bs; .ok ({ m with epoch := v }, bs')
  else if tag == 2#32 then let (v, bs') ← mergeOptMessage ProtoAuthenticator.mergeField wt m.auth bs depth; .ok ({ m with auth := v }, bs')
  else let bs' ← skipField wt tag bs depth; .ok (m, bs')
def decode (bs : Bytes) : Except DecodeErr NoHeaderReceived := decodeTopLevelMessage mergeField bs
def encodeRaw (m : NoHeaderReceived) : Bytes := encodeUint64Field 1#32 m.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 m.auth
def encodedLen (m : NoHeaderReceived) : Nat := (encodeRaw m).length
end NoHeaderReceived

namespace HeaderReceived
def mergeField (m : HeaderReceived) (tag : BitVec 32) (wt : WireType) (bs : Bytes) (depth : Nat) : Except DecodeErr (HeaderReceived × Bytes) := do
  if tag == 1#32 then let (v, bs') ← mergeUint64 wt bs; .ok ({ m with epoch := v }, bs')
  else if tag == 2#32 then let (v, bs') ← mergeOptMessage ProtoAuthenticator.mergeField wt m.auth bs depth; .ok ({ m with auth := v }, bs')
  else if tag == 3#32 then let (v, bs') ← mergeBytes wt bs; .ok ({ m with hdr := v }, bs')
  else let bs' ← skipField wt tag bs depth; .ok (m, bs')
def decode (bs : Bytes) : Except DecodeErr HeaderReceived := decodeTopLevelMessage mergeField bs
def encodeRaw (m : HeaderReceived) : Bytes := encodeUint64Field 1#32 m.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 m.auth ++ encodeBytesField 3#32 m.hdr
def encodedLen (m : HeaderReceived) : Nat := (encodeRaw m).length
end HeaderReceived

namespace EkReceived
def mergeField (m : EkReceived) (tag : BitVec 32) (wt : WireType) (bs : Bytes) (depth : Nat) : Except DecodeErr (EkReceived × Bytes) := do
  if tag == 1#32 then let (v, bs') ← mergeUint64 wt bs; .ok ({ m with epoch := v }, bs')
  else if tag == 2#32 then let (v, bs') ← mergeOptMessage ProtoAuthenticator.mergeField wt m.auth bs depth; .ok ({ m with auth := v }, bs')
  else if tag == 3#32 then let (v, bs') ← mergeBytes wt bs; .ok ({ m with hdr := v }, bs')
  else if tag == 4#32 then let (v, bs') ← mergeBytes wt bs; .ok ({ m with ek := v }, bs')
  else let bs' ← skipField wt tag bs depth; .ok (m, bs')
def decode (bs : Bytes) : Except DecodeErr EkReceived := decodeTopLevelMessage mergeField bs
def encodeRaw (m : EkReceived) : Bytes := encodeUint64Field 1#32 m.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 m.auth ++ encodeBytesField 3#32 m.hdr ++ encodeBytesField 4#32 m.ek
def encodedLen (m : EkReceived) : Nat := (encodeRaw m).length
end EkReceived

namespace Ct1Sent
def mergeField (m : Ct1Sent) (tag : BitVec 32) (wt : WireType) (bs : Bytes) (depth : Nat) : Except DecodeErr (Ct1Sent × Bytes) := do
  if tag == 1#32 then let (v, bs') ← mergeUint64 wt bs; .ok ({ m with epoch := v }, bs')
  else if tag == 2#32 then let (v, bs') ← mergeOptMessage ProtoAuthenticator.mergeField wt m.auth bs depth; .ok ({ m with auth := v }, bs')
  else if tag == 3#32 then let (v, bs') ← mergeBytes wt bs; .ok ({ m with hdr := v }, bs')
  else if tag == 4#32 then let (v, bs') ← mergeBytes wt bs; .ok ({ m with es := v }, bs')
  else if tag == 5#32 then let (v, bs') ← mergeBytes wt bs; .ok ({ m with ct1 := v }, bs')
  else let bs' ← skipField wt tag bs depth; .ok (m, bs')
def decode (bs : Bytes) : Except DecodeErr Ct1Sent := decodeTopLevelMessage mergeField bs
def encodeRaw (m : Ct1Sent) : Bytes := encodeUint64Field 1#32 m.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 m.auth ++ encodeBytesField 3#32 m.hdr ++ encodeBytesField 4#32 m.es ++ encodeBytesField 5#32 m.ct1
def encodedLen (m : Ct1Sent) : Nat := (encodeRaw m).length
end Ct1Sent

namespace Ct1SentEkReceived
def mergeField (m : Ct1SentEkReceived) (tag : BitVec 32) (wt : WireType) (bs : Bytes) (depth : Nat) : Except DecodeErr (Ct1SentEkReceived × Bytes) := do
  if tag == 1#32 then let (v, bs') ← mergeUint64 wt bs; .ok ({ m with epoch := v }, bs')
  else if tag == 2#32 then let (v, bs') ← mergeOptMessage ProtoAuthenticator.mergeField wt m.auth bs depth; .ok ({ m with auth := v }, bs')
  else if tag == 3#32 then let (v, bs') ← mergeBytes wt bs; .ok ({ m with es := v }, bs')
  else if tag == 4#32 then let (v, bs') ← mergeBytes wt bs; .ok ({ m with ek := v }, bs')
  else if tag == 5#32 then let (v, bs') ← mergeBytes wt bs; .ok ({ m with ct1 := v }, bs')
  else let bs' ← skipField wt tag bs depth; .ok (m, bs')
def decode (bs : Bytes) : Except DecodeErr Ct1SentEkReceived := decodeTopLevelMessage mergeField bs
def encodeRaw (m : Ct1SentEkReceived) : Bytes := encodeUint64Field 1#32 m.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 m.auth ++ encodeBytesField 3#32 m.es ++ encodeBytesField 4#32 m.ek ++ encodeBytesField 5#32 m.ct1
def encodedLen (m : Ct1SentEkReceived) : Nat := (encodeRaw m).length
end Ct1SentEkReceived

namespace Ct2Sent
def mergeField (m : Ct2Sent) (tag : BitVec 32) (wt : WireType) (bs : Bytes) (depth : Nat) : Except DecodeErr (Ct2Sent × Bytes) := do
  if tag == 1#32 then let (v, bs') ← mergeUint64 wt bs; .ok ({ m with epoch := v }, bs')
  else if tag == 2#32 then let (v, bs') ← mergeOptMessage ProtoAuthenticator.mergeField wt m.auth bs depth; .ok ({ m with auth := v }, bs')
  else let bs' ← skipField wt tag bs depth; .ok (m, bs')
def decode (bs : Bytes) : Except DecodeErr Ct2Sent := decodeTopLevelMessage mergeField bs
def encodeRaw (m : Ct2Sent) : Bytes := encodeUint64Field 1#32 m.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 m.auth
def encodedLen (m : Ct2Sent) : Nat := (encodeRaw m).length
end Ct2Sent
end V1State.Unchunked

namespace V1State.Chunked
open Proto
namespace KeysUnsampled
def mergeField (m : KeysUnsampled) (tag : BitVec 32) (wt : WireType) (bs : Bytes) (depth : Nat) : Except DecodeErr (KeysUnsampled × Bytes) := do
  if tag == 1#32 then let (v, bs') ← mergeOptMessage Unchunked.KeysUnsampled.mergeField wt m.uc bs depth; .ok ({ m with uc := v }, bs') else let bs' ← skipField wt tag bs depth; .ok (m, bs')
def decode (bs : Bytes) : Except DecodeErr KeysUnsampled := decodeTopLevelMessage mergeField bs
def encodeRaw (m : KeysUnsampled) : Bytes := encodeOptMessage Unchunked.KeysUnsampled.encodeRaw 1#32 m.uc
end KeysUnsampled

namespace KeysSampled
def mergeField (m : KeysSampled) (tag : BitVec 32) (wt : WireType) (bs : Bytes) (depth : Nat) : Except DecodeErr (KeysSampled × Bytes) := do
  if tag == 1#32 then let (v, bs') ← mergeOptMessage Unchunked.HeaderSent.mergeField wt m.uc bs depth; .ok ({ m with uc := v }, bs')
  else if tag == 2#32 then let (v, bs') ← mergeOptMessage PolynomialEncoder.mergeField wt m.sendingHdr bs depth; .ok ({ m with sendingHdr := v }, bs')
  else let bs' ← skipField wt tag bs depth; .ok (m, bs')
def decode (bs : Bytes) : Except DecodeErr KeysSampled := decodeTopLevelMessage mergeField bs
def encodeRaw (m : KeysSampled) : Bytes := encodeOptMessage Unchunked.HeaderSent.encodeRaw 1#32 m.uc ++ encodeOptMessage PolynomialEncoder.encodeRaw 2#32 m.sendingHdr
end KeysSampled

namespace HeaderSent
def mergeField (m : HeaderSent) (tag : BitVec 32) (wt : WireType) (bs : Bytes) (depth : Nat) : Except DecodeErr (HeaderSent × Bytes) := do
  if tag == 1#32 then let (v, bs') ← mergeOptMessage Unchunked.EkSent.mergeField wt m.uc bs depth; .ok ({ m with uc := v }, bs')
  else if tag == 2#32 then let (v, bs') ← mergeOptMessage PolynomialEncoder.mergeField wt m.sendingEk bs depth; .ok ({ m with sendingEk := v }, bs')
  else if tag == 3#32 then let (v, bs') ← mergeOptMessage PolynomialDecoder.mergeField wt m.receivingCt1 bs depth; .ok ({ m with receivingCt1 := v }, bs')
  else let bs' ← skipField wt tag bs depth; .ok (m, bs')
def decode (bs : Bytes) : Except DecodeErr HeaderSent := decodeTopLevelMessage mergeField bs
def encodeRaw (m : HeaderSent) : Bytes := encodeOptMessage Unchunked.EkSent.encodeRaw 1#32 m.uc ++ encodeOptMessage PolynomialEncoder.encodeRaw 2#32 m.sendingEk ++ encodeOptMessage PolynomialDecoder.encodeRaw 3#32 m.receivingCt1
def encodedLen (m : HeaderSent) : Nat := (encodeRaw m).length
end HeaderSent

namespace Ct1Received
def mergeField (m : Ct1Received) (tag : BitVec 32) (wt : WireType) (bs : Bytes) (depth : Nat) : Except DecodeErr (Ct1Received × Bytes) := do
  if tag == 1#32 then let (v, bs') ← mergeOptMessage Unchunked.EkSentCt1Received.mergeField wt m.uc bs depth; .ok ({ m with uc := v }, bs')
  else if tag == 2#32 then let (v, bs') ← mergeOptMessage PolynomialEncoder.mergeField wt m.sendingEk bs depth; .ok ({ m with sendingEk := v }, bs')
  else let bs' ← skipField wt tag bs depth; .ok (m, bs')
def decode (bs : Bytes) : Except DecodeErr Ct1Received := decodeTopLevelMessage mergeField bs
def encodeRaw (m : Ct1Received) : Bytes := encodeOptMessage Unchunked.EkSentCt1Received.encodeRaw 1#32 m.uc ++ encodeOptMessage PolynomialEncoder.encodeRaw 2#32 m.sendingEk
end Ct1Received

namespace EkSentCt1Received
def mergeField (m : EkSentCt1Received) (tag : BitVec 32) (wt : WireType) (bs : Bytes) (depth : Nat) : Except DecodeErr (EkSentCt1Received × Bytes) := do
  if tag == 1#32 then let (v, bs') ← mergeOptMessage Unchunked.EkSentCt1Received.mergeField wt m.uc bs depth; .ok ({ m with uc := v }, bs')
  else if tag == 3#32 then let (v, bs') ← mergeOptMessage PolynomialDecoder.mergeField wt m.receivingCt2 bs depth; .ok ({ m with receivingCt2 := v }, bs')
  else let bs' ← skipField wt tag bs depth; .ok (m, bs')
def decode (bs : Bytes) : Except DecodeErr EkSentCt1Received := decodeTopLevelMessage mergeField bs
def encodeRaw (m : EkSentCt1Received) : Bytes := encodeOptMessage Unchunked.EkSentCt1Received.encodeRaw 1#32 m.uc ++ encodeOptMessage PolynomialDecoder.encodeRaw 3#32 m.receivingCt2
end EkSentCt1Received

namespace NoHeaderReceived
def mergeField (m : NoHeaderReceived) (tag : BitVec 32) (wt : WireType) (bs : Bytes) (depth : Nat) : Except DecodeErr (NoHeaderReceived × Bytes) := do
  if tag == 1#32 then let (v, bs') ← mergeOptMessage Unchunked.NoHeaderReceived.mergeField wt m.uc bs depth; .ok ({ m with uc := v }, bs')
  else if tag == 2#32 then let (v, bs') ← mergeOptMessage PolynomialDecoder.mergeField wt m.receivingHdr bs depth; .ok ({ m with receivingHdr := v }, bs')
  else let bs' ← skipField wt tag bs depth; .ok (m, bs')
def decode (bs : Bytes) : Except DecodeErr NoHeaderReceived := decodeTopLevelMessage mergeField bs
def encodeRaw (m : NoHeaderReceived) : Bytes := encodeOptMessage Unchunked.NoHeaderReceived.encodeRaw 1#32 m.uc ++ encodeOptMessage PolynomialDecoder.encodeRaw 2#32 m.receivingHdr
end NoHeaderReceived

namespace HeaderReceived
def mergeField (m : HeaderReceived) (tag : BitVec 32) (wt : WireType) (bs : Bytes) (depth : Nat) : Except DecodeErr (HeaderReceived × Bytes) := do
  if tag == 1#32 then let (v, bs') ← mergeOptMessage Unchunked.HeaderReceived.mergeField wt m.uc bs depth; .ok ({ m with uc := v }, bs')
  else if tag == 2#32 then let (v, bs') ← mergeOptMessage PolynomialDecoder.mergeField wt m.receivingEk bs depth; .ok ({ m with receivingEk := v }, bs')
  else let bs' ← skipField wt tag bs depth; .ok (m, bs')
def decode (bs : Bytes) : Except DecodeErr HeaderReceived := decodeTopLevelMessage mergeField bs
def encodeRaw (m : HeaderReceived) : Bytes := encodeOptMessage Unchunked.HeaderReceived.encodeRaw 1#32 m.uc ++ encodeOptMessage PolynomialDecoder.encodeRaw 2#32 m.receivingEk
end HeaderReceived

namespace Ct1Sampled
def mergeField (m : Ct1Sampled) (tag : BitVec 32) (wt : WireType) (bs : Bytes) (depth : Nat) : Except DecodeErr (Ct1Sampled × Bytes) := do
  if tag == 1#32 then let (v, bs') ← mergeOptMessage Unchunked.Ct1Sent.mergeField wt m.uc bs depth; .ok ({ m with uc := v }, bs')
  else if tag == 2#32 then let (v, bs') ← mergeOptMessage PolynomialEncoder.mergeField wt m.sendingCt1 bs depth; .ok ({ m with sendingCt1 := v }, bs')
  else if tag == 3#32 then let (v, bs') ← mergeOptMessage PolynomialDecoder.mergeField wt m.receivingEk bs depth; .ok ({ m with receivingEk := v }, bs')
  else let bs' ← skipField wt tag bs depth; .ok (m, bs')
def decode (bs : Bytes) : Except DecodeErr Ct1Sampled := decodeTopLevelMessage mergeField bs
def encodeRaw (m : Ct1Sampled) : Bytes := encodeOptMessage Unchunked.Ct1Sent.encodeRaw 1#32 m.uc ++ encodeOptMessage PolynomialEncoder.encodeRaw 2#32 m.sendingCt1 ++ encodeOptMessage PolynomialDecoder.encodeRaw 3#32 m.receivingEk
def encodedLen (m : Ct1Sampled) : Nat := (encodeRaw m).length
end Ct1Sampled

namespace EkReceivedCt1Sampled
def mergeField (m : EkReceivedCt1Sampled) (tag : BitVec 32) (wt : WireType) (bs : Bytes) (depth : Nat) : Except DecodeErr (EkReceivedCt1Sampled × Bytes) := do
  if tag == 1#32 then let (v, bs') ← mergeOptMessage Unchunked.Ct1SentEkReceived.mergeField wt m.uc bs depth; .ok ({ m with uc := v }, bs')
  else if tag == 2#32 then let (v, bs') ← mergeOptMessage PolynomialEncoder.mergeField wt m.sendingCt1 bs depth; .ok ({ m with sendingCt1 := v }, bs')
  else let bs' ← skipField wt tag bs depth; .ok (m, bs')
def decode (bs : Bytes) : Except DecodeErr EkReceivedCt1Sampled := decodeTopLevelMessage mergeField bs
def encodeRaw (m : EkReceivedCt1Sampled) : Bytes := encodeOptMessage Unchunked.Ct1SentEkReceived.encodeRaw 1#32 m.uc ++ encodeOptMessage PolynomialEncoder.encodeRaw 2#32 m.sendingCt1
end EkReceivedCt1Sampled

namespace Ct1Acknowledged
def mergeField (m : Ct1Acknowledged) (tag : BitVec 32) (wt : WireType) (bs : Bytes) (depth : Nat) : Except DecodeErr (Ct1Acknowledged × Bytes) := do
  if tag == 1#32 then let (v, bs') ← mergeOptMessage Unchunked.Ct1Sent.mergeField wt m.uc bs depth; .ok ({ m with uc := v }, bs')
  else if tag == 2#32 then let (v, bs') ← mergeOptMessage PolynomialDecoder.mergeField wt m.receivingEk bs depth; .ok ({ m with receivingEk := v }, bs')
  else let bs' ← skipField wt tag bs depth; .ok (m, bs')
def decode (bs : Bytes) : Except DecodeErr Ct1Acknowledged := decodeTopLevelMessage mergeField bs
def encodeRaw (m : Ct1Acknowledged) : Bytes := encodeOptMessage Unchunked.Ct1Sent.encodeRaw 1#32 m.uc ++ encodeOptMessage PolynomialDecoder.encodeRaw 2#32 m.receivingEk
end Ct1Acknowledged

namespace Ct2Sampled
def mergeField (m : Ct2Sampled) (tag : BitVec 32) (wt : WireType) (bs : Bytes) (depth : Nat) : Except DecodeErr (Ct2Sampled × Bytes) := do
  if tag == 1#32 then let (v, bs') ← mergeOptMessage Unchunked.Ct2Sent.mergeField wt m.uc bs depth; .ok ({ m with uc := v }, bs')
  else if tag == 2#32 then let (v, bs') ← mergeOptMessage PolynomialEncoder.mergeField wt m.sendingCt2 bs depth; .ok ({ m with sendingCt2 := v }, bs')
  else let bs' ← skipField wt tag bs depth; .ok (m, bs')
def decode (bs : Bytes) : Except DecodeErr Ct2Sampled := decodeTopLevelMessage mergeField bs
def encodeRaw (m : Ct2Sampled) : Bytes := encodeOptMessage Unchunked.Ct2Sent.encodeRaw 1#32 m.uc ++ encodeOptMessage PolynomialEncoder.encodeRaw 2#32 m.sendingCt2
end Ct2Sampled
end V1State.Chunked

namespace V1State.InnerState
open Proto in
def merge (cur : Option V1State.InnerState) (tag : BitVec 32) (wt : WireType) (bs : Bytes) (depth : Nat) :
    Except DecodeErr (Option V1State.InnerState × Bytes) := do
  if tag == 1#32 then
    let (v, bs') ← mergeMessage Chunked.KeysUnsampled.mergeField wt (match cur with | some (.keysUnsampled v) => v | _ => default) bs depth; .ok (some (.keysUnsampled v), bs')
  else if tag == 2#32 then
    let (v, bs') ← mergeMessage Chunked.KeysSampled.mergeField wt (match cur with | some (.keysSampled v) => v | _ => default) bs depth; .ok (some (.keysSampled v), bs')
  else if tag == 3#32 then
    let (v, bs') ← mergeMessage Chunked.HeaderSent.mergeField wt (match cur with | some (.headerSent v) => v | _ => default) bs depth; .ok (some (.headerSent v), bs')
  else if tag == 4#32 then
    let (v, bs') ← mergeMessage Chunked.Ct1Received.mergeField wt (match cur with | some (.ct1Received v) => v | _ => default) bs depth; .ok (some (.ct1Received v), bs')
  else if tag == 5#32 then
    let (v, bs') ← mergeMessage Chunked.EkSentCt1Received.mergeField wt (match cur with | some (.ekSentCt1Received v) => v | _ => default) bs depth; .ok (some (.ekSentCt1Received v), bs')
  else if tag == 6#32 then
    let (v, bs') ← mergeMessage Chunked.NoHeaderReceived.mergeField wt (match cur with | some (.noHeaderReceived v) => v | _ => default) bs depth; .ok (some (.noHeaderReceived v), bs')
  else if tag == 7#32 then
    let (v, bs') ← mergeMessage Chunked.HeaderReceived.mergeField wt (match cur with | some (.headerReceived v) => v | _ => default) bs depth; .ok (some (.headerReceived v), bs')
  else if tag == 8#32 then
    let (v, bs') ← mergeMessage Chunked.Ct1Sampled.mergeField wt (match cur with | some (.ct1Sampled v) => v | _ => default) bs depth; .ok (some (.ct1Sampled v), bs')
  else if tag == 9#32 then
    let (v, bs') ← mergeMessage Chunked.EkReceivedCt1Sampled.mergeField wt (match cur with | some (.ekReceivedCt1Sampled v) => v | _ => default) bs depth; .ok (some (.ekReceivedCt1Sampled v), bs')
  else if tag == 10#32 then
    let (v, bs') ← mergeMessage Chunked.Ct1Acknowledged.mergeField wt (match cur with | some (.ct1Acknowledged v) => v | _ => default) bs depth; .ok (some (.ct1Acknowledged v), bs')
  else if tag == 11#32 then
    let (v, bs') ← mergeMessage Chunked.Ct2Sampled.mergeField wt (match cur with | some (.ct2Sampled v) => v | _ => default) bs depth; .ok (some (.ct2Sampled v), bs')
  else let bs' ← skipField wt tag bs depth; .ok (cur, bs')
def encode : V1State.InnerState → Bytes
  | .keysUnsampled v        => Proto.encodeMessage Chunked.KeysUnsampled.encodeRaw 1#32 v
  | .keysSampled v          => Proto.encodeMessage Chunked.KeysSampled.encodeRaw 2#32 v
  | .headerSent v           => Proto.encodeMessage Chunked.HeaderSent.encodeRaw 3#32 v
  | .ct1Received v          => Proto.encodeMessage Chunked.Ct1Received.encodeRaw 4#32 v
  | .ekSentCt1Received v    => Proto.encodeMessage Chunked.EkSentCt1Received.encodeRaw 5#32 v
  | .noHeaderReceived v     => Proto.encodeMessage Chunked.NoHeaderReceived.encodeRaw 6#32 v
  | .headerReceived v       => Proto.encodeMessage Chunked.HeaderReceived.encodeRaw 7#32 v
  | .ct1Sampled v           => Proto.encodeMessage Chunked.Ct1Sampled.encodeRaw 8#32 v
  | .ekReceivedCt1Sampled v => Proto.encodeMessage Chunked.EkReceivedCt1Sampled.encodeRaw 9#32 v
  | .ct1Acknowledged v      => Proto.encodeMessage Chunked.Ct1Acknowledged.encodeRaw 10#32 v
  | .ct2Sampled v           => Proto.encodeMessage Chunked.Ct2Sampled.encodeRaw 11#32 v
def encodedLen (is : V1State.InnerState) : Nat := (encode is).length
end V1State.InnerState

namespace V1State
open Proto in
def mergeField (m : V1State) (tag : BitVec 32) (wt : WireType) (bs : Bytes) (depth : Nat) :
    Except DecodeErr (V1State × Bytes) := do
  if tag ≥ 1#32 && tag ≤ 11#32 then
    let (is', bs') ← V1State.InnerState.merge m.innerState tag wt bs depth; .ok ({ m with innerState := is' }, bs')
  else let bs' ← skipField wt tag bs depth; .ok (m, bs')
def merge (m : V1State) (bs : Bytes) : Except DecodeErr V1State := Proto.mergeTopLevelMessage mergeField m bs
def decode (bs : Bytes) : Except DecodeErr V1State := Proto.decodeTopLevelMessage mergeField bs
def encodeRaw (m : V1State) : Bytes := match m.innerState with | none => [] | some is => V1State.InnerState.encode is
def encodedLen (m : V1State) : Nat := (encodeRaw m).length
def encode (m : V1State) : Bytes := encodeRaw m
end V1State

namespace PqRatchetState.Inner
open Proto in
def merge (cur : Option PqRatchetState.Inner) (tag : BitVec 32) (wt : WireType) (bs : Bytes) (depth : Nat) :
    Except DecodeErr (Option PqRatchetState.Inner × Bytes) := do
  if tag == 3#32 then
    let prev := match cur with | some (.v1 v) => v | none => default
    let (v, bs') ← mergeMessage V1State.mergeField wt prev bs depth; .ok (some (.v1 v), bs')
  else let bs' ← skipField wt tag bs depth; .ok (cur, bs')
def encode : PqRatchetState.Inner → Bytes | .v1 v => Proto.encodeMessage V1State.encodeRaw 3#32 v
def encodedLen (i : PqRatchetState.Inner) : Nat := (encode i).length
end PqRatchetState.Inner

namespace PqRatchetState
open Proto in
def mergeField (m : PqRatchetState) (tag : BitVec 32) (wt : WireType) (bs : Bytes) (depth : Nat) :
    Except DecodeErr (PqRatchetState × Bytes) := do
  if tag == 1#32 then
    let (v, bs') ← mergeOptMessage VersionNegotiationPB.mergeField wt m.versionNegotiation bs depth
    .ok ({ m with versionNegotiation := v }, bs')
  else if tag == 2#32 then
    let (v, bs') ← mergeOptMessage ChainPB.mergeField wt m.chain bs depth
    .ok ({ m with chain := v }, bs')
  else if tag == 3#32 then
    let (v, bs') ← PqRatchetState.Inner.merge m.inner tag wt bs depth
    .ok ({ m with inner := v }, bs')
  else let bs' ← skipField wt tag bs depth; .ok (m, bs')
def merge (m : PqRatchetState) (bs : Bytes) : Except DecodeErr PqRatchetState := Proto.mergeTopLevelMessage mergeField m bs
def decode (bs : Bytes) : Except DecodeErr PqRatchetState := Proto.decodeTopLevelMessage mergeField bs
def encodeRaw (m : PqRatchetState) : Bytes :=
  Proto.encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 m.versionNegotiation ++
  Proto.encodeOptMessage ChainPB.encodeRaw 2#32 m.chain ++
  match m.inner with | none => [] | some i => PqRatchetState.Inner.encode i
def encodedLen (m : PqRatchetState) : Nat := (encodeRaw m).length
def encode (m : PqRatchetState) : Bytes := encodeRaw m
end PqRatchetState

/-! ## 4. Top-level Protobuf decoder/encoder entry points (`namespace Proto`) -/

namespace Proto

/-- `PqRatchetState::decode` (`src/lib.rs:503`). -/
def decodeState (bs : Bytes) : Except DecodeErr PqRatchetState := PqRatchetState.decode bs

/-- `spqr::decode_state` (`src/lib.rs:495–505`): returns default `PqRatchetState` on `[]`, and maps
any decode error to `Error::StateDecode`. -/
def spqrDecodeState (bs : Bytes) : Except Error PqRatchetState :=
  if bs.isEmpty then .ok { versionNegotiation := none, chain := none, inner := none }
  else match PqRatchetState.decode bs with | .ok st => .ok st | .error _ => .error .stateDecode

/-- `PqRatchetState::encode_to_vec`. -/
def encodeState (s : PqRatchetState) : Bytes := PqRatchetState.encode s

end Proto

abbrev spqrDecodeState := Proto.spqrDecodeState

end CryptoVerification.LibsignalSpqrV1
