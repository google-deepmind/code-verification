/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Specifications.LibsignalSpqrV1.GF16
public import LibsignalBinary.Specifications.LibsignalSpqrV1.ProtoPB
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Auth
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Top
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `V1State` & `PqRatchetState` Protobuf Ownership (`LibsignalBinary.Proofs.Spqr.ProtoPBDefs`)

Exact binary representation predicates for `spqr::proto::pq_ratchet::V1State` (`0xe0` B),
`spqr::proto::pq_ratchet::PqRatchetState` (`0x160` B), `Result<PqRatchetState, spqr::Error>`,
and all nested `unchunked::*` / `chunked::*` protobuf structs in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoPBDefs

open Arm64
open AtomSep (
  SepProp Dfrac ptsTo ptsToU64
)
open CryptoVerification.LibsignalSpqrV1 (
  Error GF16 Point Poly Pt SortedSetPt PolynomialError
  PolyEncoder ProtoPolynomialEncoder PolyDecoder ProtoPolynomialDecoder
  ProtoAuthenticator PolynomialEncoder PolynomialDecoder
  V1State PqRatchetState
  pbToProtoPolyEncoder pbToProtoPolyDecoder
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord
  SpqrByteVecOwn ProtoAuthenticatorOwn
  ProtoPolyEncoderOwn ProtoPolyDecoderOwn
  OptChainPBOwn OptVersionNegotiationPBOwn SpqrErrorOwn
)

/-! ## 1. Niche Sentinel Words -/

/-- Rust niche sentinel `-2` (`0xffffffff_fffffffe`), used at `+0x00` for `None` of
`V1State.inner_state`, `Option<pqrpb::unchunked::{KeysUnsampled, NoHeaderReceived, Ct2Sent}>`,
and `Err` of `Result<PqRatchetState, spqr::Error>` (`spqr::decode_state`). -/
@[expose] def nicheMinus2Word : BitVec 64 :=
  0xfffffffffffffffe#64

/-- Rust niche sentinel `-3` (`0xffffffff_fffffffd`), used at `+0x80` of `PqRatchetState`
when `PqRatchetState.inner = none`. -/
@[expose] def nicheMinus3Word : BitVec 64 :=
  0xfffffffffffffffd#64

/-! ## 2. Leaf `Option` Wrappers (`Authenticator`, `PolynomialEncoder`, `PolynomialDecoder`) -/

/-- `Option<pqrpb::Authenticator>` (`0x30 = 48` B, align `8`; `-1` niche at `+0x00`). -/
@[expose] def OptProtoAuthenticatorOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (opt : Option ProtoAuthenticator) : SepProp :=
  match opt with
  | none =>
    ∃ₛ tail : List (BitVec 8),
      ⌜ptr.toNat + 0x30 ≤ 2 ^ 64 ∧ tail.length = 40⌝ ∗
      ptsToU64 ptr dq vecNoneNicheWord ∗
      ptsTo (ptr + 8#64) dq tail
  | some a => ProtoAuthenticatorOwn block ptr dq a

/-- `pqrpb::PolynomialEncoder` (`0x38 = 56` B, align `8`), bridged via `pbToProtoPolyEncoder`. -/
@[expose] def PolynomialEncoderPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (pb : PolynomialEncoder) : SepProp :=
  ProtoPolyEncoderOwn block ptr dq (pbToProtoPolyEncoder pb)

/-- `Option<pqrpb::PolynomialEncoder>` (`0x38 = 56` B, align `8`; `-1` niche at `+0x00`). -/
@[expose] def OptPolyEncoderPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (opt : Option PolynomialEncoder) : SepProp :=
  match opt with
  | none =>
    ∃ₛ tail : List (BitVec 8),
      ⌜ptr.toNat + 0x38 ≤ 2 ^ 64 ∧ tail.length = 48⌝ ∗
      ptsToU64 ptr dq vecNoneNicheWord ∗
      ptsTo (ptr + 8#64) dq tail
  | some pb => PolynomialEncoderPBOwn block ptr dq pb

/-- `pqrpb::PolynomialDecoder` (`0x28 = 40` B, align `8`), bridged via `pbToProtoPolyDecoder`. -/
@[expose] def PolynomialDecoderPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (pb : PolynomialDecoder) : SepProp :=
  ProtoPolyDecoderOwn block ptr dq (pbToProtoPolyDecoder pb)

/-- `Option<pqrpb::PolynomialDecoder>` (`0x28 = 40` B, align `8`; `-1` niche at `+0x00`). -/
@[expose] def OptPolyDecoderPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (opt : Option PolynomialDecoder) : SepProp :=
  match opt with
  | none =>
    ∃ₛ tail : List (BitVec 8),
      ⌜ptr.toNat + 0x28 ≤ 2 ^ 64 ∧ tail.length = 32⌝ ∗
      ptsToU64 ptr dq vecNoneNicheWord ∗
      ptsTo (ptr + 8#64) dq tail
  | some pb => PolynomialDecoderPBOwn block ptr dq pb

/-! ## 3. `pqrpb::v1_state::unchunked::*` Ownership Predicates -/

/-- `pqrpb::v1_state::unchunked::KeysUnsampled` (`0x38 = 56` B): `auth @ +0x00`, `epoch @ +0x30`. -/
@[expose] def UnchunkedKeysUnsampledPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (u : V1State.Unchunked.KeysUnsampled) : SepProp :=
  ⌜ptr.toNat + 0x38 ≤ 2 ^ 64⌝ ∗
  OptProtoAuthenticatorOwn block ptr dq u.auth ∗
  ptsToU64 (ptr + 0x30#64) dq u.epoch

/-- `Option<pqrpb::unchunked::KeysUnsampled>` (`0x38 = 56` B; `-2` niche at `+0x00`). -/
@[expose] def OptUnchunkedKeysUnsampledPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (opt : Option V1State.Unchunked.KeysUnsampled) : SepProp :=
  match opt with
  | none =>
    ∃ₛ tail : List (BitVec 8),
      ⌜ptr.toNat + 0x38 ≤ 2 ^ 64 ∧ tail.length = 48⌝ ∗
      ptsToU64 ptr dq nicheMinus2Word ∗
      ptsTo (ptr + 8#64) dq tail
  | some u => UnchunkedKeysUnsampledPBOwn block ptr dq u

/-- `pqrpb::v1_state::unchunked::HeaderSent` (`0x68 = 104` B):
`ek @ +0x00`, `dk @ +0x18`, `auth @ +0x30`, `epoch @ +0x60`. -/
@[expose] def UnchunkedHeaderSentPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (u : V1State.Unchunked.HeaderSent) : SepProp :=
  ⌜ptr.toNat + 0x68 ≤ 2 ^ 64⌝ ∗
  SpqrByteVecOwn block ptr dq u.ek ∗
  SpqrByteVecOwn block (ptr + 0x18#64) dq u.dk ∗
  OptProtoAuthenticatorOwn block (ptr + 0x30#64) dq u.auth ∗
  ptsToU64 (ptr + 0x60#64) dq u.epoch

/-- `Option<pqrpb::unchunked::HeaderSent>` (`0x68 = 104` B; `-1` niche at `+0x00`). -/
@[expose] def OptUnchunkedHeaderSentPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (opt : Option V1State.Unchunked.HeaderSent) : SepProp :=
  match opt with
  | none =>
    ∃ₛ tail : List (BitVec 8),
      ⌜ptr.toNat + 0x68 ≤ 2 ^ 64 ∧ tail.length = 96⌝ ∗
      ptsToU64 ptr dq vecNoneNicheWord ∗
      ptsTo (ptr + 8#64) dq tail
  | some u => UnchunkedHeaderSentPBOwn block ptr dq u

/-- `pqrpb::v1_state::unchunked::EkSent` (`0x50 = 80` B):
`dk @ +0x00`, `auth @ +0x18`, `epoch @ +0x48`. -/
@[expose] def UnchunkedEkSentPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (u : V1State.Unchunked.EkSent) : SepProp :=
  ⌜ptr.toNat + 0x50 ≤ 2 ^ 64⌝ ∗
  SpqrByteVecOwn block ptr dq u.dk ∗
  OptProtoAuthenticatorOwn block (ptr + 0x18#64) dq u.auth ∗
  ptsToU64 (ptr + 0x48#64) dq u.epoch

/-- `Option<pqrpb::unchunked::EkSent>` (`0x50 = 80` B; `-1` niche at `+0x00`). -/
@[expose] def OptUnchunkedEkSentPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (opt : Option V1State.Unchunked.EkSent) : SepProp :=
  match opt with
  | none =>
    ∃ₛ tail : List (BitVec 8),
      ⌜ptr.toNat + 0x50 ≤ 2 ^ 64 ∧ tail.length = 72⌝ ∗
      ptsToU64 ptr dq vecNoneNicheWord ∗
      ptsTo (ptr + 8#64) dq tail
  | some u => UnchunkedEkSentPBOwn block ptr dq u

/-- `pqrpb::v1_state::unchunked::EkSentCt1Received` (`0x68 = 104` B):
`dk @ +0x00`, `ct1 @ +0x18`, `auth @ +0x30`, `epoch @ +0x60`. -/
@[expose] def UnchunkedEkSentCt1ReceivedPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (u : V1State.Unchunked.EkSentCt1Received) : SepProp :=
  ⌜ptr.toNat + 0x68 ≤ 2 ^ 64⌝ ∗
  SpqrByteVecOwn block ptr dq u.dk ∗
  SpqrByteVecOwn block (ptr + 0x18#64) dq u.ct1 ∗
  OptProtoAuthenticatorOwn block (ptr + 0x30#64) dq u.auth ∗
  ptsToU64 (ptr + 0x60#64) dq u.epoch

/-- `Option<pqrpb::unchunked::EkSentCt1Received>` (`0x68 = 104` B; `-1` niche at `+0x00`). -/
@[expose] def OptUnchunkedEkSentCt1ReceivedPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (opt : Option V1State.Unchunked.EkSentCt1Received) : SepProp :=
  match opt with
  | none =>
    ∃ₛ tail : List (BitVec 8),
      ⌜ptr.toNat + 0x68 ≤ 2 ^ 64 ∧ tail.length = 96⌝ ∗
      ptsToU64 ptr dq vecNoneNicheWord ∗
      ptsTo (ptr + 8#64) dq tail
  | some u => UnchunkedEkSentCt1ReceivedPBOwn block ptr dq u

/-- `pqrpb::v1_state::unchunked::NoHeaderReceived` (`0x38 = 56` B):
`auth @ +0x00`, `epoch @ +0x30`. -/
@[expose] def UnchunkedNoHeaderReceivedPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (u : V1State.Unchunked.NoHeaderReceived) : SepProp :=
  ⌜ptr.toNat + 0x38 ≤ 2 ^ 64⌝ ∗
  OptProtoAuthenticatorOwn block ptr dq u.auth ∗
  ptsToU64 (ptr + 0x30#64) dq u.epoch

/-- `Option<pqrpb::unchunked::NoHeaderReceived>` (`0x38 = 56` B; `-2` niche at `+0x00`). -/
@[expose] def OptUnchunkedNoHeaderReceivedPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (opt : Option V1State.Unchunked.NoHeaderReceived) : SepProp :=
  match opt with
  | none =>
    ∃ₛ tail : List (BitVec 8),
      ⌜ptr.toNat + 0x38 ≤ 2 ^ 64 ∧ tail.length = 48⌝ ∗
      ptsToU64 ptr dq nicheMinus2Word ∗
      ptsTo (ptr + 8#64) dq tail
  | some u => UnchunkedNoHeaderReceivedPBOwn block ptr dq u

/-- `pqrpb::v1_state::unchunked::HeaderReceived` (`0x50 = 80` B):
`hdr @ +0x00`, `auth @ +0x18`, `epoch @ +0x48`. -/
@[expose] def UnchunkedHeaderReceivedPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (u : V1State.Unchunked.HeaderReceived) : SepProp :=
  ⌜ptr.toNat + 0x50 ≤ 2 ^ 64⌝ ∗
  SpqrByteVecOwn block ptr dq u.hdr ∗
  OptProtoAuthenticatorOwn block (ptr + 0x18#64) dq u.auth ∗
  ptsToU64 (ptr + 0x48#64) dq u.epoch

/-- `Option<pqrpb::unchunked::HeaderReceived>` (`0x50 = 80` B; `-1` niche at `+0x00`). -/
@[expose] def OptUnchunkedHeaderReceivedPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (opt : Option V1State.Unchunked.HeaderReceived) : SepProp :=
  match opt with
  | none =>
    ∃ₛ tail : List (BitVec 8),
      ⌜ptr.toNat + 0x50 ≤ 2 ^ 64 ∧ tail.length = 72⌝ ∗
      ptsToU64 ptr dq vecNoneNicheWord ∗
      ptsTo (ptr + 8#64) dq tail
  | some u => UnchunkedHeaderReceivedPBOwn block ptr dq u

/-- `pqrpb::v1_state::unchunked::Ct1Sent` (`0x80 = 128` B):
`hdr @ +0x00`, `es @ +0x18`, `ct1 @ +0x30`, `auth @ +0x48`, `epoch @ +0x78`. -/
@[expose] def UnchunkedCt1SentPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (u : V1State.Unchunked.Ct1Sent) : SepProp :=
  ⌜ptr.toNat + 0x80 ≤ 2 ^ 64⌝ ∗
  SpqrByteVecOwn block ptr dq u.hdr ∗
  SpqrByteVecOwn block (ptr + 0x18#64) dq u.es ∗
  SpqrByteVecOwn block (ptr + 0x30#64) dq u.ct1 ∗
  OptProtoAuthenticatorOwn block (ptr + 0x48#64) dq u.auth ∗
  ptsToU64 (ptr + 0x78#64) dq u.epoch

/-- `Option<pqrpb::unchunked::Ct1Sent>` (`0x80 = 128` B; `-1` niche at `+0x00`). -/
@[expose] def OptUnchunkedCt1SentPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (opt : Option V1State.Unchunked.Ct1Sent) : SepProp :=
  match opt with
  | none =>
    ∃ₛ tail : List (BitVec 8),
      ⌜ptr.toNat + 0x80 ≤ 2 ^ 64 ∧ tail.length = 120⌝ ∗
      ptsToU64 ptr dq vecNoneNicheWord ∗
      ptsTo (ptr + 8#64) dq tail
  | some u => UnchunkedCt1SentPBOwn block ptr dq u

/-- `pqrpb::v1_state::unchunked::Ct1SentEkReceived` (`0x80 = 128` B):
`es @ +0x00`, `ek @ +0x18`, `ct1 @ +0x30`, `auth @ +0x48`, `epoch @ +0x78`. -/
@[expose] def UnchunkedCt1SentEkReceivedPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (u : V1State.Unchunked.Ct1SentEkReceived) : SepProp :=
  ⌜ptr.toNat + 0x80 ≤ 2 ^ 64⌝ ∗
  SpqrByteVecOwn block ptr dq u.es ∗
  SpqrByteVecOwn block (ptr + 0x18#64) dq u.ek ∗
  SpqrByteVecOwn block (ptr + 0x30#64) dq u.ct1 ∗
  OptProtoAuthenticatorOwn block (ptr + 0x48#64) dq u.auth ∗
  ptsToU64 (ptr + 0x78#64) dq u.epoch

/-- `Option<pqrpb::unchunked::Ct1SentEkReceived>` (`0x80 = 128` B; `-1` niche at `+0x00`). -/
@[expose] def OptUnchunkedCt1SentEkReceivedPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (opt : Option V1State.Unchunked.Ct1SentEkReceived) : SepProp :=
  match opt with
  | none =>
    ∃ₛ tail : List (BitVec 8),
      ⌜ptr.toNat + 0x80 ≤ 2 ^ 64 ∧ tail.length = 120⌝ ∗
      ptsToU64 ptr dq vecNoneNicheWord ∗
      ptsTo (ptr + 8#64) dq tail
  | some u => UnchunkedCt1SentEkReceivedPBOwn block ptr dq u

/-- `pqrpb::v1_state::unchunked::Ct2Sent` (`0x38 = 56` B): `auth @ +0x00`, `epoch @ +0x30`. -/
@[expose] def UnchunkedCt2SentPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (u : V1State.Unchunked.Ct2Sent) : SepProp :=
  ⌜ptr.toNat + 0x38 ≤ 2 ^ 64⌝ ∗
  OptProtoAuthenticatorOwn block ptr dq u.auth ∗
  ptsToU64 (ptr + 0x30#64) dq u.epoch

/-- `Option<pqrpb::unchunked::Ct2Sent>` (`0x38 = 56` B; `-2` niche at `+0x00`). -/
@[expose] def OptUnchunkedCt2SentPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (opt : Option V1State.Unchunked.Ct2Sent) : SepProp :=
  match opt with
  | none =>
    ∃ₛ tail : List (BitVec 8),
      ⌜ptr.toNat + 0x38 ≤ 2 ^ 64 ∧ tail.length = 48⌝ ∗
      ptsToU64 ptr dq nicheMinus2Word ∗
      ptsTo (ptr + 8#64) dq tail
  | some u => UnchunkedCt2SentPBOwn block ptr dq u

/-! ## 4. `pqrpb::v1_state::chunked::*`, `V1State`, & `PqRatchetState` Ownership Predicates -/

/-- `pqrpb::v1_state::chunked::KeysUnsampled` (`0x38 = 56` B). -/
@[expose] def ChunkedKeysUnsampledPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (v : V1State.Chunked.KeysUnsampled) : SepProp :=
  OptUnchunkedKeysUnsampledPBOwn block ptr dq v.uc

/-- `pqrpb::v1_state::chunked::KeysSampled` (`0xa0 = 160` B):
`uc @ +0x00..+0x68`, `sendingHdr @ +0x68..+0xa0`. -/
@[expose] def ChunkedKeysSampledPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (v : V1State.Chunked.KeysSampled) : SepProp :=
  ⌜ptr.toNat + 0xa0 ≤ 2 ^ 64⌝ ∗
  OptUnchunkedHeaderSentPBOwn block ptr dq v.uc ∗
  OptPolyEncoderPBOwn block (ptr + 0x68#64) dq v.sendingHdr

/-- `pqrpb::v1_state::chunked::HeaderSent` (`0xb0 = 176` B):
`uc @ +0x00..+0x50`, `sendingEk @ +0x50..+0x88`, `receivingCt1 @ +0x88..+0xb0`. -/
@[expose] def ChunkedHeaderSentPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (v : V1State.Chunked.HeaderSent) : SepProp :=
  ⌜ptr.toNat + 0xb0 ≤ 2 ^ 64⌝ ∗
  OptUnchunkedEkSentPBOwn block ptr dq v.uc ∗
  OptPolyEncoderPBOwn block (ptr + 0x50#64) dq v.sendingEk ∗
  OptPolyDecoderPBOwn block (ptr + 0x88#64) dq v.receivingCt1

/-- `pqrpb::v1_state::chunked::Ct1Received` (`0xa0 = 160` B):
`uc @ +0x00..+0x68`, `sendingEk @ +0x68..+0xa0`. -/
@[expose] def ChunkedCt1ReceivedPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (v : V1State.Chunked.Ct1Received) : SepProp :=
  ⌜ptr.toNat + 0xa0 ≤ 2 ^ 64⌝ ∗
  OptUnchunkedEkSentCt1ReceivedPBOwn block ptr dq v.uc ∗
  OptPolyEncoderPBOwn block (ptr + 0x68#64) dq v.sendingEk

/-- `pqrpb::v1_state::chunked::EkSentCt1Received` (`0x90 = 144` B):
`uc @ +0x00..+0x68`, `receivingCt2 @ +0x68..+0x90`. -/
@[expose] def ChunkedEkSentCt1ReceivedPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (v : V1State.Chunked.EkSentCt1Received) : SepProp :=
  ⌜ptr.toNat + 0x90 ≤ 2 ^ 64⌝ ∗
  OptUnchunkedEkSentCt1ReceivedPBOwn block ptr dq v.uc ∗
  OptPolyDecoderPBOwn block (ptr + 0x68#64) dq v.receivingCt2

/-- `pqrpb::v1_state::chunked::NoHeaderReceived` (`0x60 = 96` B):
Rust reorders fields so `receivingHdr` (`-1` niche) is at `+0x00..+0x28` and `uc` (`-2` niche)
is at `+0x28..+0x60`. -/
@[expose] def ChunkedNoHeaderReceivedPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (v : V1State.Chunked.NoHeaderReceived) : SepProp :=
  ⌜ptr.toNat + 0x60 ≤ 2 ^ 64⌝ ∗
  OptPolyDecoderPBOwn block ptr dq v.receivingHdr ∗
  OptUnchunkedNoHeaderReceivedPBOwn block (ptr + 0x28#64) dq v.uc

/-- `pqrpb::v1_state::chunked::HeaderReceived` (`0x78 = 120` B):
`uc @ +0x00..+0x50`, `receivingEk @ +0x50..+0x78`. -/
@[expose] def ChunkedHeaderReceivedPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (v : V1State.Chunked.HeaderReceived) : SepProp :=
  ⌜ptr.toNat + 0x78 ≤ 2 ^ 64⌝ ∗
  OptUnchunkedHeaderReceivedPBOwn block ptr dq v.uc ∗
  OptPolyDecoderPBOwn block (ptr + 0x50#64) dq v.receivingEk

/-- `pqrpb::v1_state::chunked::Ct1Sampled` (`0xe0 = 224` B):
`uc @ +0x00..+0x80`, `sendingCt1 @ +0x80..+0xb8`, `receivingEk @ +0xb8..+0xe0`. -/
@[expose] def ChunkedCt1SampledPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (v : V1State.Chunked.Ct1Sampled) : SepProp :=
  ⌜ptr.toNat + 0xe0 ≤ 2 ^ 64⌝ ∗
  OptUnchunkedCt1SentPBOwn block ptr dq v.uc ∗
  OptPolyEncoderPBOwn block (ptr + 0x80#64) dq v.sendingCt1 ∗
  OptPolyDecoderPBOwn block (ptr + 0xb8#64) dq v.receivingEk

/-- `pqrpb::v1_state::chunked::EkReceivedCt1Sampled` (`0xb8 = 184` B):
`uc @ +0x00..+0x80`, `sendingCt1 @ +0x80..+0xb8`. -/
@[expose] def ChunkedEkReceivedCt1SampledPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (v : V1State.Chunked.EkReceivedCt1Sampled) : SepProp :=
  ⌜ptr.toNat + 0xb8 ≤ 2 ^ 64⌝ ∗
  OptUnchunkedCt1SentEkReceivedPBOwn block ptr dq v.uc ∗
  OptPolyEncoderPBOwn block (ptr + 0x80#64) dq v.sendingCt1

/-- `pqrpb::v1_state::chunked::Ct1Acknowledged` (`0xa8 = 168` B):
`uc @ +0x00..+0x80`, `receivingEk @ +0x80..+0xa8`. -/
@[expose] def ChunkedCt1AcknowledgedPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (v : V1State.Chunked.Ct1Acknowledged) : SepProp :=
  ⌜ptr.toNat + 0xa8 ≤ 2 ^ 64⌝ ∗
  OptUnchunkedCt1SentPBOwn block ptr dq v.uc ∗
  OptPolyDecoderPBOwn block (ptr + 0x80#64) dq v.receivingEk

/-- `pqrpb::v1_state::chunked::Ct2Sampled` (`0x70 = 112` B):
Rust reorders fields so `sendingCt2` (`-1` niche) is at `+0x00..+0x38` and `uc` (`-2` niche)
is at `+0x38..+0x70`. -/
@[expose] def ChunkedCt2SampledPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (v : V1State.Chunked.Ct2Sampled) : SepProp :=
  ⌜ptr.toNat + 0x70 ≤ 2 ^ 64⌝ ∗
  OptPolyEncoderPBOwn block ptr dq v.sendingCt2 ∗
  OptUnchunkedCt2SentPBOwn block (ptr + 0x38#64) dq v.uc

/-- `pqrpb::V1State` (`Option<pqrpb::v1_state::InnerState>`, `0xe0 = 224` B, align `8`):
- `none` => `-2` niche (`nicheMinus2Word`) at `+0x00`, `216` B tail;
- `some (.ct1Sampled v)` => untagged niche at `+0x00` (`word0 = -1` or `hdr.cap < 2^63`);
- remaining 10 `Chunked` variants => tag `0x8000_0000_0000_0000 + idx` at `+0x00`, payload at
  `+0x08`. -/
@[expose] def V1StatePBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (pb : V1State) : SepProp :=
  match pb.innerState with
  | none =>
    ∃ₛ tail : List (BitVec 8),
      ⌜ptr.toNat + 0xe0 ≤ 2 ^ 64 ∧ tail.length = 216⌝ ∗
      ptsToU64 ptr dq nicheMinus2Word ∗
      ptsTo (ptr + 8#64) dq tail
  | some (.keysUnsampled v) =>
    ∃ₛ tail : List (BitVec 8),
      ⌜ptr.toNat + 0xe0 ≤ 2 ^ 64 ∧ tail.length = 160⌝ ∗
      ptsToU64 ptr dq 0x8000000000000000#64 ∗
      ChunkedKeysUnsampledPBOwn block (ptr + 8#64) dq v ∗
      ptsTo (ptr + 0x40#64) dq tail
  | some (.keysSampled v) =>
    ∃ₛ tail : List (BitVec 8),
      ⌜ptr.toNat + 0xe0 ≤ 2 ^ 64 ∧ tail.length = 56⌝ ∗
      ptsToU64 ptr dq 0x8000000000000001#64 ∗
      ChunkedKeysSampledPBOwn block (ptr + 8#64) dq v ∗
      ptsTo (ptr + 0xa8#64) dq tail
  | some (.headerSent v) =>
    ∃ₛ tail : List (BitVec 8),
      ⌜ptr.toNat + 0xe0 ≤ 2 ^ 64 ∧ tail.length = 40⌝ ∗
      ptsToU64 ptr dq 0x8000000000000002#64 ∗
      ChunkedHeaderSentPBOwn block (ptr + 8#64) dq v ∗
      ptsTo (ptr + 0xb8#64) dq tail
  | some (.ct1Received v) =>
    ∃ₛ tail : List (BitVec 8),
      ⌜ptr.toNat + 0xe0 ≤ 2 ^ 64 ∧ tail.length = 56⌝ ∗
      ptsToU64 ptr dq 0x8000000000000003#64 ∗
      ChunkedCt1ReceivedPBOwn block (ptr + 8#64) dq v ∗
      ptsTo (ptr + 0xa8#64) dq tail
  | some (.ekSentCt1Received v) =>
    ∃ₛ tail : List (BitVec 8),
      ⌜ptr.toNat + 0xe0 ≤ 2 ^ 64 ∧ tail.length = 72⌝ ∗
      ptsToU64 ptr dq 0x8000000000000004#64 ∗
      ChunkedEkSentCt1ReceivedPBOwn block (ptr + 8#64) dq v ∗
      ptsTo (ptr + 0x98#64) dq tail
  | some (.noHeaderReceived v) =>
    ∃ₛ tail : List (BitVec 8),
      ⌜ptr.toNat + 0xe0 ≤ 2 ^ 64 ∧ tail.length = 120⌝ ∗
      ptsToU64 ptr dq 0x8000000000000005#64 ∗
      ChunkedNoHeaderReceivedPBOwn block (ptr + 8#64) dq v ∗
      ptsTo (ptr + 0x68#64) dq tail
  | some (.headerReceived v) =>
    ∃ₛ tail : List (BitVec 8),
      ⌜ptr.toNat + 0xe0 ≤ 2 ^ 64 ∧ tail.length = 96⌝ ∗
      ptsToU64 ptr dq 0x8000000000000006#64 ∗
      ChunkedHeaderReceivedPBOwn block (ptr + 8#64) dq v ∗
      ptsTo (ptr + 0x80#64) dq tail
  | some (.ct1Sampled v) =>
    ChunkedCt1SampledPBOwn block ptr dq v
  | some (.ekReceivedCt1Sampled v) =>
    ∃ₛ tail : List (BitVec 8),
      ⌜ptr.toNat + 0xe0 ≤ 2 ^ 64 ∧ tail.length = 32⌝ ∗
      ptsToU64 ptr dq 0x8000000000000008#64 ∗
      ChunkedEkReceivedCt1SampledPBOwn block (ptr + 8#64) dq v ∗
      ptsTo (ptr + 0xc0#64) dq tail
  | some (.ct1Acknowledged v) =>
    ∃ₛ tail : List (BitVec 8),
      ⌜ptr.toNat + 0xe0 ≤ 2 ^ 64 ∧ tail.length = 48⌝ ∗
      ptsToU64 ptr dq 0x8000000000000009#64 ∗
      ChunkedCt1AcknowledgedPBOwn block (ptr + 8#64) dq v ∗
      ptsTo (ptr + 0xb0#64) dq tail
  | some (.ct2Sampled v) =>
    ∃ₛ tail : List (BitVec 8),
      ⌜ptr.toNat + 0xe0 ≤ 2 ^ 64 ∧ tail.length = 104⌝ ∗
      ptsToU64 ptr dq 0x800000000000000a#64 ∗
      ChunkedCt2SampledPBOwn block (ptr + 8#64) dq v ∗
      ptsTo (ptr + 0x78#64) dq tail

/-- `Option<pqrpb::pq_ratchet_state::Inner>` (`0xe0 = 224` B, align `8` at `pqPtr + 0x80`):
`-3` niche (`nicheMinus3Word`) at `+0x00` when `none`, `V1StatePBOwn` when `some (.v1 v)`. -/
@[expose] def OptPqRatchetInnerPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (opt : Option PqRatchetState.Inner) : SepProp :=
  match opt with
  | none =>
    ∃ₛ tail : List (BitVec 8),
      ⌜ptr.toNat + 0xe0 ≤ 2 ^ 64 ∧ tail.length = 216⌝ ∗
      ptsToU64 ptr dq nicheMinus3Word ∗
      ptsTo (ptr + 8#64) dq tail
  | some (.v1 v) => V1StatePBOwn block ptr dq v

/-- `spqr::proto::pq_ratchet::PqRatchetState` (`0x160 = 352` B, align `8`):
`versionNegotiation @ +0x00..+0x30`, `chain @ +0x30..+0x80`, `inner @ +0x80..+0x160`. -/
@[expose] def PqRatchetStatePBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (st : PqRatchetState) : SepProp :=
  ⌜ptr.toNat + 0x160 ≤ 2 ^ 64⌝ ∗
  OptVersionNegotiationPBOwn block ptr dq st.versionNegotiation ∗
  OptChainPBOwn block (ptr + 0x30#64) dq st.chain ∗
  OptPqRatchetInnerPBOwn block (ptr + 0x80#64) dq st.inner

/-- `Result<PqRatchetState, spqr::Error>` (`0x160 = 352` B, align `8`), returned via `x8` by
`spqr::decode_state`:
- `Ok(st)` => `PqRatchetStatePBOwn block sretPtr dq st`;
- `Err(err)` => `-2` niche (`nicheMinus2Word`) at `+0x00`, `SpqrErrorOwn` at `+0x08..+0x20`,
  `320` B tail at `+0x20..+0x160`. -/
@[expose] def PqRatchetStateResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (dq : Dfrac) (res : Except Error PqRatchetState) : SepProp :=
  match res with
  | .ok st => PqRatchetStatePBOwn block sretPtr dq st
  | .error err =>
    ∃ₛ tail : List (BitVec 8),
      ⌜sretPtr.toNat + 0x160 ≤ 2 ^ 64 ∧ tail.length = 320⌝ ∗
      ptsToU64 sretPtr dq nicheMinus2Word ∗
      SpqrErrorOwn (sretPtr + 8#64) dq err ∗
      ptsTo (sretPtr + 0x20#64) dq tail

/-! ## 5. Pure Non-Panic Totality Lemmas for `PolyEncoder.fromPb` & `PolyDecoder.fromPb` -/

theorem bytesToGF16List_isOk_of_even :
    ∀ (bs : List (BitVec 8)), bs.length % 2 = 0 → ∃ gs, Poly.bytesToGF16List bs = .ok gs
  | [], _ => ⟨[], rfl⟩
  | [_], h => by simp at h
  | b0 :: b1 :: rest, h => by
    have hrest : rest.length % 2 = 0 := by simp at h; omega
    obtain ⟨gs, hgs⟩ := bytesToGF16List_isOk_of_even rest hrest
    refine ⟨GF16.new (CryptoVerification.LibsignalSpqrV1.u16FromBeBytes b0 b1) :: gs, ?_⟩
    unfold Poly.bytesToGF16List
    rw [hgs]
    rfl

theorem polyDeserialize_isOk (bs : List (BitVec 8)) :
    ∃ res : Except PolynomialError Poly, Poly.deserialize bs = .ok res := by
  unfold Poly.deserialize
  split
  · exact ⟨.error .serializationInvalid, rfl⟩
  · rename_i h
    simp only [Bool.or_eq_true, List.isEmpty_iff, beq_iff_eq, not_or] at h
    have heven : bs.length % 2 = 0 := by omega
    obtain ⟨gs, hgs⟩ := bytesToGF16List_isOk_of_even bs heven
    refine ⟨.ok { coefficients := gs }, ?_⟩
    rw [hgs]
    rfl

theorem decodePbPoints_isOk :
    ∀ (ptss : List (List (BitVec 8))),
      ∃ res : Except PolynomialError (List Point), PolyEncoder.decodePbPoints ptss = .ok res
  | [] => ⟨.ok [], rfl⟩
  | pts :: rest => by
    unfold PolyEncoder.decodePbPoints
    split
    · exact ⟨.error .serializationInvalid, rfl⟩
    · rename_i h
      simp only [bne_iff_ne, ne_eq, Classical.not_not] at h
      obtain ⟨gs, hgs⟩ := bytesToGF16List_isOk_of_even pts h
      obtain ⟨tailRes, htail⟩ := decodePbPoints_isOk rest
      cases tailRes with
      | error e =>
        refine ⟨.error e, ?_⟩
        rw [hgs]; simp only [bind, Except.bind]; rw [htail]; rfl
      | ok tail =>
        refine ⟨.ok ({ value := gs } :: tail), ?_⟩
        rw [hgs]; simp only [bind, Except.bind]; rw [htail]; rfl

theorem decodePbPolys_isOk :
    ∀ (polyss : List (List (BitVec 8))),
      ∃ res : Except PolynomialError (List Poly), PolyEncoder.decodePbPolys polyss = .ok res
  | [] => ⟨.ok [], rfl⟩
  | polyBytes :: rest => by
    unfold PolyEncoder.decodePbPolys
    obtain ⟨pRes, hp⟩ := polyDeserialize_isOk polyBytes
    cases pRes with
    | error e =>
      refine ⟨.error e, ?_⟩
      rw [hp]; rfl
    | ok p =>
      obtain ⟨tailRes, htail⟩ := decodePbPolys_isOk rest
      cases tailRes with
      | error e =>
        refine ⟨.error e, ?_⟩
        rw [hp]; simp only [bind, Except.bind]; rw [htail]; rfl
      | ok tail =>
        refine ⟨.ok (p :: tail), ?_⟩
        rw [hp]; simp only [bind, Except.bind]; rw [htail]; rfl

theorem polyEncoderFromPb_isOk (pb : ProtoPolynomialEncoder) :
    ∃ res : Except PolynomialError PolyEncoder, PolyEncoder.fromPb pb = .ok res := by
  unfold PolyEncoder.fromPb
  split
  · split
    · exact ⟨.error .serializationInvalid, rfl⟩
    · split
      · exact ⟨.error .serializationInvalid, rfl⟩
      · obtain ⟨ptsRes, hpts⟩ := decodePbPoints_isOk pb.pts
        cases ptsRes with
        | error e => refine ⟨.error e, ?_⟩; rw [hpts]; rfl
        | ok out => refine ⟨.ok { idx := pb.idx, s := .points out }, ?_⟩; rw [hpts]; rfl
  · split
    · obtain ⟨polysRes, hpolys⟩ := decodePbPolys_isOk pb.polys
      cases polysRes with
      | error e => refine ⟨.error e, ?_⟩; rw [hpolys]; rfl
      | ok out => refine ⟨.ok { idx := pb.idx, s := .polys out }, ?_⟩; rw [hpolys]; rfl
    · exact ⟨.error .serializationInvalid, rfl⟩

theorem pushChunksExact4_isOk :
    ∀ (bs : List (BitVec 8)) (v : SortedSetPt),
      bs.length % 4 = 0 → ∃ v', PolyDecoder.pushChunksExact4 bs v = .ok v'
  | [], v, _ => ⟨v, rfl⟩
  | [_], _, h => by simp at h
  | [_, _], _, h => by simp at h
  | [_, _, _], _, h => by simp at h
  | b0 :: b1 :: b2 :: b3 :: rest, v, h => by
    have hrest : rest.length % 4 = 0 := by simp at h; omega
    obtain ⟨v', hv'⟩ :=
      pushChunksExact4_isOk rest (v.push (Pt.mk
        (GF16.new (CryptoVerification.LibsignalSpqrV1.u16FromBeBytes b0 b1))
        (GF16.new (CryptoVerification.LibsignalSpqrV1.u16FromBeBytes b2 b3)))).1 hrest
    refine ⟨v', ?_⟩
    unfold PolyDecoder.pushChunksExact4 Pt.deserialize
    simp only [bind, Except.bind]
    exact hv'

theorem decodeDecoderPbPts_isOk :
    ∀ (ptss : List (List (BitVec 8))),
      ∃ res : Except PolynomialError (List SortedSetPt),
        PolyDecoder.decodeDecoderPbPts ptss = .ok res
  | [] => ⟨.ok [], rfl⟩
  | pts :: rest => by
    unfold PolyDecoder.decodeDecoderPbPts
    split
    · exact ⟨.error .serializationInvalid, rfl⟩
    · rename_i h
      simp only [bne_iff_ne, ne_eq, Classical.not_not] at h
      obtain ⟨v, hv⟩ := pushChunksExact4_isOk pts (SortedSetPt.withCapacity (pts.length / 4)) h
      obtain ⟨tailRes, htail⟩ := decodeDecoderPbPts_isOk rest
      cases tailRes with
      | error e =>
        refine ⟨.error e, ?_⟩
        rw [hv]; simp only [bind, Except.bind]; rw [htail]; rfl
      | ok tail =>
        refine ⟨.ok (v :: tail), ?_⟩
        rw [hv]; simp only [bind, Except.bind]; rw [htail]; rfl

theorem polyDecoderFromPb_isOk (pb : ProtoPolynomialDecoder) :
    ∃ res : Except PolynomialError PolyDecoder, PolyDecoder.fromPb pb = .ok res := by
  unfold PolyDecoder.fromPb
  split
  · exact ⟨.error .serializationInvalid, rfl⟩
  · obtain ⟨ptsRes, hpts⟩ := decodeDecoderPbPts_isOk pb.pts
    cases ptsRes with
    | error e => refine ⟨.error e, ?_⟩; rw [hpts]; rfl
    | ok outPts =>
      refine ⟨.ok { ptsNeeded := pb.ptsNeeded.toNat, isComplete := pb.isComplete, pts := outPts },
        ?_⟩
      rw [hpts]; rfl

end LibsignalBinary.Proofs.Spqr.ProtoPBDefs
