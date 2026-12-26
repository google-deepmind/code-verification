/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.GF16
public import LibsignalBinary.Specifications.LibsignalSpqrV1.ProtoPB
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Auth
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Top
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNtt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 Protobuf, Runtime `States`, `SendResult`, & `SampleNTT` Predicates (`Cli.SpqrSendOwn`)

Defines binary ownership predicates for `pqrpb::V1State` (`0xe0` B), `pqrpb::PqRatchetState`
(`0x160` B), runtime `spqr::v1::chunked::states::States` (`0x3a0` B), `Result<Send, Error>`
(`0x48` B), pre-reserved `SpqrByteVecCapOwn`, and the `SampleNTT` termination/divergence predicates
(`SpqrSendSampleNttTerminates`, `SampleNttStuckPost`) for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendOwn

open Arm64
open AtomSep (
  SepProp Dfrac Entails MachineRegs
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit regsOwn
  sepExists_elim sepExists_intro sepConj_mono_left sepConj_mono_right
  pure_sepConj_elim_left pure_sepConj_intro_left ptsTo_append
)
open AtomSep.ObjLink (LinkPlacement)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Error StatesResult SpqrApiResult Send
  PolyEncoder PolyDecoder
  ProtoAuthenticator PolynomialEncoder PolynomialDecoder
  States V1State PqRatchetState
  spqrPolyApi spqrAuthApi
  pbToProtoPolyEncoder pbToProtoPolyDecoder
)
open CryptoVerification.LibsignalSpqrV1.Proto (spqrDecodeState)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk (
  KeysUnsampled HeaderSent EkSent EkSentCt1Received
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt (
  NoHeaderReceived HeaderReceived Ct1Sent Ct1SentEkReceived Ct2Sent
)
open CryptoGames.MLKEM (
  Mlkem768FromSeedTerminates Mlkem768Encaps1Terminates
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord)
open LibsignalBinary.Proofs.Cli.Coins (coinsDraw coinsDraw_fst_length)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (
  SpqrByteVecOwn SpqrOptByteVecOwn AuthenticatorOwn ProtoAuthenticatorOwn
  PointSliceOwn PolySliceOwn PolyEncoderOwn ProtoPolyEncoderOwn
  PolyDecoderOwn ProtoPolyDecoderOwn
  OptChainPBOwn OptVersionNegotiationPBOwn SpqrErrorOwn
)

/-! ## 1. Niche Sentinel Words & Leaf `Option` Wrappers -/
/-- Rust niche sentinel `-2` (`0xffffffff_fffffffe`), used at `+0x00` for `None` of
`V1State.inner_state`, `Option<pqrpb::unchunked::{KeysUnsampled, NoHeaderReceived, Ct2Sent}>`,
and `Err` of `Result<PqRatchetState, spqr::Error>`. -/
@[expose] def nicheMinus2Word : BitVec 64 := 0xfffffffffffffffe#64
/-- Rust niche sentinel `-3` (`0xffffffff_fffffffd`), used at `+0x80` of `PqRatchetState`
when `PqRatchetState.inner = none`. -/
@[expose] def nicheMinus3Word : BitVec 64 := 0xfffffffffffffffd#64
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
/-! ## 2. `pqrpb::v1_state::{unchunked, chunked}`, `V1State`, & `PqRatchetState` Layouts -/
@[expose] def UnchunkedKeysUnsampledPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (u : V1State.Unchunked.KeysUnsampled) : SepProp :=
  ⌜ptr.toNat + 0x38 ≤ 2 ^ 64⌝ ∗
  OptProtoAuthenticatorOwn block ptr dq u.auth ∗
  ptsToU64 (ptr + 0x30#64) dq u.epoch
@[expose] def OptUnchunkedKeysUnsampledPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (opt : Option V1State.Unchunked.KeysUnsampled) : SepProp :=
  match opt with
  | none =>
    ∃ₛ tail : List (BitVec 8),
      ⌜ptr.toNat + 0x38 ≤ 2 ^ 64 ∧ tail.length = 48⌝ ∗
      ptsToU64 ptr dq nicheMinus2Word ∗
      ptsTo (ptr + 8#64) dq tail
  | some u => UnchunkedKeysUnsampledPBOwn block ptr dq u
@[expose] def UnchunkedHeaderSentPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (u : V1State.Unchunked.HeaderSent) : SepProp :=
  ⌜ptr.toNat + 0x68 ≤ 2 ^ 64⌝ ∗
  SpqrByteVecOwn block ptr dq u.ek ∗
  SpqrByteVecOwn block (ptr + 0x18#64) dq u.dk ∗
  OptProtoAuthenticatorOwn block (ptr + 0x30#64) dq u.auth ∗
  ptsToU64 (ptr + 0x60#64) dq u.epoch
@[expose] def OptUnchunkedHeaderSentPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (opt : Option V1State.Unchunked.HeaderSent) : SepProp :=
  match opt with
  | none =>
    ∃ₛ tail : List (BitVec 8),
      ⌜ptr.toNat + 0x68 ≤ 2 ^ 64 ∧ tail.length = 96⌝ ∗
      ptsToU64 ptr dq vecNoneNicheWord ∗
      ptsTo (ptr + 8#64) dq tail
  | some u => UnchunkedHeaderSentPBOwn block ptr dq u
@[expose] def UnchunkedEkSentPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (u : V1State.Unchunked.EkSent) : SepProp :=
  ⌜ptr.toNat + 0x50 ≤ 2 ^ 64⌝ ∗
  SpqrByteVecOwn block ptr dq u.dk ∗
  OptProtoAuthenticatorOwn block (ptr + 0x18#64) dq u.auth ∗
  ptsToU64 (ptr + 0x48#64) dq u.epoch
@[expose] def OptUnchunkedEkSentPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (opt : Option V1State.Unchunked.EkSent) : SepProp :=
  match opt with
  | none =>
    ∃ₛ tail : List (BitVec 8),
      ⌜ptr.toNat + 0x50 ≤ 2 ^ 64 ∧ tail.length = 72⌝ ∗
      ptsToU64 ptr dq vecNoneNicheWord ∗
      ptsTo (ptr + 8#64) dq tail
  | some u => UnchunkedEkSentPBOwn block ptr dq u
@[expose] def UnchunkedEkSentCt1ReceivedPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (u : V1State.Unchunked.EkSentCt1Received) : SepProp :=
  ⌜ptr.toNat + 0x68 ≤ 2 ^ 64⌝ ∗
  SpqrByteVecOwn block ptr dq u.dk ∗
  SpqrByteVecOwn block (ptr + 0x18#64) dq u.ct1 ∗
  OptProtoAuthenticatorOwn block (ptr + 0x30#64) dq u.auth ∗
  ptsToU64 (ptr + 0x60#64) dq u.epoch
@[expose] def OptUnchunkedEkSentCt1ReceivedPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (opt : Option V1State.Unchunked.EkSentCt1Received) : SepProp :=
  match opt with
  | none =>
    ∃ₛ tail : List (BitVec 8),
      ⌜ptr.toNat + 0x68 ≤ 2 ^ 64 ∧ tail.length = 96⌝ ∗
      ptsToU64 ptr dq vecNoneNicheWord ∗
      ptsTo (ptr + 8#64) dq tail
  | some u => UnchunkedEkSentCt1ReceivedPBOwn block ptr dq u
@[expose] def UnchunkedNoHeaderReceivedPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (u : V1State.Unchunked.NoHeaderReceived) : SepProp :=
  ⌜ptr.toNat + 0x38 ≤ 2 ^ 64⌝ ∗
  OptProtoAuthenticatorOwn block ptr dq u.auth ∗
  ptsToU64 (ptr + 0x30#64) dq u.epoch
@[expose] def OptUnchunkedNoHeaderReceivedPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (opt : Option V1State.Unchunked.NoHeaderReceived) : SepProp :=
  match opt with
  | none =>
    ∃ₛ tail : List (BitVec 8),
      ⌜ptr.toNat + 0x38 ≤ 2 ^ 64 ∧ tail.length = 48⌝ ∗
      ptsToU64 ptr dq nicheMinus2Word ∗
      ptsTo (ptr + 8#64) dq tail
  | some u => UnchunkedNoHeaderReceivedPBOwn block ptr dq u
@[expose] def UnchunkedHeaderReceivedPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (u : V1State.Unchunked.HeaderReceived) : SepProp :=
  ⌜ptr.toNat + 0x50 ≤ 2 ^ 64⌝ ∗
  SpqrByteVecOwn block ptr dq u.hdr ∗
  OptProtoAuthenticatorOwn block (ptr + 0x18#64) dq u.auth ∗
  ptsToU64 (ptr + 0x48#64) dq u.epoch
@[expose] def OptUnchunkedHeaderReceivedPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (opt : Option V1State.Unchunked.HeaderReceived) : SepProp :=
  match opt with
  | none =>
    ∃ₛ tail : List (BitVec 8),
      ⌜ptr.toNat + 0x50 ≤ 2 ^ 64 ∧ tail.length = 72⌝ ∗
      ptsToU64 ptr dq vecNoneNicheWord ∗
      ptsTo (ptr + 8#64) dq tail
  | some u => UnchunkedHeaderReceivedPBOwn block ptr dq u
@[expose] def UnchunkedCt1SentPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (u : V1State.Unchunked.Ct1Sent) : SepProp :=
  ⌜ptr.toNat + 0x80 ≤ 2 ^ 64⌝ ∗
  SpqrByteVecOwn block ptr dq u.hdr ∗
  SpqrByteVecOwn block (ptr + 0x18#64) dq u.es ∗
  SpqrByteVecOwn block (ptr + 0x30#64) dq u.ct1 ∗
  OptProtoAuthenticatorOwn block (ptr + 0x48#64) dq u.auth ∗
  ptsToU64 (ptr + 0x78#64) dq u.epoch
@[expose] def OptUnchunkedCt1SentPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (opt : Option V1State.Unchunked.Ct1Sent) : SepProp :=
  match opt with
  | none =>
    ∃ₛ tail : List (BitVec 8),
      ⌜ptr.toNat + 0x80 ≤ 2 ^ 64 ∧ tail.length = 120⌝ ∗
      ptsToU64 ptr dq vecNoneNicheWord ∗
      ptsTo (ptr + 8#64) dq tail
  | some u => UnchunkedCt1SentPBOwn block ptr dq u
@[expose] def UnchunkedCt1SentEkReceivedPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (u : V1State.Unchunked.Ct1SentEkReceived) : SepProp :=
  ⌜ptr.toNat + 0x80 ≤ 2 ^ 64⌝ ∗
  SpqrByteVecOwn block ptr dq u.es ∗
  SpqrByteVecOwn block (ptr + 0x18#64) dq u.ek ∗
  SpqrByteVecOwn block (ptr + 0x30#64) dq u.ct1 ∗
  OptProtoAuthenticatorOwn block (ptr + 0x48#64) dq u.auth ∗
  ptsToU64 (ptr + 0x78#64) dq u.epoch
@[expose] def OptUnchunkedCt1SentEkReceivedPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (opt : Option V1State.Unchunked.Ct1SentEkReceived) : SepProp :=
  match opt with
  | none =>
    ∃ₛ tail : List (BitVec 8),
      ⌜ptr.toNat + 0x80 ≤ 2 ^ 64 ∧ tail.length = 120⌝ ∗
      ptsToU64 ptr dq vecNoneNicheWord ∗
      ptsTo (ptr + 8#64) dq tail
  | some u => UnchunkedCt1SentEkReceivedPBOwn block ptr dq u
@[expose] def UnchunkedCt2SentPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (u : V1State.Unchunked.Ct2Sent) : SepProp :=
  ⌜ptr.toNat + 0x38 ≤ 2 ^ 64⌝ ∗
  OptProtoAuthenticatorOwn block ptr dq u.auth ∗
  ptsToU64 (ptr + 0x30#64) dq u.epoch
@[expose] def OptUnchunkedCt2SentPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (opt : Option V1State.Unchunked.Ct2Sent) : SepProp :=
  match opt with
  | none =>
    ∃ₛ tail : List (BitVec 8),
      ⌜ptr.toNat + 0x38 ≤ 2 ^ 64 ∧ tail.length = 48⌝ ∗
      ptsToU64 ptr dq nicheMinus2Word ∗
      ptsTo (ptr + 8#64) dq tail
  | some u => UnchunkedCt2SentPBOwn block ptr dq u

@[expose] def ChunkedKeysUnsampledPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (v : V1State.Chunked.KeysUnsampled) : SepProp :=
  OptUnchunkedKeysUnsampledPBOwn block ptr dq v.uc

@[expose] def ChunkedKeysSampledPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (v : V1State.Chunked.KeysSampled) : SepProp :=
  ⌜ptr.toNat + 0xa0 ≤ 2 ^ 64⌝ ∗
  OptUnchunkedHeaderSentPBOwn block ptr dq v.uc ∗
  OptPolyEncoderPBOwn block (ptr + 0x68#64) dq v.sendingHdr

@[expose] def ChunkedHeaderSentPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (v : V1State.Chunked.HeaderSent) : SepProp :=
  ⌜ptr.toNat + 0xb0 ≤ 2 ^ 64⌝ ∗
  OptUnchunkedEkSentPBOwn block ptr dq v.uc ∗
  OptPolyEncoderPBOwn block (ptr + 0x50#64) dq v.sendingEk ∗
  OptPolyDecoderPBOwn block (ptr + 0x88#64) dq v.receivingCt1

@[expose] def ChunkedCt1ReceivedPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (v : V1State.Chunked.Ct1Received) : SepProp :=
  ⌜ptr.toNat + 0xa0 ≤ 2 ^ 64⌝ ∗
  OptUnchunkedEkSentCt1ReceivedPBOwn block ptr dq v.uc ∗
  OptPolyEncoderPBOwn block (ptr + 0x68#64) dq v.sendingEk

@[expose] def ChunkedEkSentCt1ReceivedPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (v : V1State.Chunked.EkSentCt1Received) : SepProp :=
  ⌜ptr.toNat + 0x90 ≤ 2 ^ 64⌝ ∗
  OptUnchunkedEkSentCt1ReceivedPBOwn block ptr dq v.uc ∗
  OptPolyDecoderPBOwn block (ptr + 0x68#64) dq v.receivingCt2

@[expose] def ChunkedNoHeaderReceivedPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (v : V1State.Chunked.NoHeaderReceived) : SepProp :=
  ⌜ptr.toNat + 0x60 ≤ 2 ^ 64⌝ ∗
  OptPolyDecoderPBOwn block ptr dq v.receivingHdr ∗
  OptUnchunkedNoHeaderReceivedPBOwn block (ptr + 0x28#64) dq v.uc

@[expose] def ChunkedHeaderReceivedPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (v : V1State.Chunked.HeaderReceived) : SepProp :=
  ⌜ptr.toNat + 0x78 ≤ 2 ^ 64⌝ ∗
  OptUnchunkedHeaderReceivedPBOwn block ptr dq v.uc ∗
  OptPolyDecoderPBOwn block (ptr + 0x50#64) dq v.receivingEk

@[expose] def ChunkedCt1SampledPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (v : V1State.Chunked.Ct1Sampled) : SepProp :=
  ⌜ptr.toNat + 0xe0 ≤ 2 ^ 64⌝ ∗
  OptUnchunkedCt1SentPBOwn block ptr dq v.uc ∗
  OptPolyEncoderPBOwn block (ptr + 0x80#64) dq v.sendingCt1 ∗
  OptPolyDecoderPBOwn block (ptr + 0xb8#64) dq v.receivingEk

@[expose] def ChunkedEkReceivedCt1SampledPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (v : V1State.Chunked.EkReceivedCt1Sampled) : SepProp :=
  ⌜ptr.toNat + 0xb8 ≤ 2 ^ 64⌝ ∗
  OptUnchunkedCt1SentEkReceivedPBOwn block ptr dq v.uc ∗
  OptPolyEncoderPBOwn block (ptr + 0x80#64) dq v.sendingCt1

@[expose] def ChunkedCt1AcknowledgedPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (v : V1State.Chunked.Ct1Acknowledged) : SepProp :=
  ⌜ptr.toNat + 0xa8 ≤ 2 ^ 64⌝ ∗
  OptUnchunkedCt1SentPBOwn block ptr dq v.uc ∗
  OptPolyDecoderPBOwn block (ptr + 0x80#64) dq v.receivingEk

@[expose] def ChunkedCt2SampledPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (v : V1State.Chunked.Ct2Sampled) : SepProp :=
  ⌜ptr.toNat + 0x70 ≤ 2 ^ 64⌝ ∗
  OptPolyEncoderPBOwn block ptr dq v.sendingCt2 ∗
  OptUnchunkedCt2SentPBOwn block (ptr + 0x38#64) dq v.uc

/-- `pqrpb::V1State` (`0xe0 = 224` B, align `8`). -/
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

/-- `Option<pqrpb::pq_ratchet_state::Inner>` (`0xe0 = 224` B, align `8`). -/
@[expose] def OptPqRatchetInnerPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (opt : Option PqRatchetState.Inner) : SepProp :=
  match opt with
  | none =>
    ∃ₛ tail : List (BitVec 8),
      ⌜ptr.toNat + 0xe0 ≤ 2 ^ 64 ∧ tail.length = 216⌝ ∗
      ptsToU64 ptr dq nicheMinus3Word ∗
      ptsTo (ptr + 8#64) dq tail
  | some (.v1 v) => V1StatePBOwn block ptr dq v

/-- `spqr::proto::pq_ratchet::PqRatchetState` (`0x160 = 352` B, align `8`). -/
@[expose] def PqRatchetStatePBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (st : PqRatchetState) : SepProp :=
  ⌜ptr.toNat + 0x160 ≤ 2 ^ 64⌝ ∗
  OptVersionNegotiationPBOwn block ptr dq st.versionNegotiation ∗
  OptChainPBOwn block (ptr + 0x30#64) dq st.chain ∗
  OptPqRatchetInnerPBOwn block (ptr + 0x80#64) dq st.inner

/-- `Result<PqRatchetState, spqr::Error>` (`0x160 = 352` B, align `8`). -/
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

/-! ## 3. Runtime `States` (`0x3a0` B) & `Result<Send, spqr::Error>` (`0x48` B) Layouts -/

/-- `PolyEncoder` (`0x190 = 400` B) with zero-extended 64-bit discriminant word (`0#64` / `1#64`)
at `+0x00`, used by the untagged niche variant `States.ct1Sampled`. -/
@[expose] def PolyEncoderTag64Own (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (enc : PolyEncoder) : SepProp :=
  ∃ₛ pad1 : List (BitVec 8),
    ⌜ptr.toNat + 0x190 ≤ 2 ^ 64 ∧ pad1.length = 4⌝ ∗
    ptsToU32 (ptr + 0x188#64) dq enc.idx ∗
    ptsTo (ptr + 0x18c#64) dq pad1 ∗
    match enc.s with
    | .points pts =>
      ⌜pts.length = 16⌝ ∗
      ptsToU64 ptr dq 0#64 ∗
      PointSliceOwn block (ptr + 8#64) dq pts
    | .polys polys =>
      ⌜polys.length = 16⌝ ∗
      ptsToU64 ptr dq 1#64 ∗
      PolySliceOwn block (ptr + 8#64) dq polys

private theorem ptsToU64_zero_split (ptr : BitVec 64) (dq : Dfrac) :
    ptsToU64 ptr dq 0#64 =
      (ptsToU32 ptr dq 0#32 ∗ ptsTo (ptr + 4#64) dq [0#8, 0#8, 0#8, 0#8]) := by
  have hbytes : leBytes64 0#64 = leBytes32 0#32 ++ [0#8, 0#8, 0#8, 0#8] := by decide
  have hlen : BitVec.ofNat 64 (leBytes32 0#32).length = 4#64 := by decide
  change ptsTo ptr dq (leBytes64 0#64) =
    (ptsTo ptr dq (leBytes32 0#32) ∗ ptsTo (ptr + 4#64) dq [0#8, 0#8, 0#8, 0#8])
  rw [hbytes, ptsTo_append (by decide), hlen]

private theorem ptsToU64_one_split (ptr : BitVec 64) (dq : Dfrac) :
    ptsToU64 ptr dq 1#64 =
      (ptsToU32 ptr dq 1#32 ∗ ptsTo (ptr + 4#64) dq [0#8, 0#8, 0#8, 0#8]) := by
  have hbytes : leBytes64 1#64 = leBytes32 1#32 ++ [0#8, 0#8, 0#8, 0#8] := by decide
  have hlen : BitVec.ofNat 64 (leBytes32 1#32).length = 4#64 := by decide
  change ptsTo ptr dq (leBytes64 1#64) =
    (ptsTo ptr dq (leBytes32 1#32) ∗ ptsTo (ptr + 4#64) dq [0#8, 0#8, 0#8, 0#8])
  rw [hbytes, ptsTo_append (by decide), hlen]

theorem polyEncoderTag64Own_entails_polyEncoderOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (enc : PolyEncoder) :
    PolyEncoderTag64Own block ptr dq enc ⊢ PolyEncoderOwn block ptr dq enc := by
  unfold PolyEncoderTag64Own PolyEncoderOwn
  apply sepExists_elim; intro pad1
  apply pure_sepConj_elim_left; intro ⟨hbnd, hpad1⟩
  refine Entails.trans ?_ (sepExists_intro _ [0#8, 0#8, 0#8, 0#8])
  refine Entails.trans ?_ (sepExists_intro _ pad1)
  cases enc.s with
  | points pts =>
    dsimp only
    apply pure_sepConj_intro_left ⟨hbnd, rfl, hpad1⟩
    rw [ptsToU64_zero_split]; sep_cancel
  | polys polys =>
    dsimp only
    apply pure_sepConj_intro_left ⟨hbnd, rfl, hpad1⟩
    rw [ptsToU64_one_split]; sep_cancel

@[expose] def UnchunkedKeysUnsampledOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac)
    (u : KeysUnsampled (spqrAuthApi F)) : SepProp :=
  ⌜ptr.toNat + 0x38 ≤ 2 ^ 64⌝ ∗
  AuthenticatorOwn block ptr dq u.auth ∗
  ptsToU64 (ptr + 0x30#64) dq u.epoch

@[expose] def UnchunkedHeaderSentOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac)
    (u : HeaderSent (spqrAuthApi F)) : SepProp :=
  ⌜ptr.toNat + 0x68 ≤ 2 ^ 64⌝ ∗
  AuthenticatorOwn block ptr dq u.auth ∗
  SpqrByteVecOwn block (ptr + 0x30#64) dq u.ek ∗
  SpqrByteVecOwn block (ptr + 0x48#64) dq u.dk ∗
  ptsToU64 (ptr + 0x60#64) dq u.epoch

@[expose] def UnchunkedEkSentOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac)
    (u : EkSent (spqrAuthApi F)) : SepProp :=
  ⌜ptr.toNat + 0x50 ≤ 2 ^ 64⌝ ∗
  AuthenticatorOwn block ptr dq u.auth ∗
  SpqrByteVecOwn block (ptr + 0x30#64) dq u.dk ∗
  ptsToU64 (ptr + 0x48#64) dq u.epoch

@[expose] def UnchunkedEkSentCt1ReceivedOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac)
    (u : EkSentCt1Received (spqrAuthApi F)) : SepProp :=
  ⌜ptr.toNat + 0x68 ≤ 2 ^ 64⌝ ∗
  AuthenticatorOwn block ptr dq u.auth ∗
  SpqrByteVecOwn block (ptr + 0x30#64) dq u.dk ∗
  SpqrByteVecOwn block (ptr + 0x48#64) dq u.ct1 ∗
  ptsToU64 (ptr + 0x60#64) dq u.epoch

@[expose] def UnchunkedNoHeaderReceivedOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac)
    (u : NoHeaderReceived (spqrAuthApi F)) : SepProp :=
  ⌜ptr.toNat + 0x38 ≤ 2 ^ 64⌝ ∗
  AuthenticatorOwn block ptr dq u.auth ∗
  ptsToU64 (ptr + 0x30#64) dq u.epoch

@[expose] def UnchunkedHeaderReceivedOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac)
    (u : HeaderReceived (spqrAuthApi F)) : SepProp :=
  ⌜ptr.toNat + 0x50 ≤ 2 ^ 64⌝ ∗
  AuthenticatorOwn block ptr dq u.auth ∗
  SpqrByteVecOwn block (ptr + 0x30#64) dq u.hdr ∗
  ptsToU64 (ptr + 0x48#64) dq u.epoch

@[expose] def UnchunkedCt1SentOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac)
    (u : Ct1Sent (spqrAuthApi F)) : SepProp :=
  ⌜ptr.toNat + 0x80 ≤ 2 ^ 64⌝ ∗
  AuthenticatorOwn block ptr dq u.auth ∗
  SpqrByteVecOwn block (ptr + 0x30#64) dq u.hdr ∗
  SpqrByteVecOwn block (ptr + 0x48#64) dq u.es ∗
  SpqrByteVecOwn block (ptr + 0x60#64) dq u.ct1 ∗
  ptsToU64 (ptr + 0x78#64) dq u.epoch

@[expose] def UnchunkedCt1SentEkReceivedOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac)
    (u : Ct1SentEkReceived (spqrAuthApi F)) : SepProp :=
  ⌜ptr.toNat + 0x80 ≤ 2 ^ 64⌝ ∗
  AuthenticatorOwn block ptr dq u.auth ∗
  SpqrByteVecOwn block (ptr + 0x30#64) dq u.es ∗
  SpqrByteVecOwn block (ptr + 0x48#64) dq u.ek ∗
  SpqrByteVecOwn block (ptr + 0x60#64) dq u.ct1 ∗
  ptsToU64 (ptr + 0x78#64) dq u.epoch

@[expose] def UnchunkedCt2SentOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac)
    (u : Ct2Sent (spqrAuthApi F)) : SepProp :=
  ⌜ptr.toNat + 0x38 ≤ 2 ^ 64⌝ ∗
  AuthenticatorOwn block ptr dq u.auth ∗
  ptsToU64 (ptr + 0x30#64) dq u.epoch

@[expose] def ChunkedHeaderSentOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F)) :
    SepProp :=
  ⌜ptr.toNat + 0x370 ≤ 2 ^ 64⌝ ∗
  PolyEncoderOwn block ptr dq s.sending_ek ∗
  UnchunkedEkSentOwn block (ptr + 0x190#64) dq s.uc ∗
  PolyDecoderOwn block (ptr + 0x1e0#64) dq s.receiving_ct1

@[expose] def ChunkedCt1ReceivedOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received spqrPolyApi (spqrAuthApi F)) :
    SepProp :=
  ⌜ptr.toNat + 0x1f8 ≤ 2 ^ 64⌝ ∗
  PolyEncoderOwn block ptr dq s.sending_ek ∗
  UnchunkedEkSentCt1ReceivedOwn block (ptr + 0x190#64) dq s.uc

@[expose] def ChunkedEkSentCt1ReceivedOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received
      spqrPolyApi (spqrAuthApi F)) : SepProp :=
  ⌜ptr.toNat + 0x1f8 ≤ 2 ^ 64⌝ ∗
  UnchunkedEkSentCt1ReceivedOwn block ptr dq s.uc ∗
  PolyDecoderOwn block (ptr + 0x68#64) dq s.receiving_ct2

@[expose] def ChunkedEkReceivedCt1SampledOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled
      spqrPolyApi (spqrAuthApi F)) : SepProp :=
  ⌜ptr.toNat + 0x210 ≤ 2 ^ 64⌝ ∗
  PolyEncoderOwn block ptr dq s.sending_ct1 ∗
  UnchunkedCt1SentEkReceivedOwn block (ptr + 0x190#64) dq s.uc

@[expose] def ChunkedCt2SampledOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled
      spqrPolyApi (spqrAuthApi F)) : SepProp :=
  ⌜ptr.toNat + 0x1c8 ≤ 2 ^ 64⌝ ∗
  PolyEncoderOwn block ptr dq s.sending_ct2 ∗
  UnchunkedCt2SentOwn block (ptr + 0x190#64) dq s.uc

/-- `spqr::v1::chunked::states::States` (`0x3a0 = 928` B, align `8`). -/
@[expose] def StatesOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac)
    (st : States spqrPolyApi (spqrAuthApi F)) : SepProp :=
  match st with
  | .keysUnsampled s =>
    ∃ₛ tail : List (BitVec 8),
      ⌜ptr.toNat + 0x3a0 ≤ 2 ^ 64 ∧ tail.length = 864⌝ ∗
      ptsToU64 ptr dq 2#64 ∗
      UnchunkedKeysUnsampledOwn block (ptr + 8#64) dq s.uc ∗
      ptsTo (ptr + 0x40#64) dq tail
  | .keysSampled s =>
    ∃ₛ tail : List (BitVec 8),
      ⌜ptr.toNat + 0x3a0 ≤ 2 ^ 64 ∧ tail.length = 416⌝ ∗
      ptsToU64 ptr dq 3#64 ∗
      PolyEncoderOwn block (ptr + 8#64) dq s.sending_hdr ∗
      UnchunkedHeaderSentOwn block (ptr + 0x198#64) dq s.uc ∗
      ptsTo (ptr + 0x200#64) dq tail
  | .headerSent s =>
    ∃ₛ tail : List (BitVec 8),
      ⌜ptr.toNat + 0x3a0 ≤ 2 ^ 64 ∧ tail.length = 40⌝ ∗
      ptsToU64 ptr dq 4#64 ∗
      ChunkedHeaderSentOwn block (ptr + 8#64) dq s ∗
      ptsTo (ptr + 0x378#64) dq tail
  | .ct1Received s =>
    ∃ₛ tail : List (BitVec 8),
      ⌜ptr.toNat + 0x3a0 ≤ 2 ^ 64 ∧ tail.length = 416⌝ ∗
      ptsToU64 ptr dq 5#64 ∗
      ChunkedCt1ReceivedOwn block (ptr + 8#64) dq s ∗
      ptsTo (ptr + 0x200#64) dq tail
  | .ekSentCt1Received s =>
    ∃ₛ tail : List (BitVec 8),
      ⌜ptr.toNat + 0x3a0 ≤ 2 ^ 64 ∧ tail.length = 416⌝ ∗
      ptsToU64 ptr dq 6#64 ∗
      ChunkedEkSentCt1ReceivedOwn block (ptr + 8#64) dq s ∗
      ptsTo (ptr + 0x200#64) dq tail
  | .noHeaderReceived s =>
    ∃ₛ tail : List (BitVec 8),
      ⌜ptr.toNat + 0x3a0 ≤ 2 ^ 64 ∧ tail.length = 464⌝ ∗
      ptsToU64 ptr dq 7#64 ∗
      UnchunkedNoHeaderReceivedOwn block (ptr + 8#64) dq s.uc ∗
      PolyDecoderOwn block (ptr + 0x40#64) dq s.receiving_hdr ∗
      ptsTo (ptr + 0x1d0#64) dq tail
  | .headerReceived s =>
    ∃ₛ tail : List (BitVec 8),
      ⌜ptr.toNat + 0x3a0 ≤ 2 ^ 64 ∧ tail.length = 440⌝ ∗
      ptsToU64 ptr dq 8#64 ∗
      UnchunkedHeaderReceivedOwn block (ptr + 8#64) dq s.uc ∗
      PolyDecoderOwn block (ptr + 0x58#64) dq s.receiving_ek ∗
      ptsTo (ptr + 0x1e8#64) dq tail
  | .ct1Sampled s =>
    ⌜ptr.toNat + 0x3a0 ≤ 2 ^ 64⌝ ∗
    PolyEncoderTag64Own block ptr dq s.sending_ct1 ∗
    UnchunkedCt1SentOwn block (ptr + 0x190#64) dq s.uc ∗
    PolyDecoderOwn block (ptr + 0x210#64) dq s.receiving_ek
  | .ekReceivedCt1Sampled s =>
    ∃ₛ tail : List (BitVec 8),
      ⌜ptr.toNat + 0x3a0 ≤ 2 ^ 64 ∧ tail.length = 392⌝ ∗
      ptsToU64 ptr dq 10#64 ∗
      ChunkedEkReceivedCt1SampledOwn block (ptr + 8#64) dq s ∗
      ptsTo (ptr + 0x218#64) dq tail
  | .ct1Acknowledged s =>
    ∃ₛ tail : List (BitVec 8),
      ⌜ptr.toNat + 0x3a0 ≤ 2 ^ 64 ∧ tail.length = 392⌝ ∗
      ptsToU64 ptr dq 11#64 ∗
      UnchunkedCt1SentOwn block (ptr + 8#64) dq s.uc ∗
      PolyDecoderOwn block (ptr + 0x88#64) dq s.receiving_ek ∗
      ptsTo (ptr + 0x218#64) dq tail
  | .ct2Sampled s =>
    ∃ₛ tail : List (BitVec 8),
      ⌜ptr.toNat + 0x3a0 ≤ 2 ^ 64 ∧ tail.length = 464⌝ ∗
      ptsToU64 ptr dq 12#64 ∗
      ChunkedCt2SampledOwn block (ptr + 8#64) dq s ∗
      ptsTo (ptr + 0x1d0#64) dq tail

/-- `Result<States, spqr::Error>` (`0x3a0 = 928` B, align `8`). -/
@[expose] def StatesResultOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64) (dq : Dfrac)
    (res : StatesResult (States spqrPolyApi (spqrAuthApi F))) : SepProp :=
  match res with
  | .ok st => StatesOwn block sretPtr dq st
  | .error (.err err) =>
    ∃ₛ tail : List (BitVec 8),
      ⌜sretPtr.toNat + 0x3a0 ≤ 2 ^ 64 ∧ tail.length = 896⌝ ∗
      ptsToU64 sretPtr dq vecNoneNicheWord ∗
      SpqrErrorOwn (sretPtr + 8#64) dq err ∗
      ptsTo (sretPtr + 0x20#64) dq tail
  | .error (.panic _) => ⌜False⌝

/-- `Result<spqr::Send, spqr::Error>` (`0x48 = 72` B, align `8`), returned via `x0` by
`spqr::send::<Coins>`:
- `Ok(s)` => `s.state` (`Vec<u8>`) at `+0x00..+0x18`, `s.msg` (`Vec<u8>`) at `+0x18..+0x30`,
  `s.key` (`Option<Vec<u8>>`) at `+0x30..+0x48`;
- `Err(err)` => `vecNoneNicheWord` (`-1`) at `+0x00`, `err` (`24` B) at `+0x08..+0x20`,
  `40` B tail at `+0x20..+0x48`. -/
@[expose] def SendResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (dq : Dfrac) (res : SpqrApiResult Send) : SepProp :=
  match res with
  | .ok s =>
    ⌜sretPtr.toNat + 0x48 ≤ 2 ^ 64⌝ ∗
    SpqrByteVecOwn block sretPtr dq s.state ∗
    SpqrByteVecOwn block (sretPtr + 0x18#64) dq s.msg ∗
    SpqrOptByteVecOwn block (sretPtr + 0x30#64) dq s.key
  | .error (.err err) =>
    ∃ₛ tail : List (BitVec 8),
      ⌜sretPtr.toNat + 0x48 ≤ 2 ^ 64 ∧ tail.length = 40⌝ ∗
      ptsToU64 sretPtr dq vecNoneNicheWord ∗
      SpqrErrorOwn (sretPtr + 8#64) dq err ∗
      ptsTo (sretPtr + 0x20#64) dq tail
  | .error (.panic _) => ⌜False⌝

/-- Pre-reserved `Vec<u8>` header + buffer slice with explicit capacity `cap` exposed (zero-alloc
fast path used inside `PqRatchetState::encode_to_vec`). -/
@[expose] def SpqrByteVecCapOwn (hdrPtr bufPtr : BitVec 64) (cap : Nat)
    (bs : List (BitVec 8)) : SepProp :=
  ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
    bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
  ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
  ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
  ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
  (if cap = 0 then emp
   else ptsTo bufPtr .full bs ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length))

theorem spqrByteVecCapOwn_to_byteVecOwn (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8)) (hpos : 0 < cap) :
    (SpqrByteVecCapOwn hdrPtr bufPtr cap bs ∗ block bufPtr cap) ⊢
      SpqrByteVecOwn block hdrPtr .full bs := by
  have hne : cap ≠ 0 := by omega
  unfold SpqrByteVecCapOwn SpqrByteVecOwn Protocol.DefsLayout.RustVecU8Own
  simp only [hne, ↓reduceIte]
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      (ptsTo bufPtr .full bs ∗
        (ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
          block bufPtr cap)))) ?_
  apply pure_sepConj_elim_left; intro hp
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  simp only [hne, ↓reduceIte]
  exact pure_sepConj_intro_left hp Entails.rfl

/-! ## 4. `SampleNTT` Termination & Divergence Predicates (`SpqrSendSampleNttTerminates`) -/

/-- Exact condition under which `spqr::send::<Coins>(stateBs)` with initial `Coins` tape `tape`
does NOT hit a diverging ML-KEM-768 `SampleNTT` seed (`mlkemFromSeedSym` in `.keysUnsampled` or
`mlkemEncaps1Sym` in `.headerReceived`). -/
@[expose] def SpqrSendSampleNttTerminates (F : ShaCompress)
    (stateBs tape : List (BitVec 8)) : Prop :=
  ∀ stPb pb st0,
    spqrDecodeState stateBs = .ok stPb →
    stPb.inner = some (.v1 pb) →
    States.from_pb spqrPolyApi (spqrAuthApi F) pb = .ok st0 →
    (∀ s, st0 = .keysUnsampled s →
      Mlkem768FromSeedTerminates ⟨(coinsDraw tape 64).1, coinsDraw_fst_length tape 64⟩) ∧
    (∀ s, st0 = .headerReceived s →
      Mlkem768Encaps1Terminates s.uc.hdr)

export LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase (
  SampleNttStuckPost sampleNttStuckPost_absorb
  SampleNttExcuseCtx instSepPersistentSampleNttExcuseCtx reaches_of_sampleNttStuck
)

end LibsignalBinary.Proofs.Cli.SpqrSendOwn
