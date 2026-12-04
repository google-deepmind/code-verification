/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.GF16
public import LibsignalBinary.Specifications.LibsignalSpqrV1.ProtoPB
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Auth
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Top
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `States` Runtime Ownership & Shared `AbiSpec` Contracts (`LibsignalBinary.Proofs.Spqr.StatesDefs`)

Exact binary representation predicates for `spqr::v1::chunked::states::States` (`0x3a0` B),
`Result<States, spqr::Error>`, `unchunked::{Ct1Sent, EkSentCt1Received}` `from_pb` envelopes,
and shared `AbiSpec` contracts for `drop_glue`, sibling polynomial/authenticator callees,
`States::into_pb`, and `States::from_pb` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesDefs

open Arm64
open Carbon (
  AbiSpec SepProp Dfrac Entails
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  sepExists_elim sepExists_intro sepConj_mono_left sepConj_mono_right
  pure_sepConj_elim_left pure_sepConj_intro_left ptsTo_append
)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  StatesResult PolynomialError
  PolyEncoder ProtoPolynomialEncoder PolyDecoder ProtoPolynomialDecoder
  Authenticator ProtoAuthenticator
  States V1State
  spqrPolyApi spqrAuthApi
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk (
  KeysUnsampled HeaderSent EkSent EkSentCt1Received
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt (
  NoHeaderReceived HeaderReceived Ct1Sent Ct1SentEkReceived Ct2Sent
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord
  SpqrByteVecOwn AuthenticatorOwn ProtoAuthenticatorOwn
  PointSliceOwn PolySliceOwn PolyEncoderOwn ProtoPolyEncoderOwn
  PolyDecoderOwn ProtoPolyDecoderOwn SpqrErrorOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  V1StatePBOwn
)

/-! ## 1. `PolyEncoder` 64-Bit Tag Refinement (`States.ct1Sampled` & `PolyEncoder::from_pb`) -/

/-- `spqr::encoding::polynomial::PolyEncoder` (`0x190 = 400` B, align `8`) with zero-extended
64-bit discriminant word (`0#64` for `.points`, `1#64` for `.polys`) at `+0x00..+0x08`, used by
the untagged niche variant `States.ct1Sampled` (`word0 ≤u 1`) and produced by
`PolyEncoder::from_pb`. -/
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

/-- `PolyEncoderTag64Own` refines `PolyEncoderOwn` by instantiating `pad0 := [0, 0, 0, 0]`. -/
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
    rw [ptsToU64_zero_split]
    sep_cancel
  | polys polys =>
    dsimp only
    apply pure_sepConj_intro_left ⟨hbnd, rfl, hpad1⟩
    rw [ptsToU64_one_split]
    sep_cancel

/-! ## 2. Runtime `Unchunked`, `Chunked`, `States` (`0x3a0` B), & `Result` Ownership Predicates -/

/-- `spqr::v1::unchunked::send_ek::KeysUnsampled` (`0x38 = 56` B, align `8`):
`auth @ +0x00..+0x30`, `epoch @ +0x30..+0x38`. -/
@[expose] def UnchunkedKeysUnsampledOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac)
    (u : KeysUnsampled (spqrAuthApi F)) : SepProp :=
  ⌜ptr.toNat + 0x38 ≤ 2 ^ 64⌝ ∗
  AuthenticatorOwn block ptr dq u.auth ∗
  ptsToU64 (ptr + 0x30#64) dq u.epoch

/-- `spqr::v1::unchunked::send_ek::HeaderSent` (`0x68 = 104` B, align `8`):
`auth @ +0x00..+0x30`, `ek @ +0x30..+0x48`, `dk @ +0x48..+0x60`, `epoch @ +0x60..+0x68`. -/
@[expose] def UnchunkedHeaderSentOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac)
    (u : HeaderSent (spqrAuthApi F)) : SepProp :=
  ⌜ptr.toNat + 0x68 ≤ 2 ^ 64⌝ ∗
  AuthenticatorOwn block ptr dq u.auth ∗
  SpqrByteVecOwn block (ptr + 0x30#64) dq u.ek ∗
  SpqrByteVecOwn block (ptr + 0x48#64) dq u.dk ∗
  ptsToU64 (ptr + 0x60#64) dq u.epoch

/-- `spqr::v1::unchunked::send_ek::EkSent` (`0x50 = 80` B, align `8`):
`auth @ +0x00..+0x30`, `dk @ +0x30..+0x48`, `epoch @ +0x48..+0x50`. -/
@[expose] def UnchunkedEkSentOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac)
    (u : EkSent (spqrAuthApi F)) : SepProp :=
  ⌜ptr.toNat + 0x50 ≤ 2 ^ 64⌝ ∗
  AuthenticatorOwn block ptr dq u.auth ∗
  SpqrByteVecOwn block (ptr + 0x30#64) dq u.dk ∗
  ptsToU64 (ptr + 0x48#64) dq u.epoch

/-- `spqr::v1::unchunked::send_ek::EkSentCt1Received` (`0x68 = 104` B, align `8`):
`auth @ +0x00..+0x30`, `dk @ +0x30..+0x48`, `ct1 @ +0x48..+0x60`, `epoch @ +0x60..+0x68`. -/
@[expose] def UnchunkedEkSentCt1ReceivedOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac)
    (u : EkSentCt1Received (spqrAuthApi F)) : SepProp :=
  ⌜ptr.toNat + 0x68 ≤ 2 ^ 64⌝ ∗
  AuthenticatorOwn block ptr dq u.auth ∗
  SpqrByteVecOwn block (ptr + 0x30#64) dq u.dk ∗
  SpqrByteVecOwn block (ptr + 0x48#64) dq u.ct1 ∗
  ptsToU64 (ptr + 0x60#64) dq u.epoch

/-- `spqr::v1::unchunked::send_ct::NoHeaderReceived` (`0x38 = 56` B, align `8`):
`auth @ +0x00..+0x30`, `epoch @ +0x30..+0x38`. -/
@[expose] def UnchunkedNoHeaderReceivedOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac)
    (u : NoHeaderReceived (spqrAuthApi F)) : SepProp :=
  ⌜ptr.toNat + 0x38 ≤ 2 ^ 64⌝ ∗
  AuthenticatorOwn block ptr dq u.auth ∗
  ptsToU64 (ptr + 0x30#64) dq u.epoch

/-- `spqr::v1::unchunked::send_ct::HeaderReceived` (`0x50 = 80` B, align `8`):
`auth @ +0x00..+0x30`, `hdr @ +0x30..+0x48`, `epoch @ +0x48..+0x50`. -/
@[expose] def UnchunkedHeaderReceivedOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac)
    (u : HeaderReceived (spqrAuthApi F)) : SepProp :=
  ⌜ptr.toNat + 0x50 ≤ 2 ^ 64⌝ ∗
  AuthenticatorOwn block ptr dq u.auth ∗
  SpqrByteVecOwn block (ptr + 0x30#64) dq u.hdr ∗
  ptsToU64 (ptr + 0x48#64) dq u.epoch

/-- `spqr::v1::unchunked::send_ct::Ct1Sent` (`0x80 = 128` B, align `8`):
`auth @ +0x00..+0x30`, `hdr @ +0x30..+0x48`, `es @ +0x48..+0x60`, `ct1 @ +0x60..+0x78`,
`epoch @ +0x78..+0x80`. -/
@[expose] def UnchunkedCt1SentOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac)
    (u : Ct1Sent (spqrAuthApi F)) : SepProp :=
  ⌜ptr.toNat + 0x80 ≤ 2 ^ 64⌝ ∗
  AuthenticatorOwn block ptr dq u.auth ∗
  SpqrByteVecOwn block (ptr + 0x30#64) dq u.hdr ∗
  SpqrByteVecOwn block (ptr + 0x48#64) dq u.es ∗
  SpqrByteVecOwn block (ptr + 0x60#64) dq u.ct1 ∗
  ptsToU64 (ptr + 0x78#64) dq u.epoch

/-- `spqr::v1::unchunked::send_ct::Ct1SentEkReceived` (`0x80 = 128` B, align `8`):
`auth @ +0x00..+0x30`, `es @ +0x30..+0x48`, `ek @ +0x48..+0x60`, `ct1 @ +0x60..+0x78`,
`epoch @ +0x78..+0x80`. -/
@[expose] def UnchunkedCt1SentEkReceivedOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac)
    (u : Ct1SentEkReceived (spqrAuthApi F)) : SepProp :=
  ⌜ptr.toNat + 0x80 ≤ 2 ^ 64⌝ ∗
  AuthenticatorOwn block ptr dq u.auth ∗
  SpqrByteVecOwn block (ptr + 0x30#64) dq u.es ∗
  SpqrByteVecOwn block (ptr + 0x48#64) dq u.ek ∗
  SpqrByteVecOwn block (ptr + 0x60#64) dq u.ct1 ∗
  ptsToU64 (ptr + 0x78#64) dq u.epoch

/-- `spqr::v1::unchunked::send_ct::Ct2Sent` (`0x38 = 56` B, align `8`):
`auth @ +0x00..+0x30`, `epoch @ +0x30..+0x38`. -/
@[expose] def UnchunkedCt2SentOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac)
    (u : Ct2Sent (spqrAuthApi F)) : SepProp :=
  ⌜ptr.toNat + 0x38 ≤ 2 ^ 64⌝ ∗
  AuthenticatorOwn block ptr dq u.auth ∗
  ptsToU64 (ptr + 0x30#64) dq u.epoch

/-- `spqr::v1::chunked::send_ek::HeaderSent` (`0x370 = 880` B, align `8`). -/
@[expose] def ChunkedHeaderSentOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F)) :
    SepProp :=
  ⌜ptr.toNat + 0x370 ≤ 2 ^ 64⌝ ∗
  PolyEncoderOwn block ptr dq s.sending_ek ∗
  UnchunkedEkSentOwn block (ptr + 0x190#64) dq s.uc ∗
  PolyDecoderOwn block (ptr + 0x1e0#64) dq s.receiving_ct1

/-- `spqr::v1::chunked::send_ek::Ct1Received` (`0x1f8 = 504` B, align `8`). -/
@[expose] def ChunkedCt1ReceivedOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received spqrPolyApi (spqrAuthApi F)) :
    SepProp :=
  ⌜ptr.toNat + 0x1f8 ≤ 2 ^ 64⌝ ∗
  PolyEncoderOwn block ptr dq s.sending_ek ∗
  UnchunkedEkSentCt1ReceivedOwn block (ptr + 0x190#64) dq s.uc

/-- `spqr::v1::chunked::send_ek::EkSentCt1Received` (`0x1f8 = 504` B, align `8`). -/
@[expose] def ChunkedEkSentCt1ReceivedOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received
      spqrPolyApi (spqrAuthApi F)) : SepProp :=
  ⌜ptr.toNat + 0x1f8 ≤ 2 ^ 64⌝ ∗
  UnchunkedEkSentCt1ReceivedOwn block ptr dq s.uc ∗
  PolyDecoderOwn block (ptr + 0x68#64) dq s.receiving_ct2

/-- `spqr::v1::chunked::send_ct::EkReceivedCt1Sampled` (`0x210 = 528` B, align `8`). -/
@[expose] def ChunkedEkReceivedCt1SampledOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled
      spqrPolyApi (spqrAuthApi F)) : SepProp :=
  ⌜ptr.toNat + 0x210 ≤ 2 ^ 64⌝ ∗
  PolyEncoderOwn block ptr dq s.sending_ct1 ∗
  UnchunkedCt1SentEkReceivedOwn block (ptr + 0x190#64) dq s.uc

/-- `spqr::v1::chunked::send_ct::Ct2Sampled` (`0x1c8 = 456` B, align `8`). -/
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

/-- `Result<States, spqr::Error>` (`0x3a0 = 928` B, align `8`), returned via `x8` by
`States::from_pb`. -/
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

/-- `Result<unchunked::Ct1Sent, spqr::Error>` (`0x80 = 128` B, align `8`), returned via `x0` by
`Ct1Sent::from_pb`. -/
@[expose] def Ct1SentResultOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (outPtr : BitVec 64) (dq : Dfrac)
    (res : StatesResult (Ct1Sent (spqrAuthApi F))) : SepProp :=
  match res with
  | .ok uc => UnchunkedCt1SentOwn block outPtr dq uc
  | .error (.err err) =>
    ∃ₛ tail : List (BitVec 8),
      ⌜outPtr.toNat + 0x80 ≤ 2 ^ 64 ∧ tail.length = 96⌝ ∗
      ptsToU64 outPtr dq vecNoneNicheWord ∗
      SpqrErrorOwn (outPtr + 8#64) dq err ∗
      ptsTo (outPtr + 0x20#64) dq tail
  | .error (.panic _) => ⌜False⌝

/-- `Result<unchunked::EkSentCt1Received, spqr::Error>` (`0x68 = 104` B, align `8`), returned via
`x0` by `EkSentCt1Received::from_pb`. -/
@[expose] def EkSentCt1ReceivedResultOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (outPtr : BitVec 64) (dq : Dfrac)
    (res : StatesResult (EkSentCt1Received (spqrAuthApi F))) : SepProp :=
  match res with
  | .ok uc => UnchunkedEkSentCt1ReceivedOwn block outPtr dq uc
  | .error (.err err) =>
    ∃ₛ tail : List (BitVec 8),
      ⌜outPtr.toNat + 0x68 ≤ 2 ^ 64 ∧ tail.length = 72⌝ ∗
      ptsToU64 outPtr dq vecNoneNicheWord ∗
      SpqrErrorOwn (outPtr + 8#64) dq err ∗
      ptsTo (outPtr + 0x20#64) dq tail
  | .error (.panic _) => ⌜False⌝

/-! ## 3. Shared `drop_glue`, Sibling Callee, & Exported `States::{into_pb, from_pb}` `AbiSpec`s -/

/-- Generic `core::ptr::drop_glue<T>(ptr @ x0)` ABI contract. -/
@[expose] def dropGlueSpec (heap : Nat → Nat → SepProp)
    (ptr : BitVec 64) (size : Nat) (ownPred : SepProp)
    (physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ ptr.toNat + size ≤ 2 ^ 64⌝ ∗
    ownPred ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter : Nat,
      ⌜physAvail ≤ physAfter⌝ ∗
      ptsToUninit ptr size ∗
      heap physAfter slotsAvail

@[simp]
theorem dropGlueSpec_frameX16 (heap : Nat → Nat → SepProp)
    (ptr : BitVec 64) (size : Nat) (ownPred : SepProp)
    (physAvail slotsAvail stackNeed : Nat) :
    (dropGlueSpec heap ptr size ownPred physAvail slotsAvail stackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp]
theorem dropGlueSpec_frameX30 (heap : Nat → Nat → SepProp)
    (ptr : BitVec 64) (size : Nat) (ownPred : SepProp)
    (physAvail slotsAvail stackNeed : Nat) :
    (dropGlueSpec heap ptr size ownPred physAvail slotsAvail stackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `PolynomialError` 1-byte discriminant matching `PolyBase.polyErrorByte`. -/
@[expose] def polyErrTagByte : PolynomialError → BitVec 8
  | .messageLengthEven => 0#8
  | .messageLengthTooLong => 1#8
  | .serializationInvalid => 2#8

/-- Parameterized contract for `PolyEncoder::into_pb(outPtr @ x0, selfPtr @ x1)`. -/
@[expose] def polyEncoderIntoPbCallSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (outPtr selfPtr : BitVec 64) (enc : PolyEncoder)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = selfPtr ∧
      outPtr.toNat + 0x38 ≤ 2 ^ 64 ∧ selfPtr.toNat + 0x190 ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 0x38 ∗
    PolyEncoderOwn block selfPtr .full enc ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      ProtoPolyEncoderOwn block outPtr .full enc.intoPb ∗
      ptsToUninit selfPtr 0x190 ∗
      heap physAfter slotsAfter

@[simp]
theorem polyEncoderIntoPbCallSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (outPtr selfPtr : BitVec 64) (enc : PolyEncoder)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) :
    (polyEncoderIntoPbCallSpec heap block outPtr selfPtr enc
      physAvail slotsAvail physNeed slotsNeed stackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp]
theorem polyEncoderIntoPbCallSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (outPtr selfPtr : BitVec 64) (enc : PolyEncoder)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) :
    (polyEncoderIntoPbCallSpec heap block outPtr selfPtr enc
      physAvail slotsAvail physNeed slotsNeed stackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Parameterized contract for `PolyDecoder::into_pb(outPtr @ x0, selfPtr @ x1)`. -/
@[expose] def polyDecoderIntoPbCallSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (outPtr selfPtr : BitVec 64) (dec : PolyDecoder)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = selfPtr ∧
      outPtr.toNat + 0x28 ≤ 2 ^ 64 ∧ selfPtr.toNat + 0x190 ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 0x28 ∗
    PolyDecoderOwn block selfPtr .full dec ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      ProtoPolyDecoderOwn block outPtr .full dec.intoPb ∗
      ptsToUninit selfPtr 0x190 ∗
      heap physAfter slotsAfter

@[simp]
theorem polyDecoderIntoPbCallSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (outPtr selfPtr : BitVec 64) (dec : PolyDecoder)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) :
    (polyDecoderIntoPbCallSpec heap block outPtr selfPtr dec
      physAvail slotsAvail physNeed slotsNeed stackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp]
theorem polyDecoderIntoPbCallSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (outPtr selfPtr : BitVec 64) (dec : PolyDecoder)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) :
    (polyDecoderIntoPbCallSpec heap block outPtr selfPtr dec
      physAvail slotsAvail physNeed slotsNeed stackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Output predicate for `PolyEncoder::from_pb(outPtr @ x0, pbPtr @ x1)`. -/
@[expose] def PolyEncoderFromPbOutOwn (block : BitVec 64 → Nat → SepProp)
    (outPtr : BitVec 64) (res : Except PolynomialError PolyEncoder) : SepProp :=
  match res with
  | .ok enc => PolyEncoderTag64Own block outPtr .full enc
  | .error err =>
    ⌜outPtr.toNat + 0x190 ≤ 2 ^ 64⌝ ∗
    ptsToU64 outPtr .full 2#64 ∗
    ptsToU8 (outPtr + 8#64) .full (polyErrTagByte err) ∗
    ptsToUninit (outPtr + 9#64) (0x190 - 9)

/-- Parameterized contract for `PolyEncoder::from_pb(outPtr @ x0, pbPtr @ x1)`. -/
@[expose] def polyEncoderFromPbCallSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (outPtr pbPtr : BitVec 64) (pb : ProtoPolynomialEncoder)
    (res : Except PolynomialError PolyEncoder)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = pbPtr ∧
      PolyEncoder.fromPb pb = .ok res ∧
      outPtr.toNat + 0x190 ≤ 2 ^ 64 ∧ pbPtr.toNat + 0x38 ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 0x190 ∗
    ProtoPolyEncoderOwn block pbPtr .full pb ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      PolyEncoderFromPbOutOwn block outPtr res ∗
      ptsToUninit pbPtr 0x38 ∗
      heap physAfter slotsAfter

@[simp]
theorem polyEncoderFromPbCallSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (outPtr pbPtr : BitVec 64) (pb : ProtoPolynomialEncoder)
    (res : Except PolynomialError PolyEncoder)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) :
    (polyEncoderFromPbCallSpec heap block outPtr pbPtr pb res
      physAvail slotsAvail physNeed slotsNeed stackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp]
theorem polyEncoderFromPbCallSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (outPtr pbPtr : BitVec 64) (pb : ProtoPolynomialEncoder)
    (res : Except PolynomialError PolyEncoder)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) :
    (polyEncoderFromPbCallSpec heap block outPtr pbPtr pb res
      physAvail slotsAvail physNeed slotsNeed stackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Output predicate for `PolyDecoder::from_pb(outPtr @ x0, pbPtr @ x1)`. -/
@[expose] def PolyDecoderFromPbOutOwn (block : BitVec 64 → Nat → SepProp)
    (outPtr : BitVec 64) (res : Except PolynomialError PolyDecoder) : SepProp :=
  match res with
  | .ok dec => PolyDecoderOwn block outPtr .full dec
  | .error err =>
    ⌜outPtr.toNat + 0x190 ≤ 2 ^ 64⌝ ∗
    ptsToU64 outPtr .full vecNoneNicheWord ∗
    ptsToU8 (outPtr + 8#64) .full (polyErrTagByte err) ∗
    ptsToUninit (outPtr + 9#64) (0x190 - 9)

/-- Parameterized contract for `PolyDecoder::from_pb(outPtr @ x0, pbPtr @ x1)`. -/
@[expose] def polyDecoderFromPbCallSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (outPtr pbPtr : BitVec 64) (pb : ProtoPolynomialDecoder)
    (res : Except PolynomialError PolyDecoder)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = pbPtr ∧
      PolyDecoder.fromPb pb = .ok res ∧
      outPtr.toNat + 0x190 ≤ 2 ^ 64 ∧ pbPtr.toNat + 0x28 ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 0x190 ∗
    ProtoPolyDecoderOwn block pbPtr .full pb ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      PolyDecoderFromPbOutOwn block outPtr res ∗
      ptsToUninit pbPtr 0x28 ∗
      heap physAfter slotsAfter

@[simp]
theorem polyDecoderFromPbCallSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (outPtr pbPtr : BitVec 64) (pb : ProtoPolynomialDecoder)
    (res : Except PolynomialError PolyDecoder)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) :
    (polyDecoderFromPbCallSpec heap block outPtr pbPtr pb res
      physAvail slotsAvail physNeed slotsNeed stackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp]
theorem polyDecoderFromPbCallSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (outPtr pbPtr : BitVec 64) (pb : ProtoPolynomialDecoder)
    (res : Except PolynomialError PolyDecoder)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) :
    (polyDecoderFromPbCallSpec heap block outPtr pbPtr pb res
      physAvail slotsAvail physNeed slotsNeed stackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Parameterized contract for `Authenticator::from_pb(outPtr @ x0, pbPtr @ x1)`:
borrows `ProtoAuthenticatorOwn` (`pbPtr` at `dq`) and clones both `Vec<u8>` keys into `outPtr`. -/
@[expose] def authFromPbCallSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (outPtr pbPtr : BitVec 64) (dq : Dfrac) (pb : ProtoAuthenticator)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = pbPtr ∧
      outPtr.toNat + 0x30 ≤ 2 ^ 64 ∧ pbPtr.toNat + 0x30 ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 0x30 ∗
    ProtoAuthenticatorOwn block pbPtr dq pb ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      AuthenticatorOwn block outPtr .full (Authenticator.fromPb pb) ∗
      ProtoAuthenticatorOwn block pbPtr dq pb ∗
      heap physAfter slotsAfter

@[simp]
theorem authFromPbCallSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (outPtr pbPtr : BitVec 64) (dq : Dfrac) (pb : ProtoAuthenticator)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) :
    (authFromPbCallSpec heap block outPtr pbPtr dq pb
      physAvail slotsAvail physNeed slotsNeed stackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp]
theorem authFromPbCallSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (outPtr pbPtr : BitVec 64) (dq : Dfrac) (pb : ProtoAuthenticator)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) :
    (authFromPbCallSpec heap block outPtr pbPtr dq pb
      physAvail slotsAvail physNeed slotsNeed stackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- ABI contract for `States::into_pb(selfPtr @ x0, sretPtr @ x8)` (`spqrStatesIntoPbSym`). -/
@[expose] def statesIntoPbSpec {F : ShaCompress}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr sretPtr : BitVec 64) (st : States spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x8 = sretPtr ∧
      selfPtr.toNat + 0x3a0 ≤ 2 ^ 64 ∧ selfPtr.toNat % 8 = 0 ∧
      sretPtr.toNat + 0xe0 ≤ 2 ^ 64 ∧ sretPtr.toNat % 8 = 0 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 0xe0 ∗
    StatesOwn block selfPtr .full st ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      V1StatePBOwn block sretPtr .full st.into_pb ∗
      ptsToUninit selfPtr 0x3a0 ∗
      heap physAfter slotsAfter

@[simp]
theorem statesIntoPbSpec_frameX16 {F : ShaCompress}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr sretPtr : BitVec 64) (st : States spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) :
    (statesIntoPbSpec heap block selfPtr sretPtr st
      physAvail slotsAvail physNeed slotsNeed stackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp]
theorem statesIntoPbSpec_frameX30 {F : ShaCompress}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr sretPtr : BitVec 64) (st : States spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) :
    (statesIntoPbSpec heap block selfPtr sretPtr st
      physAvail slotsAvail physNeed slotsNeed stackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- ABI contract for `States::from_pb(pbPtr @ x0, sretPtr @ x8)` (`spqrStatesFromPbSym`). -/
@[expose] def statesFromPbSpec (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (pbPtr sretPtr : BitVec 64) (pb : V1State)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = pbPtr ∧ rb.x8 = sretPtr ∧
      pbPtr.toNat + 0xe0 ≤ 2 ^ 64 ∧ pbPtr.toNat % 8 = 0 ∧
      sretPtr.toNat + 0x3a0 ≤ 2 ^ 64 ∧ sretPtr.toNat % 8 = 0 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 0x3a0 ∗
    V1StatePBOwn block pbPtr .full pb ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      StatesResultOwn (F := F) block sretPtr .full
        (States.from_pb spqrPolyApi (spqrAuthApi F) pb) ∗
      ptsToUninit pbPtr 0xe0 ∗
      heap physAfter slotsAfter

@[simp]
theorem statesFromPbSpec_frameX16 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (pbPtr sretPtr : BitVec 64) (pb : V1State)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) :
    (statesFromPbSpec F heap block pbPtr sretPtr pb
      physAvail slotsAvail physNeed slotsNeed stackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp]
theorem statesFromPbSpec_frameX30 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (pbPtr sretPtr : BitVec 64) (pb : V1State)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) :
    (statesFromPbSpec F heap block pbPtr sretPtr pb
      physAvail slotsAvail physNeed slotsNeed stackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

end LibsignalBinary.Proofs.Spqr.StatesDefs
