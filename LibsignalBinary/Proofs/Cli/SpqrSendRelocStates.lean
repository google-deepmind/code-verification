/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendReloc -- proof-setup: allow-public-import

/-!
# Runtime `States`, `StatesBodyOwn`, & Protobuf `V1State` Relocation (`Cli.SpqrSendRelocStates`)

Relocation instances for runtime `States` (`0x3a0` B), tag-split `StatesBodyOwn` (`0x398` B),
and `V1StatePBOwn` / `OptPqRatchetInnerPBOwn` (`0xe0` B) for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendRelocStates

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Entails Dfrac Reaches ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit emp
  sepConj_mono sepExists_intro sepExists_elim
  pure_sepConj_elim_left pure_sepConj_intro_left
)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  PolyEncoder ProtoAuthenticator ProtoPolynomialEncoder ProtoPolynomialDecoder
  PolynomialEncoder PolynomialDecoder
  States V1State PqRatchetState
  spqrPolyApi spqrAuthApi
  pbToProtoPolyEncoder pbToProtoPolyDecoder
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk (
  KeysUnsampled HeaderSent EkSent EkSentCt1Received
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt (
  NoHeaderReceived HeaderReceived Ct1Sent Ct1SentEkReceived Ct2Sent
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (
  SpqrByteVecOwn SpqrNestedByteVecOwn ProtoAuthenticatorOwn
  PointSliceOwn PolySliceOwn PolyEncoderOwn PolyDecoderOwn
  ProtoPolyEncoderOwn ProtoPolyDecoderOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (
  nicheMinus2Word nicheMinus3Word
  OptProtoAuthenticatorOwn PolynomialEncoderPBOwn OptPolyEncoderPBOwn
  PolynomialDecoderPBOwn OptPolyDecoderPBOwn
  UnchunkedKeysUnsampledPBOwn OptUnchunkedKeysUnsampledPBOwn
  UnchunkedHeaderSentPBOwn OptUnchunkedHeaderSentPBOwn
  UnchunkedEkSentPBOwn OptUnchunkedEkSentPBOwn
  UnchunkedEkSentCt1ReceivedPBOwn OptUnchunkedEkSentCt1ReceivedPBOwn
  UnchunkedNoHeaderReceivedPBOwn OptUnchunkedNoHeaderReceivedPBOwn
  UnchunkedHeaderReceivedPBOwn OptUnchunkedHeaderReceivedPBOwn
  UnchunkedCt1SentPBOwn OptUnchunkedCt1SentPBOwn
  UnchunkedCt1SentEkReceivedPBOwn OptUnchunkedCt1SentEkReceivedPBOwn
  UnchunkedCt2SentPBOwn OptUnchunkedCt2SentPBOwn
  ChunkedKeysUnsampledPBOwn ChunkedKeysSampledPBOwn ChunkedHeaderSentPBOwn
  ChunkedCt1ReceivedPBOwn ChunkedEkSentCt1ReceivedPBOwn ChunkedNoHeaderReceivedPBOwn
  ChunkedHeaderReceivedPBOwn ChunkedCt1SampledPBOwn ChunkedEkReceivedCt1SampledPBOwn
  ChunkedCt1AcknowledgedPBOwn ChunkedCt2SampledPBOwn
  V1StatePBOwn OptPqRatchetInnerPBOwn PqRatchetStatePBOwn
  PolyEncoderTag64Own
  UnchunkedKeysUnsampledOwn UnchunkedHeaderSentOwn UnchunkedEkSentOwn
  UnchunkedEkSentCt1ReceivedOwn UnchunkedNoHeaderReceivedOwn UnchunkedHeaderReceivedOwn
  UnchunkedCt1SentOwn UnchunkedCt1SentEkReceivedOwn UnchunkedCt2SentOwn
  ChunkedHeaderSentOwn ChunkedCt1ReceivedOwn ChunkedEkSentCt1ReceivedOwn
  ChunkedEkReceivedCt1SampledOwn ChunkedCt2SampledOwn StatesOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendReloc (
  Relocatable relocatable_ptsTo relocatable_ptsToU8 relocatable_ptsToU32 relocatable_ptsToU64
  relocatable_vecHdr24 relocatable_spqrByteVecOwn relocatable_authenticatorOwn
  relocatable_polySliceOwn relocatable_pointSliceOwn
  relocatable_polyEncoderOwn relocatable_polyDecoderOwn
  relocatable_optVersionNegotiationPBOwn relocatable_optChainPBOwn
)

private theorem pure_intro_left {φ : Prop} {P : SepProp} (hφ : φ) : P ⊢ ⌜φ⌝ ∗ P :=
  pure_sepConj_intro_left hφ Entails.rfl
/-! ## 1. Reusable Niche / Tagged-Envelope Relocation Combinators -/
theorem relocatable_niche_none (tag : BitVec 64) (tlen : Nat) :
    Relocatable (8 + tlen) (fun p =>
      ∃ₛ tail : List (BitVec 8),
        ⌜p.toNat + (8 + tlen) ≤ 2 ^ 64 ∧ tail.length = tlen⌝ ∗
        ptsToU64 p .full tag ∗
        ptsTo (p + 8#64) .full tail) := by
  refine Relocatable.congr (fun p _ => ?_)
    (Relocatable.sepExists fun tail => Relocatable.bound_left
      (Relocatable.pure_left (tail.length = tlen) fun ht =>
        Relocatable.seq (relocatable_ptsToU64 tag) (relocatable_ptsTo tail ht)))
  constructor
  · apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro hb
    apply pure_sepConj_elim_left; intro ht
    apply Entails.trans _ (sepExists_intro _ tail)
    exact pure_intro_left ⟨hb, ht⟩
  · apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; rintro ⟨hb, ht⟩
    apply Entails.trans _ (sepExists_intro _ tail)
    exact Entails.trans (pure_intro_left ht) (pure_intro_left hb)
theorem relocatable_padded {isz tlen : Nat} {P : BitVec 64 → SepProp} (hP : Relocatable isz P) :
    Relocatable (isz + tlen) (fun p =>
      ∃ₛ tail : List (BitVec 8),
        ⌜p.toNat + (isz + tlen) ≤ 2 ^ 64 ∧ tail.length = tlen⌝ ∗
        P p ∗
        ptsTo (p + BitVec.ofNat 64 isz) .full tail) := by
  refine Relocatable.congr (fun p _ => ?_)
    (Relocatable.sepExists fun tail => Relocatable.bound_left
      (Relocatable.pure_left (tail.length = tlen) fun ht =>
        Relocatable.seq hP (relocatable_ptsTo tail ht)))
  constructor
  · apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro hb
    apply pure_sepConj_elim_left; intro ht
    apply Entails.trans _ (sepExists_intro _ tail)
    exact pure_intro_left ⟨hb, ht⟩
  · apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; rintro ⟨hb, ht⟩
    apply Entails.trans _ (sepExists_intro _ tail)
    exact Entails.trans (pure_intro_left ht) (pure_intro_left hb)
theorem relocatable_tagged_padded (tag : BitVec 64) {isz tlen : Nat} {P : BitVec 64 → SepProp}
    (hP : Relocatable isz P) :
    Relocatable (8 + isz + tlen) (fun p =>
      ∃ₛ tail : List (BitVec 8),
        ⌜p.toNat + (8 + isz + tlen) ≤ 2 ^ 64 ∧ tail.length = tlen⌝ ∗
        ptsToU64 p .full tag ∗
        P (p + 8#64) ∗
        ptsTo (p + BitVec.ofNat 64 (8 + isz)) .full tail) := by
  refine Relocatable.congr (fun p _ => ?_)
    (Relocatable.sepExists fun tail => Relocatable.bound_left
      (Relocatable.pure_left (tail.length = tlen) fun ht =>
        Relocatable.seq (Relocatable.seq (relocatable_ptsToU64 tag) hP)
          (relocatable_ptsTo tail ht)))
  constructor
  · apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro hb
    apply pure_sepConj_elim_left; intro ht
    apply Entails.trans _ (sepExists_intro _ tail)
    refine Entails.trans ?_ (pure_intro_left ⟨hb, ht⟩); sep_perm
  · apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; rintro ⟨hb, ht⟩
    apply Entails.trans _ (sepExists_intro _ tail)
    refine Entails.trans ?_ (pure_intro_left hb)
    refine Entails.trans ?_ (pure_intro_left ht); sep_perm
theorem relocatable_seq3 {n1 n2 n3 : Nat} {P1 P2 P3 : BitVec 64 → SepProp}
    (h1 : Relocatable n1 P1) (h2 : Relocatable n2 P2) (h3 : Relocatable n3 P3) :
    Relocatable (n1 + n2 + n3) (fun p =>
      ⌜p.toNat + (n1 + n2 + n3) ≤ 2 ^ 64⌝ ∗
      P1 p ∗ P2 (p + BitVec.ofNat 64 n1) ∗ P3 (p + BitVec.ofNat 64 (n1 + n2))) := by
  refine Relocatable.bound_left (Relocatable.congr (fun p _ => ⟨?_, ?_⟩)
    (Relocatable.seq (Relocatable.seq h1 h2) h3)) <;> sep_perm
theorem relocatable_seq4 {n1 n2 n3 n4 : Nat} {P1 P2 P3 P4 : BitVec 64 → SepProp}
    (h1 : Relocatable n1 P1) (h2 : Relocatable n2 P2) (h3 : Relocatable n3 P3)
    (h4 : Relocatable n4 P4) :
    Relocatable (n1 + n2 + n3 + n4) (fun p =>
      ⌜p.toNat + (n1 + n2 + n3 + n4) ≤ 2 ^ 64⌝ ∗
      P1 p ∗ P2 (p + BitVec.ofNat 64 n1) ∗
      P3 (p + BitVec.ofNat 64 (n1 + n2)) ∗ P4 (p + BitVec.ofNat 64 (n1 + n2 + n3))) := by
  refine Relocatable.bound_left (Relocatable.congr (fun p _ => ⟨?_, ?_⟩)
    (Relocatable.seq (Relocatable.seq (Relocatable.seq h1 h2) h3) h4)) <;> sep_perm
theorem relocatable_seq5 {n1 n2 n3 n4 n5 : Nat} {P1 P2 P3 P4 P5 : BitVec 64 → SepProp}
    (h1 : Relocatable n1 P1) (h2 : Relocatable n2 P2) (h3 : Relocatable n3 P3)
    (h4 : Relocatable n4 P4) (h5 : Relocatable n5 P5) :
    Relocatable (n1 + n2 + n3 + n4 + n5) (fun p =>
      ⌜p.toNat + (n1 + n2 + n3 + n4 + n5) ≤ 2 ^ 64⌝ ∗
      P1 p ∗ P2 (p + BitVec.ofNat 64 n1) ∗
      P3 (p + BitVec.ofNat 64 (n1 + n2)) ∗ P4 (p + BitVec.ofNat 64 (n1 + n2 + n3)) ∗
      P5 (p + BitVec.ofNat 64 (n1 + n2 + n3 + n4))) := by
  refine Relocatable.bound_left (Relocatable.congr (fun p _ => ⟨?_, ?_⟩)
    (Relocatable.seq (Relocatable.seq (Relocatable.seq (Relocatable.seq h1 h2) h3) h4) h5)) <;>
    sep_perm
/-! ## 2. Runtime `Unchunked*Own`, `Chunked*Own`, `StatesBodyOwn`, & `StatesOwn` -/
theorem relocatable_unchunkedKeysUnsampledOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (u : KeysUnsampled (spqrAuthApi F)) :
    Relocatable 0x38 (fun p => UnchunkedKeysUnsampledOwn block p .full u) :=
  Relocatable.bound_left
    (Relocatable.seq (relocatable_authenticatorOwn block u.auth) (relocatable_ptsToU64 u.epoch))
theorem relocatable_unchunkedHeaderSentOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (u : HeaderSent (spqrAuthApi F)) :
    Relocatable 0x68 (fun p => UnchunkedHeaderSentOwn block p .full u) :=
  relocatable_seq4 (relocatable_authenticatorOwn block u.auth)
    (relocatable_spqrByteVecOwn block u.ek) (relocatable_spqrByteVecOwn block u.dk)
    (relocatable_ptsToU64 u.epoch)
theorem relocatable_unchunkedEkSentOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (u : EkSent (spqrAuthApi F)) :
    Relocatable 0x50 (fun p => UnchunkedEkSentOwn block p .full u) :=
  relocatable_seq3 (relocatable_authenticatorOwn block u.auth)
    (relocatable_spqrByteVecOwn block u.dk) (relocatable_ptsToU64 u.epoch)
theorem relocatable_unchunkedEkSentCt1ReceivedOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (u : EkSentCt1Received (spqrAuthApi F)) :
    Relocatable 0x68 (fun p => UnchunkedEkSentCt1ReceivedOwn block p .full u) :=
  relocatable_seq4 (relocatable_authenticatorOwn block u.auth)
    (relocatable_spqrByteVecOwn block u.dk) (relocatable_spqrByteVecOwn block u.ct1)
    (relocatable_ptsToU64 u.epoch)
theorem relocatable_unchunkedNoHeaderReceivedOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (u : NoHeaderReceived (spqrAuthApi F)) :
    Relocatable 0x38 (fun p => UnchunkedNoHeaderReceivedOwn block p .full u) :=
  Relocatable.bound_left
    (Relocatable.seq (relocatable_authenticatorOwn block u.auth) (relocatable_ptsToU64 u.epoch))
theorem relocatable_unchunkedHeaderReceivedOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (u : HeaderReceived (spqrAuthApi F)) :
    Relocatable 0x50 (fun p => UnchunkedHeaderReceivedOwn block p .full u) :=
  relocatable_seq3 (relocatable_authenticatorOwn block u.auth)
    (relocatable_spqrByteVecOwn block u.hdr) (relocatable_ptsToU64 u.epoch)
theorem relocatable_unchunkedCt1SentOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (u : Ct1Sent (spqrAuthApi F)) :
    Relocatable 0x80 (fun p => UnchunkedCt1SentOwn block p .full u) :=
  relocatable_seq5 (relocatable_authenticatorOwn block u.auth)
    (relocatable_spqrByteVecOwn block u.hdr) (relocatable_spqrByteVecOwn block u.es)
    (relocatable_spqrByteVecOwn block u.ct1) (relocatable_ptsToU64 u.epoch)
theorem relocatable_unchunkedCt1SentEkReceivedOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (u : Ct1SentEkReceived (spqrAuthApi F)) :
    Relocatable 0x80 (fun p => UnchunkedCt1SentEkReceivedOwn block p .full u) :=
  relocatable_seq5 (relocatable_authenticatorOwn block u.auth)
    (relocatable_spqrByteVecOwn block u.es) (relocatable_spqrByteVecOwn block u.ek)
    (relocatable_spqrByteVecOwn block u.ct1) (relocatable_ptsToU64 u.epoch)
theorem relocatable_unchunkedCt2SentOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (u : Ct2Sent (spqrAuthApi F)) :
    Relocatable 0x38 (fun p => UnchunkedCt2SentOwn block p .full u) :=
  Relocatable.bound_left
    (Relocatable.seq (relocatable_authenticatorOwn block u.auth) (relocatable_ptsToU64 u.epoch))
theorem relocatable_chunkedHeaderSentOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F)) :
    Relocatable 0x370 (fun p => ChunkedHeaderSentOwn block p .full s) :=
  relocatable_seq3 (relocatable_polyEncoderOwn block s.sending_ek)
    (relocatable_unchunkedEkSentOwn block s.uc) (relocatable_polyDecoderOwn block s.receiving_ct1)
theorem relocatable_chunkedCt1ReceivedOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received spqrPolyApi (spqrAuthApi F)) :
    Relocatable 0x1f8 (fun p => ChunkedCt1ReceivedOwn block p .full s) :=
  Relocatable.bound_left
    (Relocatable.seq (relocatable_polyEncoderOwn block s.sending_ek)
      (relocatable_unchunkedEkSentCt1ReceivedOwn block s.uc))
theorem relocatable_chunkedEkSentCt1ReceivedOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received
      spqrPolyApi (spqrAuthApi F)) :
    Relocatable 0x1f8 (fun p => ChunkedEkSentCt1ReceivedOwn block p .full s) :=
  Relocatable.bound_left
    (Relocatable.seq (relocatable_unchunkedEkSentCt1ReceivedOwn block s.uc)
      (relocatable_polyDecoderOwn block s.receiving_ct2))
theorem relocatable_chunkedEkReceivedCt1SampledOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled
      spqrPolyApi (spqrAuthApi F)) :
    Relocatable 0x210 (fun p => ChunkedEkReceivedCt1SampledOwn block p .full s) :=
  Relocatable.bound_left
    (Relocatable.seq (relocatable_polyEncoderOwn block s.sending_ct1)
      (relocatable_unchunkedCt1SentEkReceivedOwn block s.uc))
theorem relocatable_chunkedCt2SampledOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled spqrPolyApi (spqrAuthApi F)) :
    Relocatable 0x1c8 (fun p => ChunkedCt2SampledOwn block p .full s) :=
  Relocatable.bound_left
    (Relocatable.seq (relocatable_polyEncoderOwn block s.sending_ct2)
      (relocatable_unchunkedCt2SentOwn block s.uc))
/-- 64-bit tag word at `+0x00` of runtime `States` (`0`/`1` niche for `ct1Sampled`, `2..12` tags). -/
@[expose] def statesTagWord {F : ShaCompress} : States spqrPolyApi (spqrAuthApi F) → BitVec 64
  | .keysUnsampled _ => 2#64
  | .keysSampled _ => 3#64
  | .headerSent _ => 4#64
  | .ct1Received _ => 5#64
  | .ekSentCt1Received _ => 6#64
  | .noHeaderReceived _ => 7#64
  | .headerReceived _ => 8#64
  | .ct1Sampled s =>
    match s.sending_ct1.s with
    | .points _ => 0#64
    | .polys _ => 1#64
  | .ekReceivedCt1Sampled _ => 10#64
  | .ct1Acknowledged _ => 11#64
  | .ct2Sampled _ => 12#64
/-- `0x188`-byte body of `PolyEncoderTag64Own` starting at `ptr + 8` (`bodyPtr`). -/
@[expose] def PolyEncoderBodyOwn (block : BitVec 64 → Nat → SepProp)
    (bodyPtr : BitVec 64) (dq : Dfrac) (enc : PolyEncoder) : SepProp :=
  ∃ₛ pad1 : List (BitVec 8),
    ⌜bodyPtr.toNat + 0x188 ≤ 2 ^ 64 ∧ pad1.length = 4⌝ ∗
    ptsToU32 (bodyPtr + 0x180#64) dq enc.idx ∗
    ptsTo (bodyPtr + 0x184#64) dq pad1 ∗
    match enc.s with
    | .points pts => ⌜pts.length = 16⌝ ∗ PointSliceOwn block bodyPtr dq pts
    | .polys polys => ⌜polys.length = 16⌝ ∗ PolySliceOwn block bodyPtr dq polys
theorem relocatable_polyEncoderBodyOwn (block : BitVec 64 → Nat → SepProp) (enc : PolyEncoder) :
    Relocatable 0x188 (fun p => PolyEncoderBodyOwn block p .full enc) := by
  cases hs : enc.s with
  | points pts =>
    have hbody : ∀ pad1 : List (BitVec 8), pad1.length = 4 → pts.length = 16 →
        Relocatable 0x188 (fun p =>
          PointSliceOwn block p .full pts ∗
          ptsToU32 (p + 0x180#64) .full enc.idx ∗ ptsTo (p + 0x184#64) .full pad1) := by
      intro pad1 hp1 hpts
      have hsl := relocatable_pointSliceOwn block pts; rw [hpts] at hsl
      refine Relocatable.congr (fun p _ => ⟨?_, ?_⟩)
        (Relocatable.seq (Relocatable.seq hsl (relocatable_ptsToU32 enc.idx))
          (relocatable_ptsTo pad1 hp1))
      · change ((PointSliceOwn block p .full pts ∗ ptsToU32 (p + 0x180#64) .full enc.idx) ∗
          ptsTo (p + 0x184#64) .full pad1) ⊢ _; sep_perm
      · change _ ⊢ ((PointSliceOwn block p .full pts ∗ ptsToU32 (p + 0x180#64) .full enc.idx) ∗
          ptsTo (p + 0x184#64) .full pad1); sep_perm
    refine Relocatable.congr (fun p _ => ?_)
      (Relocatable.sepExists fun pad1 => Relocatable.bound_left
        (Relocatable.pure_left (pad1.length = 4 ∧ pts.length = 16) fun ⟨hp1, hpts⟩ => hbody pad1 hp1 hpts))
    constructor
    · apply sepExists_elim; intro pad1; apply pure_sepConj_elim_left; intro hb
      apply pure_sepConj_elim_left; rintro ⟨hp1, hpts⟩
      unfold PolyEncoderBodyOwn; simp only [hs]
      apply Entails.trans _ (sepExists_intro _ pad1)
      refine Entails.trans ?_ (pure_intro_left ⟨hb, hp1⟩)
      refine Entails.trans (by sep_perm : _ ⊢ ptsToU32 (p + 0x180#64) .full enc.idx ∗
        ptsTo (p + 0x184#64) .full pad1 ∗ PointSliceOwn block p .full pts) ?_
      exact sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (pure_intro_left hpts))
    · unfold PolyEncoderBodyOwn; simp only [hs]
      apply sepExists_elim; intro pad1; apply pure_sepConj_elim_left; rintro ⟨hb, hp1⟩
      refine Entails.trans (by sep_perm : _ ⊢ ⌜pts.length = 16⌝ ∗
        (PointSliceOwn block p .full pts ∗ ptsToU32 (p + 0x180#64) .full enc.idx ∗
          ptsTo (p + 0x184#64) .full pad1)) ?_
      apply pure_sepConj_elim_left; intro hpts
      apply Entails.trans _ (sepExists_intro _ pad1)
      exact Entails.trans (pure_intro_left ⟨hp1, hpts⟩) (pure_intro_left hb)
  | polys polys =>
    have hbody : ∀ pad1 : List (BitVec 8), pad1.length = 4 → polys.length = 16 →
        Relocatable 0x188 (fun p =>
          PolySliceOwn block p .full polys ∗
          ptsToU32 (p + 0x180#64) .full enc.idx ∗ ptsTo (p + 0x184#64) .full pad1) := by
      intro pad1 hp1 hpolys
      have hsl := relocatable_polySliceOwn block polys; rw [hpolys] at hsl
      refine Relocatable.congr (fun p _ => ⟨?_, ?_⟩)
        (Relocatable.seq (Relocatable.seq hsl (relocatable_ptsToU32 enc.idx))
          (relocatable_ptsTo pad1 hp1))
      · change ((PolySliceOwn block p .full polys ∗ ptsToU32 (p + 0x180#64) .full enc.idx) ∗
          ptsTo (p + 0x184#64) .full pad1) ⊢ _; sep_perm
      · change _ ⊢ ((PolySliceOwn block p .full polys ∗ ptsToU32 (p + 0x180#64) .full enc.idx) ∗
          ptsTo (p + 0x184#64) .full pad1); sep_perm
    refine Relocatable.congr (fun p _ => ?_)
      (Relocatable.sepExists fun pad1 => Relocatable.bound_left
        (Relocatable.pure_left (pad1.length = 4 ∧ polys.length = 16)
          fun ⟨hp1, hpolys⟩ => hbody pad1 hp1 hpolys))
    constructor
    · apply sepExists_elim; intro pad1; apply pure_sepConj_elim_left; intro hb
      apply pure_sepConj_elim_left; rintro ⟨hp1, hpolys⟩
      unfold PolyEncoderBodyOwn; simp only [hs]
      apply Entails.trans _ (sepExists_intro _ pad1)
      refine Entails.trans ?_ (pure_intro_left ⟨hb, hp1⟩)
      refine Entails.trans (by sep_perm : _ ⊢ ptsToU32 (p + 0x180#64) .full enc.idx ∗
        ptsTo (p + 0x184#64) .full pad1 ∗ PolySliceOwn block p .full polys) ?_
      exact sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (pure_intro_left hpolys))
    · unfold PolyEncoderBodyOwn; simp only [hs]
      apply sepExists_elim; intro pad1; apply pure_sepConj_elim_left; rintro ⟨hb, hp1⟩
      refine Entails.trans (by sep_perm : _ ⊢ ⌜polys.length = 16⌝ ∗
        (PolySliceOwn block p .full polys ∗ ptsToU32 (p + 0x180#64) .full enc.idx ∗
          ptsTo (p + 0x184#64) .full pad1)) ?_
      apply pure_sepConj_elim_left; intro hpolys
      apply Entails.trans _ (sepExists_intro _ pad1)
      exact Entails.trans (pure_intro_left ⟨hp1, hpolys⟩) (pure_intro_left hb)
/-- `0x398 = 920` B payload body of runtime `States` starting at `ptr + 8` (`bodyPtr`). -/
@[expose] def StatesBodyOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (bodyPtr : BitVec 64) (dq : Dfrac)
    (st : States spqrPolyApi (spqrAuthApi F)) : SepProp :=
  match st with
  | .keysUnsampled s =>
    ∃ₛ tail : List (BitVec 8),
      ⌜bodyPtr.toNat + 0x398 ≤ 2 ^ 64 ∧ tail.length = 864⌝ ∗
      UnchunkedKeysUnsampledOwn block bodyPtr dq s.uc ∗
      ptsTo (bodyPtr + 0x38#64) dq tail
  | .keysSampled s =>
    ∃ₛ tail : List (BitVec 8),
      ⌜bodyPtr.toNat + 0x398 ≤ 2 ^ 64 ∧ tail.length = 416⌝ ∗
      PolyEncoderOwn block bodyPtr dq s.sending_hdr ∗
      UnchunkedHeaderSentOwn block (bodyPtr + 0x190#64) dq s.uc ∗
      ptsTo (bodyPtr + 0x1f8#64) dq tail
  | .headerSent s =>
    ∃ₛ tail : List (BitVec 8),
      ⌜bodyPtr.toNat + 0x398 ≤ 2 ^ 64 ∧ tail.length = 40⌝ ∗
      ChunkedHeaderSentOwn block bodyPtr dq s ∗
      ptsTo (bodyPtr + 0x370#64) dq tail
  | .ct1Received s =>
    ∃ₛ tail : List (BitVec 8),
      ⌜bodyPtr.toNat + 0x398 ≤ 2 ^ 64 ∧ tail.length = 416⌝ ∗
      ChunkedCt1ReceivedOwn block bodyPtr dq s ∗
      ptsTo (bodyPtr + 0x1f8#64) dq tail
  | .ekSentCt1Received s =>
    ∃ₛ tail : List (BitVec 8),
      ⌜bodyPtr.toNat + 0x398 ≤ 2 ^ 64 ∧ tail.length = 416⌝ ∗
      ChunkedEkSentCt1ReceivedOwn block bodyPtr dq s ∗
      ptsTo (bodyPtr + 0x1f8#64) dq tail
  | .noHeaderReceived s =>
    ∃ₛ tail : List (BitVec 8),
      ⌜bodyPtr.toNat + 0x398 ≤ 2 ^ 64 ∧ tail.length = 464⌝ ∗
      UnchunkedNoHeaderReceivedOwn block bodyPtr dq s.uc ∗
      PolyDecoderOwn block (bodyPtr + 0x38#64) dq s.receiving_hdr ∗
      ptsTo (bodyPtr + 0x1c8#64) dq tail
  | .headerReceived s =>
    ∃ₛ tail : List (BitVec 8),
      ⌜bodyPtr.toNat + 0x398 ≤ 2 ^ 64 ∧ tail.length = 440⌝ ∗
      UnchunkedHeaderReceivedOwn block bodyPtr dq s.uc ∗
      PolyDecoderOwn block (bodyPtr + 0x50#64) dq s.receiving_ek ∗
      ptsTo (bodyPtr + 0x1e0#64) dq tail
  | .ct1Sampled s =>
    ⌜bodyPtr.toNat + 0x398 ≤ 2 ^ 64⌝ ∗
    PolyEncoderBodyOwn block bodyPtr dq s.sending_ct1 ∗
    UnchunkedCt1SentOwn block (bodyPtr + 0x188#64) dq s.uc ∗
    PolyDecoderOwn block (bodyPtr + 0x208#64) dq s.receiving_ek
  | .ekReceivedCt1Sampled s =>
    ∃ₛ tail : List (BitVec 8),
      ⌜bodyPtr.toNat + 0x398 ≤ 2 ^ 64 ∧ tail.length = 392⌝ ∗
      ChunkedEkReceivedCt1SampledOwn block bodyPtr dq s ∗
      ptsTo (bodyPtr + 0x210#64) dq tail
  | .ct1Acknowledged s =>
    ∃ₛ tail : List (BitVec 8),
      ⌜bodyPtr.toNat + 0x398 ≤ 2 ^ 64 ∧ tail.length = 392⌝ ∗
      UnchunkedCt1SentOwn block bodyPtr dq s.uc ∗
      PolyDecoderOwn block (bodyPtr + 0x80#64) dq s.receiving_ek ∗
      ptsTo (bodyPtr + 0x210#64) dq tail
  | .ct2Sampled s =>
    ∃ₛ tail : List (BitVec 8),
      ⌜bodyPtr.toNat + 0x398 ≤ 2 ^ 64 ∧ tail.length = 464⌝ ∗
      ChunkedCt2SampledOwn block bodyPtr dq s ∗
      ptsTo (bodyPtr + 0x1c8#64) dq tail
theorem relocatable_statesBodyOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (st : States spqrPolyApi (spqrAuthApi F)) :
    Relocatable 0x398 (fun p => StatesBodyOwn block p .full st) := by
  cases st with
  | keysUnsampled s =>
    exact relocatable_padded (tlen := 864) (relocatable_unchunkedKeysUnsampledOwn block s.uc)
  | keysSampled s =>
    refine Relocatable.congr (fun p _ => ?_)
      (relocatable_padded (tlen := 416)
        (Relocatable.seq (relocatable_polyEncoderOwn block s.sending_hdr)
          (relocatable_unchunkedHeaderSentOwn block s.uc)))
    constructor <;> {
      apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro h
      apply Entails.trans _ (sepExists_intro _ tail)
      refine Entails.trans ?_ (pure_intro_left h); sep_perm
    }
  | headerSent s =>
    exact relocatable_padded (tlen := 40) (relocatable_chunkedHeaderSentOwn block s)
  | ct1Received s =>
    exact relocatable_padded (tlen := 416) (relocatable_chunkedCt1ReceivedOwn block s)
  | ekSentCt1Received s =>
    exact relocatable_padded (tlen := 416) (relocatable_chunkedEkSentCt1ReceivedOwn block s)
  | noHeaderReceived s =>
    refine Relocatable.congr (fun p _ => ?_)
      (relocatable_padded (tlen := 464)
        (Relocatable.seq (relocatable_unchunkedNoHeaderReceivedOwn block s.uc)
          (relocatable_polyDecoderOwn block s.receiving_hdr)))
    constructor <;> {
      apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro h
      apply Entails.trans _ (sepExists_intro _ tail)
      refine Entails.trans ?_ (pure_intro_left h); sep_perm
    }
  | headerReceived s =>
    refine Relocatable.congr (fun p _ => ?_)
      (relocatable_padded (tlen := 440)
        (Relocatable.seq (relocatable_unchunkedHeaderReceivedOwn block s.uc)
          (relocatable_polyDecoderOwn block s.receiving_ek)))
    constructor <;> {
      apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro h
      apply Entails.trans _ (sepExists_intro _ tail)
      refine Entails.trans ?_ (pure_intro_left h); sep_perm
    }
  | ct1Sampled s =>
    exact relocatable_seq3 (relocatable_polyEncoderBodyOwn block s.sending_ct1)
      (relocatable_unchunkedCt1SentOwn block s.uc)
      (relocatable_polyDecoderOwn block s.receiving_ek)
  | ekReceivedCt1Sampled s =>
    exact relocatable_padded (tlen := 392) (relocatable_chunkedEkReceivedCt1SampledOwn block s)
  | ct1Acknowledged s =>
    refine Relocatable.congr (fun p _ => ?_)
      (relocatable_padded (tlen := 392)
        (Relocatable.seq (relocatable_unchunkedCt1SentOwn block s.uc)
          (relocatable_polyDecoderOwn block s.receiving_ek)))
    constructor <;> {
      apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro h
      apply Entails.trans _ (sepExists_intro _ tail)
      refine Entails.trans ?_ (pure_intro_left h); sep_perm
    }
  | ct2Sampled s =>
    exact relocatable_padded (tlen := 464) (relocatable_chunkedCt2SampledOwn block s)
private theorem polyEncoderTag64Own_iff (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (enc : PolyEncoder)
    (h190 : ptr.toNat + 0x190 ≤ 2 ^ 64) (hb_enc : (ptr + 8#64).toNat + 0x188 ≤ 2 ^ 64) :
    let tag := match enc.s with | .points _ => 0#64 | .polys _ => 1#64
    (PolyEncoderTag64Own block ptr dq enc ⊢
      ptsToU64 ptr dq tag ∗ PolyEncoderBodyOwn block (ptr + 8#64) dq enc) ∧
    ((ptsToU64 ptr dq tag ∗ PolyEncoderBodyOwn block (ptr + 8#64) dq enc) ⊢
      PolyEncoderTag64Own block ptr dq enc) := by
  dsimp only
  cases hs : enc.s with
  | points pts =>
    constructor
    · unfold PolyEncoderTag64Own PolyEncoderBodyOwn; simp only [hs, BitVec.add_assoc]
      apply sepExists_elim; intro pad1; apply pure_sepConj_elim_left; rintro ⟨_, hp1⟩
      refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 ptr dq 0#64 ∗
        (ptsToU32 (ptr + 392#64) dq enc.idx ∗ ptsTo (ptr + 396#64) dq pad1 ∗
          ⌜pts.length = 16⌝ ∗ PointSliceOwn block (ptr + 8#64) dq pts)) ?_
      refine sepConj_mono Entails.rfl ?_
      apply Entails.trans _ (sepExists_intro _ pad1)
      exact pure_intro_left ⟨hb_enc, hp1⟩
    · unfold PolyEncoderTag64Own PolyEncoderBodyOwn; simp only [hs, BitVec.add_assoc]
      rw [AtomSep.sepConj_comm, AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro pad1
      simp only [AtomSep.sepConj_assoc]; apply pure_sepConj_elim_left; rintro ⟨_, hp1⟩
      apply Entails.trans _ (sepExists_intro _ pad1)
      refine Entails.trans ?_ (pure_intro_left ⟨h190, hp1⟩); sep_perm
  | polys polys =>
    constructor
    · unfold PolyEncoderTag64Own PolyEncoderBodyOwn; simp only [hs, BitVec.add_assoc]
      apply sepExists_elim; intro pad1; apply pure_sepConj_elim_left; rintro ⟨_, hp1⟩
      refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 ptr dq 1#64 ∗
        (ptsToU32 (ptr + 392#64) dq enc.idx ∗ ptsTo (ptr + 396#64) dq pad1 ∗
          ⌜polys.length = 16⌝ ∗ PolySliceOwn block (ptr + 8#64) dq polys)) ?_
      refine sepConj_mono Entails.rfl ?_
      apply Entails.trans _ (sepExists_intro _ pad1)
      exact pure_intro_left ⟨hb_enc, hp1⟩
    · unfold PolyEncoderTag64Own PolyEncoderBodyOwn; simp only [hs, BitVec.add_assoc]
      rw [AtomSep.sepConj_comm, AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro pad1
      simp only [AtomSep.sepConj_assoc]; apply pure_sepConj_elim_left; rintro ⟨_, hp1⟩
      apply Entails.trans _ (sepExists_intro _ pad1)
      refine Entails.trans ?_ (pure_intro_left ⟨h190, hp1⟩); sep_perm
theorem statesOwn_iff_tag_and_body {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac)
    (st : States spqrPolyApi (spqrAuthApi F)) (hbnd : ptr.toNat + 0x3a0 ≤ 2 ^ 64) :
    (StatesOwn block ptr dq st ⊢
      ptsToU64 ptr dq (statesTagWord st) ∗ StatesBodyOwn block (ptr + 8#64) dq st) ∧
    ((ptsToU64 ptr dq (statesTagWord st) ∗ StatesBodyOwn block (ptr + 8#64) dq st) ⊢
      StatesOwn block ptr dq st) := by
  have hb8 : (ptr + 8#64).toNat + 0x398 ≤ 2 ^ 64 :=
    LibsignalBinary.Proofs.Cli.SpqrSendReloc.add_ofNat_bound (n1 := 8) (n2 := 0x398) hbnd
  cases st with
  | keysUnsampled s | headerSent s | ct1Received s | ekSentCt1Received s
  | ekReceivedCt1Sampled s | ct2Sampled s
  | keysSampled s | noHeaderReceived s | headerReceived s | ct1Acknowledged s =>
    constructor
    · unfold StatesOwn StatesBodyOwn statesTagWord; dsimp only
      apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; rintro ⟨_, ht⟩
      refine sepConj_mono Entails.rfl ?_
      apply Entails.trans _ (sepExists_intro _ tail)
      refine Entails.trans ?_ (pure_intro_left ⟨hb8, ht⟩)
      simp only [BitVec.add_assoc]; sep_perm
    · unfold StatesOwn StatesBodyOwn statesTagWord; dsimp only
      rw [AtomSep.sepConj_comm, AtomSep.sepExists_sepConj_left]
      apply sepExists_elim; intro tail
      rw [AtomSep.sepConj_assoc]; apply pure_sepConj_elim_left; rintro ⟨_, ht⟩
      apply Entails.trans _ (sepExists_intro _ tail)
      refine Entails.trans ?_ (pure_intro_left ⟨hbnd, ht⟩)
      simp only [BitVec.add_assoc]; sep_perm
  | ct1Sampled s =>
    have hiff := polyEncoderTag64Own_iff block ptr dq s.sending_ct1 (by omega) (by omega)
    constructor
    · unfold StatesOwn StatesBodyOwn statesTagWord; dsimp only
      apply pure_sepConj_elim_left; intro _
      refine Entails.trans (sepConj_mono hiff.1 Entails.rfl) ?_
      rw [AtomSep.sepConj_assoc]; refine sepConj_mono Entails.rfl ?_
      simp only [BitVec.add_assoc]; exact pure_intro_left hb8
    · unfold StatesOwn StatesBodyOwn statesTagWord; dsimp only
      rw [AtomSep.sepConj_comm, AtomSep.sepConj_assoc]
      apply pure_sepConj_elim_left; intro _
      refine pure_sepConj_intro_left hbnd ?_
      simp only [BitVec.add_assoc]
      refine Entails.trans ?_ (sepConj_mono hiff.2 Entails.rfl)
      sep_perm
theorem relocatable_statesOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (st : States spqrPolyApi (spqrAuthApi F)) :
    Relocatable 0x3a0 (fun p => StatesOwn block p .full st) :=
  Relocatable.congr
    (fun p hp => ⟨(statesOwn_iff_tag_and_body block p .full st hp).2,
      (statesOwn_iff_tag_and_body block p .full st hp).1⟩)
    (Relocatable.seq (relocatable_ptsToU64 (statesTagWord st))
      (relocatable_statesBodyOwn block st))
/-! ## 3. Protobuf `V1StatePBOwn` & `OptPqRatchetInnerPBOwn` Relocation (`0xe0` B) -/
theorem relocatable_spqrNestedByteVecOwn (block : BitVec 64 → Nat → SepProp)
    (vecs : List (List (BitVec 8))) :
    Relocatable 24 (fun p => SpqrNestedByteVecOwn block p .full vecs) := by
  unfold SpqrNestedByteVecOwn
  apply Relocatable.sepExists; intro cap
  apply Relocatable.sepExists; intro bufPtr
  let R :=
    if cap = 0 then emp
    else LibsignalBinary.Proofs.Cli.SpqrSendDefs.SpqrByteVecSliceOwn block bufPtr .full vecs ∗
      (if Dfrac.full = .full then
         ptsToUninit (bufPtr + BitVec.ofNat 64 (vecs.length * 24)) ((cap - vecs.length) * 24) ∗
         block bufPtr (cap * 24)
       else emp)
  let φ := vecs.length ≤ cap ∧ cap * 24 < 2 ^ 63 ∧
    bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + cap * 24 ≤ 2 ^ 64
  refine Relocatable.congr (fun p _ => ⟨?_, ?_⟩)
    (Relocatable.bound_left (Relocatable.pure_left φ fun _ => Relocatable.frame_const R
      (relocatable_vecHdr24 (BitVec.ofNat 64 cap) bufPtr (BitVec.ofNat 64 vecs.length))))
  · apply pure_sepConj_elim_left; intro hb; apply pure_sepConj_elim_left; intro hφ
    refine Entails.trans ?_ (pure_intro_left ⟨hb, hφ⟩); dsimp only [R]; sep_perm
  · dsimp only [R]; apply pure_sepConj_elim_left; rintro ⟨hb, hφ⟩
    refine Entails.trans ?_ (pure_intro_left hb)
    refine Entails.trans ?_ (pure_intro_left hφ); sep_perm
theorem relocatable_optProtoAuthenticatorOwn (block : BitVec 64 → Nat → SepProp)
    (opt : Option ProtoAuthenticator) :
    Relocatable 0x30 (fun p => OptProtoAuthenticatorOwn block p .full opt) := by
  cases opt with
  | none => exact relocatable_niche_none vecNoneNicheWord 40
  | some a =>
    exact Relocatable.bound_left
      (Relocatable.seq (relocatable_spqrByteVecOwn block a.rootKey)
        (relocatable_spqrByteVecOwn block a.macKey))
theorem relocatable_optPolyEncoderPBOwn (block : BitVec 64 → Nat → SepProp)
    (opt : Option PolynomialEncoder) :
    Relocatable 0x38 (fun p => OptPolyEncoderPBOwn block p .full opt) := by
  cases opt with
  | none => exact relocatable_niche_none vecNoneNicheWord 48
  | some pb =>
    unfold OptPolyEncoderPBOwn PolynomialEncoderPBOwn ProtoPolyEncoderOwn
    refine Relocatable.congr (fun p _ => ?_)
      (relocatable_padded (tlen := 4)
        (Relocatable.seq (Relocatable.seq
          (relocatable_spqrNestedByteVecOwn block (pbToProtoPolyEncoder pb).pts)
          (relocatable_spqrNestedByteVecOwn block (pbToProtoPolyEncoder pb).polys))
          (relocatable_ptsToU32 (pbToProtoPolyEncoder pb).idx)))
    constructor <;> {
      dsimp only; apply sepExists_elim; intro pad; apply pure_sepConj_elim_left; intro h
      apply Entails.trans _ (sepExists_intro _ pad)
      exact Entails.trans (by sep_perm) (pure_intro_left h)
    }
theorem relocatable_optPolyDecoderPBOwn (block : BitVec 64 → Nat → SepProp)
    (opt : Option PolynomialDecoder) :
    Relocatable 0x28 (fun p => OptPolyDecoderPBOwn block p .full opt) := by
  cases opt with
  | none => exact relocatable_niche_none vecNoneNicheWord 32
  | some pb =>
    unfold OptPolyDecoderPBOwn PolynomialDecoderPBOwn ProtoPolyDecoderOwn
    let q := pbToProtoPolyDecoder pb
    refine Relocatable.congr (fun p _ => ?_)
      (relocatable_padded (tlen := 7)
        (Relocatable.seq (Relocatable.seq (Relocatable.seq
          (relocatable_spqrNestedByteVecOwn block q.pts)
          (relocatable_ptsToU32 q.ptsNeeded))
          (relocatable_ptsToU32 q.polys))
          (relocatable_ptsToU8 (if q.isComplete then 1#8 else 0#8))))
    constructor <;> {
      dsimp only [q]; apply sepExists_elim; intro pad; apply pure_sepConj_elim_left; intro h
      apply Entails.trans _ (sepExists_intro _ pad)
      exact Entails.trans (by sep_perm) (pure_intro_left h)
    }
private theorem reloc_optUcKu (block : BitVec 64 → Nat → SepProp)
    (opt : Option V1State.Unchunked.KeysUnsampled) :
    Relocatable 0x38 (fun p => OptUnchunkedKeysUnsampledPBOwn block p .full opt) := by
  cases opt with
  | none => exact relocatable_niche_none nicheMinus2Word 48
  | some u =>
    exact Relocatable.bound_left (Relocatable.seq
      (relocatable_optProtoAuthenticatorOwn block u.auth) (relocatable_ptsToU64 u.epoch))
private theorem reloc_optUcHs (block : BitVec 64 → Nat → SepProp)
    (opt : Option V1State.Unchunked.HeaderSent) :
    Relocatable 0x68 (fun p => OptUnchunkedHeaderSentPBOwn block p .full opt) := by
  cases opt with
  | none => exact relocatable_niche_none vecNoneNicheWord 96
  | some u =>
    exact relocatable_seq4 (relocatable_spqrByteVecOwn block u.ek)
      (relocatable_spqrByteVecOwn block u.dk)
      (relocatable_optProtoAuthenticatorOwn block u.auth) (relocatable_ptsToU64 u.epoch)
private theorem reloc_optUcEk (block : BitVec 64 → Nat → SepProp)
    (opt : Option V1State.Unchunked.EkSent) :
    Relocatable 0x50 (fun p => OptUnchunkedEkSentPBOwn block p .full opt) := by
  cases opt with
  | none => exact relocatable_niche_none vecNoneNicheWord 72
  | some u =>
    exact relocatable_seq3 (relocatable_spqrByteVecOwn block u.dk)
      (relocatable_optProtoAuthenticatorOwn block u.auth) (relocatable_ptsToU64 u.epoch)
private theorem reloc_optUcEkCt1 (block : BitVec 64 → Nat → SepProp)
    (opt : Option V1State.Unchunked.EkSentCt1Received) :
    Relocatable 0x68 (fun p => OptUnchunkedEkSentCt1ReceivedPBOwn block p .full opt) := by
  cases opt with
  | none => exact relocatable_niche_none vecNoneNicheWord 96
  | some u =>
    exact relocatable_seq4 (relocatable_spqrByteVecOwn block u.dk)
      (relocatable_spqrByteVecOwn block u.ct1)
      (relocatable_optProtoAuthenticatorOwn block u.auth) (relocatable_ptsToU64 u.epoch)
private theorem reloc_optUcNhr (block : BitVec 64 → Nat → SepProp)
    (opt : Option V1State.Unchunked.NoHeaderReceived) :
    Relocatable 0x38 (fun p => OptUnchunkedNoHeaderReceivedPBOwn block p .full opt) := by
  cases opt with
  | none => exact relocatable_niche_none nicheMinus2Word 48
  | some u =>
    exact Relocatable.bound_left (Relocatable.seq
      (relocatable_optProtoAuthenticatorOwn block u.auth) (relocatable_ptsToU64 u.epoch))
private theorem reloc_optUcHr (block : BitVec 64 → Nat → SepProp)
    (opt : Option V1State.Unchunked.HeaderReceived) :
    Relocatable 0x50 (fun p => OptUnchunkedHeaderReceivedPBOwn block p .full opt) := by
  cases opt with
  | none => exact relocatable_niche_none vecNoneNicheWord 72
  | some u =>
    exact relocatable_seq3 (relocatable_spqrByteVecOwn block u.hdr)
      (relocatable_optProtoAuthenticatorOwn block u.auth) (relocatable_ptsToU64 u.epoch)
private theorem reloc_optUcCt1 (block : BitVec 64 → Nat → SepProp)
    (opt : Option V1State.Unchunked.Ct1Sent) :
    Relocatable 0x80 (fun p => OptUnchunkedCt1SentPBOwn block p .full opt) := by
  cases opt with
  | none => exact relocatable_niche_none vecNoneNicheWord 120
  | some u =>
    exact relocatable_seq5 (relocatable_spqrByteVecOwn block u.hdr)
      (relocatable_spqrByteVecOwn block u.es) (relocatable_spqrByteVecOwn block u.ct1)
      (relocatable_optProtoAuthenticatorOwn block u.auth) (relocatable_ptsToU64 u.epoch)
private theorem reloc_optUcCt1Ek (block : BitVec 64 → Nat → SepProp)
    (opt : Option V1State.Unchunked.Ct1SentEkReceived) :
    Relocatable 0x80 (fun p => OptUnchunkedCt1SentEkReceivedPBOwn block p .full opt) := by
  cases opt with
  | none => exact relocatable_niche_none vecNoneNicheWord 120
  | some u =>
    exact relocatable_seq5 (relocatable_spqrByteVecOwn block u.es)
      (relocatable_spqrByteVecOwn block u.ek) (relocatable_spqrByteVecOwn block u.ct1)
      (relocatable_optProtoAuthenticatorOwn block u.auth) (relocatable_ptsToU64 u.epoch)

private theorem reloc_optUcCt2 (block : BitVec 64 → Nat → SepProp)
    (opt : Option V1State.Unchunked.Ct2Sent) :
    Relocatable 0x38 (fun p => OptUnchunkedCt2SentPBOwn block p .full opt) := by
  cases opt with
  | none => exact relocatable_niche_none nicheMinus2Word 48
  | some u =>
    exact Relocatable.bound_left (Relocatable.seq
      (relocatable_optProtoAuthenticatorOwn block u.auth) (relocatable_ptsToU64 u.epoch))

theorem relocatable_v1StatePBOwn (block : BitVec 64 → Nat → SepProp) (pb : V1State) :
    Relocatable 0xe0 (fun p => V1StatePBOwn block p .full pb) := by
  unfold V1StatePBOwn
  cases pb.innerState with
  | none => exact relocatable_niche_none nicheMinus2Word 216
  | some inner =>
    cases inner with
    | keysUnsampled v =>
      exact relocatable_tagged_padded 0x8000000000000000#64 (tlen := 160) (reloc_optUcKu block v.uc)
    | keysSampled v =>
      exact relocatable_tagged_padded 0x8000000000000001#64 (tlen := 56)
        (Relocatable.bound_left (Relocatable.seq (reloc_optUcHs block v.uc)
          (relocatable_optPolyEncoderPBOwn block v.sendingHdr)))
    | headerSent v =>
      exact relocatable_tagged_padded 0x8000000000000002#64 (tlen := 40)
        (relocatable_seq3 (reloc_optUcEk block v.uc)
          (relocatable_optPolyEncoderPBOwn block v.sendingEk)
          (relocatable_optPolyDecoderPBOwn block v.receivingCt1))
    | ct1Received v =>
      exact relocatable_tagged_padded 0x8000000000000003#64 (tlen := 56)
        (Relocatable.bound_left (Relocatable.seq (reloc_optUcEkCt1 block v.uc)
          (relocatable_optPolyEncoderPBOwn block v.sendingEk)))
    | ekSentCt1Received v =>
      exact relocatable_tagged_padded 0x8000000000000004#64 (tlen := 72)
        (Relocatable.bound_left (Relocatable.seq (reloc_optUcEkCt1 block v.uc)
          (relocatable_optPolyDecoderPBOwn block v.receivingCt2)))
    | noHeaderReceived v =>
      exact relocatable_tagged_padded 0x8000000000000005#64 (tlen := 120)
        (Relocatable.bound_left (Relocatable.seq
          (relocatable_optPolyDecoderPBOwn block v.receivingHdr) (reloc_optUcNhr block v.uc)))
    | headerReceived v =>
      exact relocatable_tagged_padded 0x8000000000000006#64 (tlen := 96)
        (Relocatable.bound_left (Relocatable.seq (reloc_optUcHr block v.uc)
          (relocatable_optPolyDecoderPBOwn block v.receivingEk)))
    | ct1Sampled v =>
      exact relocatable_seq3 (reloc_optUcCt1 block v.uc)
        (relocatable_optPolyEncoderPBOwn block v.sendingCt1)
        (relocatable_optPolyDecoderPBOwn block v.receivingEk)
    | ekReceivedCt1Sampled v =>
      exact relocatable_tagged_padded 0x8000000000000008#64 (tlen := 32)
        (Relocatable.bound_left (Relocatable.seq (reloc_optUcCt1Ek block v.uc)
          (relocatable_optPolyEncoderPBOwn block v.sendingCt1)))
    | ct1Acknowledged v =>
      exact relocatable_tagged_padded 0x8000000000000009#64 (tlen := 48)
        (Relocatable.bound_left (Relocatable.seq (reloc_optUcCt1 block v.uc)
          (relocatable_optPolyDecoderPBOwn block v.receivingEk)))
    | ct2Sampled v =>
      exact relocatable_tagged_padded 0x800000000000000a#64 (tlen := 104)
        (Relocatable.bound_left (Relocatable.seq
          (relocatable_optPolyEncoderPBOwn block v.sendingCt2) (reloc_optUcCt2 block v.uc)))

theorem relocatable_optPqRatchetInnerPBOwn (block : BitVec 64 → Nat → SepProp)
    (opt : Option PqRatchetState.Inner) :
    Relocatable 0xe0 (fun p => OptPqRatchetInnerPBOwn block p .full opt) := by
  cases opt with
  | none => exact relocatable_niche_none nicheMinus3Word 216
  | some inner =>
    cases inner with
    | v1 v => exact relocatable_v1StatePBOwn block v

end LibsignalBinary.Proofs.Cli.SpqrSendRelocStates
