/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Spqr.TopApiJoin -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.StatesDefs
import LibsignalBinary.Proofs.Spqr.TopApiRelocBase

/-!
# SPQR v1.6.0 `spqr::recv` `States` Relocation, Word-0 Niche Inspection, & `RecvRelocFacts` (`TopApiReloc`)

Completes `recvRelocFacts_ok` (`RecvRelocFacts F block`) by proving `Relocatable 928` for runtime
`StatesOwn` and the `-3` niche word-0 decomposition `inner_word0` for `OptPqRatchetInnerPBOwn` in
**Export 32** (`spqr::recv`) of ([LibsignalBinary](../../../README.md)).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.TopApiReloc

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp Dfrac Entails Reaches emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  sepConj_mono sepExists_intro sepExists_elim
  pure_sepConj_elim_left
)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  PolyEncoder V1State PqRatchetState States
  spqrPolyApi spqrAuthApi
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk (
  KeysUnsampled HeaderSent EkSent EkSentCt1Received
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt (
  NoHeaderReceived HeaderReceived Ct1Sent Ct1SentEkReceived Ct2Sent
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn PointSliceOwn PolySliceOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  nicheMinus2Word nicheMinus3Word
  OptProtoAuthenticatorOwn OptPolyEncoderPBOwn OptPolyDecoderPBOwn
  UnchunkedCt1SentPBOwn OptUnchunkedCt1SentPBOwn
  ChunkedCt1SampledPBOwn V1StatePBOwn OptPqRatchetInnerPBOwn
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  PolyEncoderTag64Own
  UnchunkedKeysUnsampledOwn UnchunkedHeaderSentOwn UnchunkedEkSentOwn
  UnchunkedEkSentCt1ReceivedOwn UnchunkedNoHeaderReceivedOwn UnchunkedHeaderReceivedOwn
  UnchunkedCt1SentOwn UnchunkedCt1SentEkReceivedOwn UnchunkedCt2SentOwn
  ChunkedHeaderSentOwn ChunkedCt1ReceivedOwn ChunkedEkSentCt1ReceivedOwn
  ChunkedEkReceivedCt1SampledOwn ChunkedCt2SampledOwn StatesOwn
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  Relocatable add_ofNat_bound
  relocatable_ptsTo relocatable_ptsToU32 relocatable_ptsToU64
  relocatable_spqrByteVecOwn relocatable_authenticatorOwn
  relocatable_pointSliceOwn relocatable_polySliceOwn
  relocatable_polyEncoderOwn relocatable_polyDecoderOwn
  reaches_exists_elim_left
)
open LibsignalBinary.Proofs.Spqr.TopApiRelocBase (
  pure_intro_left reloc_bound_and_pure
  reloc_seq2 reloc_seq3 reloc_seq4 reloc_seq5 reloc_seq8
  reloc_tagged_tail reloc_tagged2_tail
  reloc_spqrErrorOwn reloc_messageOwn reloc_chainOwn
  reloc_optVersionNegotiationPB reloc_chainPB reloc_optChainPB
  reloc_optProtoAuth reloc_optPolyEncoderPB reloc_optPolyDecoderPB
  reloc_chunkedKeysUnsampledPB reloc_chunkedKeysSampledPB reloc_chunkedHeaderSentPB
  reloc_chunkedCt1ReceivedPB reloc_chunkedEkSentCt1ReceivedPB reloc_chunkedNoHeaderReceivedPB
  reloc_chunkedHeaderReceivedPB reloc_chunkedEkReceivedCt1SampledPB
  reloc_chunkedCt1AcknowledgedPB reloc_chunkedCt2SampledPB
  reloc_v1StatePB reloc_optPqRatchetInnerPB reloc_pqRatchetStatePB
)
open LibsignalBinary.Proofs.Spqr.TopApiJoin (RecvRelocFacts)

/-! ## 1. Runtime `StatesOwn` (`928` B) Relocation -/

private theorem reloc_polyEncoderTag64Own (block : BitVec 64 → Nat → SepProp)
    (enc : PolyEncoder) :
    Relocatable 0x190 (fun p => PolyEncoderTag64Own block p .full enc) := by
  cases hs : enc.s with
  | points pts =>
    have hcore : Relocatable 0x190 (fun p =>
        ∃ₛ pad1 : List (BitVec 8),
          ⌜p.toNat + 0x190 ≤ 2 ^ 64 ∧ pad1.length = 4 ∧ pts.length = 16⌝ ∗
          ptsToU64 p .full 0#64 ∗
          PointSliceOwn block (p + 8#64) .full pts ∗
          ptsToU32 (p + 0x188#64) .full enc.idx ∗
          ptsTo (p + 0x18c#64) .full pad1) := by
      apply Relocatable.sepExists; intro pad1
      refine reloc_bound_and_pure fun ⟨hp1, hpts⟩ => ?_
      have hslice := relocatable_pointSliceOwn block pts
      rw [hpts] at hslice
      exact reloc_seq4 (relocatable_ptsToU64 0#64) hslice
        (relocatable_ptsToU32 enc.idx) (relocatable_ptsTo pad1 hp1)
    refine Relocatable.congr (fun p _ => ⟨?_, ?_⟩) hcore
    · apply sepExists_elim; intro pad1
      apply pure_sepConj_elim_left; rintro ⟨hbnd, hp1, hpts⟩
      unfold PolyEncoderTag64Own
      simp only [hs]
      apply Entails.trans _ (sepExists_intro _ pad1)
      refine Entails.trans ?_ (pure_intro_left ⟨hbnd, hp1⟩)
      refine Entails.trans (by sep_perm : _ ⊢
        ptsToU32 (p + 0x188#64) .full enc.idx ∗
        ptsTo (p + 0x18c#64) .full pad1 ∗
        (ptsToU64 p .full 0#64 ∗ PointSliceOwn block (p + 8#64) .full pts)) ?_
      exact sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (pure_intro_left hpts))
    · unfold PolyEncoderTag64Own
      simp only [hs]
      apply sepExists_elim; intro pad1
      apply pure_sepConj_elim_left; rintro ⟨hbnd, hp1⟩
      refine Entails.trans (by sep_perm : _ ⊢ ⌜pts.length = 16⌝ ∗
        (ptsToU64 p .full 0#64 ∗ PointSliceOwn block (p + 8#64) .full pts ∗
          ptsToU32 (p + 0x188#64) .full enc.idx ∗ ptsTo (p + 0x18c#64) .full pad1)) ?_
      apply pure_sepConj_elim_left; intro hpts
      apply Entails.trans _ (sepExists_intro _ pad1)
      exact pure_intro_left ⟨hbnd, hp1, hpts⟩
  | polys polys =>
    have hcore : Relocatable 0x190 (fun p =>
        ∃ₛ pad1 : List (BitVec 8),
          ⌜p.toNat + 0x190 ≤ 2 ^ 64 ∧ pad1.length = 4 ∧ polys.length = 16⌝ ∗
          ptsToU64 p .full 1#64 ∗
          PolySliceOwn block (p + 8#64) .full polys ∗
          ptsToU32 (p + 0x188#64) .full enc.idx ∗
          ptsTo (p + 0x18c#64) .full pad1) := by
      apply Relocatable.sepExists; intro pad1
      refine reloc_bound_and_pure fun ⟨hp1, hpolys⟩ => ?_
      have hslice := relocatable_polySliceOwn block polys
      rw [hpolys] at hslice
      exact reloc_seq4 (relocatable_ptsToU64 1#64) hslice
        (relocatable_ptsToU32 enc.idx) (relocatable_ptsTo pad1 hp1)
    refine Relocatable.congr (fun p _ => ⟨?_, ?_⟩) hcore
    · apply sepExists_elim; intro pad1
      apply pure_sepConj_elim_left; rintro ⟨hbnd, hp1, hpolys⟩
      unfold PolyEncoderTag64Own
      simp only [hs]
      apply Entails.trans _ (sepExists_intro _ pad1)
      refine Entails.trans ?_ (pure_intro_left ⟨hbnd, hp1⟩)
      refine Entails.trans (by sep_perm : _ ⊢
        ptsToU32 (p + 0x188#64) .full enc.idx ∗
        ptsTo (p + 0x18c#64) .full pad1 ∗
        (ptsToU64 p .full 1#64 ∗ PolySliceOwn block (p + 8#64) .full polys)) ?_
      exact sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (pure_intro_left hpolys))
    · unfold PolyEncoderTag64Own
      simp only [hs]
      apply sepExists_elim; intro pad1
      apply pure_sepConj_elim_left; rintro ⟨hbnd, hp1⟩
      refine Entails.trans (by sep_perm : _ ⊢ ⌜polys.length = 16⌝ ∗
        (ptsToU64 p .full 1#64 ∗ PolySliceOwn block (p + 8#64) .full polys ∗
          ptsToU32 (p + 0x188#64) .full enc.idx ∗ ptsTo (p + 0x18c#64) .full pad1)) ?_
      apply pure_sepConj_elim_left; intro hpolys
      apply Entails.trans _ (sepExists_intro _ pad1)
      exact pure_intro_left ⟨hbnd, hp1, hpolys⟩

private theorem reloc_ucKeysUnsampled {F : ShaCompress} (block : BitVec 64 → Nat → SepProp)
    (u : KeysUnsampled (spqrAuthApi F)) :
    Relocatable 56 (fun p => UnchunkedKeysUnsampledOwn block p .full u) :=
  Relocatable.bound_left
    (reloc_seq2 (relocatable_authenticatorOwn block u.auth) (relocatable_ptsToU64 u.epoch))

private theorem reloc_ucHeaderSent {F : ShaCompress} (block : BitVec 64 → Nat → SepProp)
    (u : HeaderSent (spqrAuthApi F)) :
    Relocatable 104 (fun p => UnchunkedHeaderSentOwn block p .full u) :=
  Relocatable.bound_left
    (reloc_seq4 (relocatable_authenticatorOwn block u.auth)
      (relocatable_spqrByteVecOwn block u.ek)
      (relocatable_spqrByteVecOwn block u.dk)
      (relocatable_ptsToU64 u.epoch))

private theorem reloc_ucEkSent {F : ShaCompress} (block : BitVec 64 → Nat → SepProp)
    (u : EkSent (spqrAuthApi F)) :
    Relocatable 80 (fun p => UnchunkedEkSentOwn block p .full u) :=
  Relocatable.bound_left
    (reloc_seq3 (relocatable_authenticatorOwn block u.auth)
      (relocatable_spqrByteVecOwn block u.dk)
      (relocatable_ptsToU64 u.epoch))

private theorem reloc_ucEkSentCt1Received {F : ShaCompress} (block : BitVec 64 → Nat → SepProp)
    (u : EkSentCt1Received (spqrAuthApi F)) :
    Relocatable 104 (fun p => UnchunkedEkSentCt1ReceivedOwn block p .full u) :=
  Relocatable.bound_left
    (reloc_seq4 (relocatable_authenticatorOwn block u.auth)
      (relocatable_spqrByteVecOwn block u.dk)
      (relocatable_spqrByteVecOwn block u.ct1)
      (relocatable_ptsToU64 u.epoch))

private theorem reloc_ucNoHeaderReceived {F : ShaCompress} (block : BitVec 64 → Nat → SepProp)
    (u : NoHeaderReceived (spqrAuthApi F)) :
    Relocatable 56 (fun p => UnchunkedNoHeaderReceivedOwn block p .full u) :=
  Relocatable.bound_left
    (reloc_seq2 (relocatable_authenticatorOwn block u.auth) (relocatable_ptsToU64 u.epoch))

private theorem reloc_ucHeaderReceived {F : ShaCompress} (block : BitVec 64 → Nat → SepProp)
    (u : HeaderReceived (spqrAuthApi F)) :
    Relocatable 80 (fun p => UnchunkedHeaderReceivedOwn block p .full u) :=
  Relocatable.bound_left
    (reloc_seq3 (relocatable_authenticatorOwn block u.auth)
      (relocatable_spqrByteVecOwn block u.hdr)
      (relocatable_ptsToU64 u.epoch))

private theorem reloc_ucCt1Sent {F : ShaCompress} (block : BitVec 64 → Nat → SepProp)
    (u : Ct1Sent (spqrAuthApi F)) :
    Relocatable 128 (fun p => UnchunkedCt1SentOwn block p .full u) :=
  Relocatable.bound_left
    (reloc_seq5 (relocatable_authenticatorOwn block u.auth)
      (relocatable_spqrByteVecOwn block u.hdr)
      (relocatable_spqrByteVecOwn block u.es)
      (relocatable_spqrByteVecOwn block u.ct1)
      (relocatable_ptsToU64 u.epoch))

private theorem reloc_ucCt1SentEkReceived {F : ShaCompress} (block : BitVec 64 → Nat → SepProp)
    (u : Ct1SentEkReceived (spqrAuthApi F)) :
    Relocatable 128 (fun p => UnchunkedCt1SentEkReceivedOwn block p .full u) :=
  Relocatable.bound_left
    (reloc_seq5 (relocatable_authenticatorOwn block u.auth)
      (relocatable_spqrByteVecOwn block u.es)
      (relocatable_spqrByteVecOwn block u.ek)
      (relocatable_spqrByteVecOwn block u.ct1)
      (relocatable_ptsToU64 u.epoch))

private theorem reloc_ucCt2Sent {F : ShaCompress} (block : BitVec 64 → Nat → SepProp)
    (u : Ct2Sent (spqrAuthApi F)) :
    Relocatable 56 (fun p => UnchunkedCt2SentOwn block p .full u) :=
  Relocatable.bound_left
    (reloc_seq2 (relocatable_authenticatorOwn block u.auth) (relocatable_ptsToU64 u.epoch))

private theorem reloc_chunkedHeaderSent {F : ShaCompress} (block : BitVec 64 → Nat → SepProp)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F)) :
    Relocatable 880 (fun p => ChunkedHeaderSentOwn block p .full s) :=
  Relocatable.bound_left
    (reloc_seq3 (relocatable_polyEncoderOwn block s.sending_ek)
      (reloc_ucEkSent block s.uc)
      (relocatable_polyDecoderOwn block s.receiving_ct1))

private theorem reloc_chunkedCt1Received {F : ShaCompress} (block : BitVec 64 → Nat → SepProp)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received spqrPolyApi (spqrAuthApi F)) :
    Relocatable 504 (fun p => ChunkedCt1ReceivedOwn block p .full s) :=
  Relocatable.bound_left
    (reloc_seq2 (relocatable_polyEncoderOwn block s.sending_ek)
      (reloc_ucEkSentCt1Received block s.uc))

private theorem reloc_chunkedEkSentCt1Received {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received
      spqrPolyApi (spqrAuthApi F)) :
    Relocatable 504 (fun p => ChunkedEkSentCt1ReceivedOwn block p .full s) :=
  Relocatable.bound_left
    (reloc_seq2 (reloc_ucEkSentCt1Received block s.uc)
      (relocatable_polyDecoderOwn block s.receiving_ct2))

private theorem reloc_chunkedEkReceivedCt1Sampled {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled
      spqrPolyApi (spqrAuthApi F)) :
    Relocatable 528 (fun p => ChunkedEkReceivedCt1SampledOwn block p .full s) :=
  Relocatable.bound_left
    (reloc_seq2 (relocatable_polyEncoderOwn block s.sending_ct1)
      (reloc_ucCt1SentEkReceived block s.uc))

private theorem reloc_chunkedCt2Sampled {F : ShaCompress} (block : BitVec 64 → Nat → SepProp)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled
      spqrPolyApi (spqrAuthApi F)) :
    Relocatable 456 (fun p => ChunkedCt2SampledOwn block p .full s) :=
  Relocatable.bound_left
    (reloc_seq2 (relocatable_polyEncoderOwn block s.sending_ct2)
      (reloc_ucCt2Sent block s.uc))

private theorem reloc_statesOwn (F : ShaCompress) (block : BitVec 64 → Nat → SepProp)
    (st : States spqrPolyApi (spqrAuthApi F)) :
    Relocatable 928 (fun p => StatesOwn (F := F) block p .full st) := by
  unfold StatesOwn
  cases st with
  | keysUnsampled s =>
    exact reloc_tagged_tail 2#64 864 (reloc_ucKeysUnsampled block s.uc)
  | keysSampled s =>
    exact reloc_tagged2_tail 3#64 416
      (relocatable_polyEncoderOwn block s.sending_hdr)
      (reloc_ucHeaderSent block s.uc)
  | headerSent s =>
    exact reloc_tagged_tail 4#64 40 (reloc_chunkedHeaderSent block s)
  | ct1Received s =>
    exact reloc_tagged_tail 5#64 416 (reloc_chunkedCt1Received block s)
  | ekSentCt1Received s =>
    exact reloc_tagged_tail 6#64 416 (reloc_chunkedEkSentCt1Received block s)
  | noHeaderReceived s =>
    exact reloc_tagged2_tail 7#64 464
      (reloc_ucNoHeaderReceived block s.uc)
      (relocatable_polyDecoderOwn block s.receiving_hdr)
  | headerReceived s =>
    exact reloc_tagged2_tail 8#64 440
      (reloc_ucHeaderReceived block s.uc)
      (relocatable_polyDecoderOwn block s.receiving_ek)
  | ct1Sampled s =>
    exact Relocatable.bound_left
      (reloc_seq3 (reloc_polyEncoderTag64Own block s.sending_ct1)
        (reloc_ucCt1Sent block s.uc)
        (relocatable_polyDecoderOwn block s.receiving_ek))
  | ekReceivedCt1Sampled s =>
    exact reloc_tagged_tail 10#64 392 (reloc_chunkedEkReceivedCt1Sampled block s)
  | ct1Acknowledged s =>
    exact reloc_tagged2_tail 11#64 392
      (reloc_ucCt1Sent block s.uc)
      (relocatable_polyDecoderOwn block s.receiving_ek)
  | ct2Sampled s =>
    exact reloc_tagged_tail 12#64 464 (reloc_chunkedCt2Sampled block s)

/-! ## 2. `OptPqRatchetInnerPBOwn` Word-0 Niche Inspection & `recvRelocFacts_ok` -/

private def Word0Split (P : BitVec 64 → SepProp) : Prop :=
  ∀ ptr : BitVec 64, ptr.toNat + 0xe0 ≤ 2 ^ 64 →
    P ptr ⊢
      ∃ₛ (w0 : BitVec 64) (bsTail : List (BitVec 8)) (H : SepProp),
        ⌜bsTail.length = 216 ∧ w0 ≠ nicheMinus3Word ∧
          (∀ dst : BitVec 64, dst.toNat + 0xe0 ≤ 2 ^ 64 →
            (ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full bsTail ∗ H) ⊢ P dst)⌝ ∗
        ptsToU64 ptr .full w0 ∗ ptsTo (ptr + 8#64) .full bsTail ∗ H

private theorem word0Split_congr {P Q : BitVec 64 → SepProp}
    (hPQ : ∀ p, p.toNat + 0xe0 ≤ 2 ^ 64 → (P p ⊢ Q p) ∧ (Q p ⊢ P p))
    (hP : Word0Split P) :
    Word0Split Q := by
  intro ptr hptr
  refine Entails.trans (hPQ ptr hptr).2 (Entails.trans (hP ptr hptr) ?_)
  apply sepExists_elim; intro w0
  apply sepExists_elim; intro bsTail
  apply sepExists_elim; intro H
  apply pure_sepConj_elim_left; rintro ⟨hlen, hne, hrec⟩
  apply Entails.trans _ (sepExists_intro _ w0)
  apply Entails.trans _ (sepExists_intro _ bsTail)
  apply Entails.trans _ (sepExists_intro _ H)
  exact pure_intro_left ⟨hlen, hne, fun dst hdst =>
    Entails.trans (hrec dst hdst) (hPQ dst hdst).1⟩

private theorem word0Split_sepExists {α : Type} {P : α → BitVec 64 → SepProp}
    (hP : ∀ x, Word0Split (P x)) :
    Word0Split (fun p => ∃ₛ x : α, P x p) := by
  intro ptr hptr
  apply sepExists_elim; intro x
  refine Entails.trans (hP x ptr hptr) ?_
  apply sepExists_elim; intro w0
  apply sepExists_elim; intro bsTail
  apply sepExists_elim; intro H
  apply pure_sepConj_elim_left; rintro ⟨hlen, hne, hrec⟩
  apply Entails.trans _ (sepExists_intro _ w0)
  apply Entails.trans _ (sepExists_intro _ bsTail)
  apply Entails.trans _ (sepExists_intro _ H)
  exact pure_intro_left ⟨hlen, hne, fun dst hdst =>
    Entails.trans (hrec dst hdst) (sepExists_intro (fun y => P y dst) x)⟩

private theorem word0Split_bound_and_pure {φ : Prop} {P : BitVec 64 → SepProp}
    (hP : φ → Word0Split P) :
    Word0Split (fun p => ⌜p.toNat + 0xe0 ≤ 2 ^ 64 ∧ φ⌝ ∗ P p) := by
  intro ptr hptr
  apply pure_sepConj_elim_left; rintro ⟨_, hφ⟩
  refine Entails.trans (hP hφ ptr hptr) ?_
  apply sepExists_elim; intro w0
  apply sepExists_elim; intro bsTail
  apply sepExists_elim; intro H
  apply pure_sepConj_elim_left; rintro ⟨hlen, hne, hrec⟩
  apply Entails.trans _ (sepExists_intro _ w0)
  apply Entails.trans _ (sepExists_intro _ bsTail)
  apply Entails.trans _ (sepExists_intro _ H)
  exact pure_intro_left ⟨hlen, hne, fun dst hdst =>
    Entails.trans (hrec dst hdst) (pure_intro_left ⟨hdst, hφ⟩)⟩

private theorem word0Split_head_tail (w0 : BitVec 64) {Q : BitVec 64 → SepProp}
    (hne : w0 ≠ nicheMinus3Word) (hQ : Relocatable 216 Q) :
    Word0Split (fun p => ptsToU64 p .full w0 ∗ Q (p + 8#64)) := by
  intro ptr hptr
  have hq : (ptr + 8#64).toNat + 216 ≤ 2 ^ 64 := add_ofNat_bound hptr
  refine Entails.trans (sepConj_mono Entails.rfl (hQ (ptr + 8#64) hq)) ?_
  rw [Carbon.sepConj_comm, Carbon.sepExists_sepConj_left]
  apply sepExists_elim; intro bsTail
  rw [Carbon.sepExists_sepConj_left]
  apply sepExists_elim; intro H
  let φ := bsTail.length = 216 ∧
    ∀ q : BitVec 64, q.toNat + 216 ≤ 2 ^ 64 → (ptsTo q .full bsTail ∗ H) ⊢ Q q
  refine Entails.trans (by sep_perm :
    ((⌜φ⌝ ∗ ptsTo (ptr + 8#64) .full bsTail ∗ H) ∗ ptsToU64 ptr .full w0) ⊢
      ⌜φ⌝ ∗ (ptsToU64 ptr .full w0 ∗ ptsTo (ptr + 8#64) .full bsTail ∗ H)) ?_
  apply pure_sepConj_elim_left; rintro ⟨hlen, hrecQ⟩
  apply Entails.trans _ (sepExists_intro _ w0)
  apply Entails.trans _ (sepExists_intro _ bsTail)
  apply Entails.trans _ (sepExists_intro _ H)
  refine pure_intro_left ⟨hlen, hne, fun dst hdst => ?_⟩
  exact sepConj_mono Entails.rfl (hrecQ (dst + 8#64) (add_ofNat_bound hdst))

private theorem word0Split_tagged {nPay : Nat} {offTail : BitVec 64} {Pay : BitVec 64 → SepProp}
    (tag : BitVec 64) (tailLen : Nat) (hne : tag ≠ nicheMinus3Word)
    (hPay : Relocatable nPay Pay)
    (hsz : nPay + tailLen = 216 := by decide)
    (hoff : 8#64 + BitVec.ofNat 64 nPay = offTail := by decide) :
    Word0Split (fun p =>
      ∃ₛ tail : List (BitVec 8),
        ⌜p.toNat + 0xe0 ≤ 2 ^ 64 ∧ tail.length = tailLen⌝ ∗
        ptsToU64 p .full tag ∗
        Pay (p + 8#64) ∗
        ptsTo (p + offTail) .full tail) := by
  refine word0Split_sepExists fun tail => word0Split_bound_and_pure fun hlen => ?_
  have hQ : Relocatable 216 (fun q => Pay q ∗ ptsTo (q + BitVec.ofNat 64 nPay) .full tail) :=
    reloc_seq2 hPay (relocatable_ptsTo tail hlen) hsz rfl
  have hwt := word0Split_head_tail tag hne hQ
  simpa only [BitVec.add_assoc, hoff] using hwt

private theorem cap_word_ne_nicheMinus3 {cap : Nat} (hcap : cap < 2 ^ 63) :
    BitVec.ofNat 64 cap ≠ nicheMinus3Word := by
  intro heq
  have hnat := congrArg BitVec.toNat heq
  have hlt64 : cap < 2 ^ 64 := by omega
  simp only [nicheMinus3Word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at hnat
  omega

private theorem word0Split_ct1SampledPB (block : BitVec 64 → Nat → SepProp)
    (v : V1State.Chunked.Ct1Sampled) :
    Word0Split (fun p => ChunkedCt1SampledPBOwn block p .full v) := by
  cases huc : v.uc with
  | none =>
    have hcore : Word0Split (fun p =>
        ∃ₛ tail : List (BitVec 8),
          ⌜p.toNat + 0xe0 ≤ 2 ^ 64 ∧ tail.length = 120⌝ ∗
          ptsToU64 p .full vecNoneNicheWord ∗
          ptsTo (p + 8#64) .full tail ∗
          OptPolyEncoderPBOwn block (p + 0x80#64) .full v.sendingCt1 ∗
          OptPolyDecoderPBOwn block (p + 0xb8#64) .full v.receivingEk) := by
      refine word0Split_sepExists fun tail => word0Split_bound_and_pure fun hlen => ?_
      have h216 : Relocatable 216 (fun q =>
          ptsTo q .full tail ∗
          OptPolyEncoderPBOwn block (q + 120#64) .full v.sendingCt1 ∗
          OptPolyDecoderPBOwn block (q + 176#64) .full v.receivingEk) :=
        reloc_seq3 (relocatable_ptsTo tail hlen)
          (reloc_optPolyEncoderPB block v.sendingCt1)
          (reloc_optPolyDecoderPB block v.receivingEk)
      have h128 : (8#64 : BitVec 64) + 120#64 = 0x80#64 := by decide
      have h184 : (8#64 : BitVec 64) + 176#64 = 0xb8#64 := by decide
      simpa only [BitVec.add_assoc, h128, h184] using
        word0Split_head_tail vecNoneNicheWord (by decide) h216
    refine word0Split_congr (fun p hp => ⟨?_, ?_⟩) hcore
    · apply sepExists_elim; intro tail
      apply pure_sepConj_elim_left; rintro ⟨_, hlen⟩
      unfold ChunkedCt1SampledPBOwn OptUnchunkedCt1SentPBOwn
      simp only [huc]
      refine Entails.trans ?_ (pure_intro_left hp)
      have hopt : p.toNat + 0x80 ≤ 2 ^ 64 ∧ tail.length = 120 := ⟨by omega, hlen⟩
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToU64 p .full vecNoneNicheWord ∗ ptsTo (p + 8#64) .full tail) ∗
        (OptPolyEncoderPBOwn block (p + 0x80#64) .full v.sendingCt1 ∗
          OptPolyDecoderPBOwn block (p + 0xb8#64) .full v.receivingEk)) ?_
      exact sepConj_mono
        (Entails.trans (pure_intro_left hopt)
          (sepExists_intro
            (fun t =>
              ⌜p.toNat + 0x80 ≤ 2 ^ 64 ∧ t.length = 120⌝ ∗
                ptsToU64 p .full vecNoneNicheWord ∗ ptsTo (p + 8#64) .full t)
            tail))
        Entails.rfl
    · unfold ChunkedCt1SampledPBOwn OptUnchunkedCt1SentPBOwn
      simp only [huc]
      apply pure_sepConj_elim_left; intro _
      rw [Carbon.sepExists_sepConj_left]
      apply sepExists_elim; intro tail
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜p.toNat + 0x80 ≤ 2 ^ 64 ∧ tail.length = 120⌝ ∗
        (ptsToU64 p .full vecNoneNicheWord ∗ ptsTo (p + 8#64) .full tail ∗
          OptPolyEncoderPBOwn block (p + 0x80#64) .full v.sendingCt1 ∗
          OptPolyDecoderPBOwn block (p + 0xb8#64) .full v.receivingEk)) ?_
      apply pure_sepConj_elim_left; rintro ⟨_, hlen⟩
      apply Entails.trans _ (sepExists_intro _ tail)
      exact pure_intro_left ⟨hp, hlen⟩
  | some u =>
    let Rhdr (cap : Nat) (bufPtr : BitVec 64) : SepProp :=
      if cap = 0 then emp
      else ptsTo bufPtr .full u.hdr ∗
        (if Dfrac.full = .full then
           ptsToUninit (bufPtr + BitVec.ofNat 64 u.hdr.length) (cap - u.hdr.length) ∗
           block bufPtr cap
         else emp)
    let φhdr (cap : Nat) (bufPtr : BitVec 64) : Prop :=
      u.hdr.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64
    have hcore : Word0Split (fun p =>
        ∃ₛ (cap : Nat) (bufPtr : BitVec 64),
          ⌜p.toNat + 0xe0 ≤ 2 ^ 64 ∧ φhdr cap bufPtr⌝ ∗
          ptsToU64 p .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (p + 8#64) .full bufPtr ∗
          ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 u.hdr.length) ∗
          Rhdr cap bufPtr ∗
          SpqrByteVecOwn block (p + 0x18#64) .full u.es ∗
          SpqrByteVecOwn block (p + 0x30#64) .full u.ct1 ∗
          OptProtoAuthenticatorOwn block (p + 0x48#64) .full u.auth ∗
          ptsToU64 (p + 0x78#64) .full u.epoch ∗
          OptPolyEncoderPBOwn block (p + 0x80#64) .full v.sendingCt1 ∗
          OptPolyDecoderPBOwn block (p + 0xb8#64) .full v.receivingEk) := by
      refine word0Split_sepExists fun cap => word0Split_sepExists fun bufPtr =>
        word0Split_bound_and_pure fun ⟨_, hcap, _, _⟩ => ?_
      have h216 : Relocatable 216 (fun q =>
          ptsToU64 q .full bufPtr ∗
          ptsToU64 (q + 8#64) .full (BitVec.ofNat 64 u.hdr.length) ∗
          Rhdr cap bufPtr ∗
          SpqrByteVecOwn block (q + 16#64) .full u.es ∗
          SpqrByteVecOwn block (q + 40#64) .full u.ct1 ∗
          OptProtoAuthenticatorOwn block (q + 64#64) .full u.auth ∗
          ptsToU64 (q + 112#64) .full u.epoch ∗
          OptPolyEncoderPBOwn block (q + 120#64) .full v.sendingCt1 ∗
          OptPolyDecoderPBOwn block (q + 176#64) .full v.receivingEk) :=
        Relocatable.congr (fun _ _ => ⟨by sep_perm, by sep_perm⟩)
          (reloc_seq8 (sz := 216) (o1 := 8#64) (o2 := 16#64) (o3 := 40#64)
            (o4 := 64#64) (o5 := 112#64) (o6 := 120#64) (o7 := 176#64)
            (relocatable_ptsToU64 bufPtr)
            (Relocatable.frame_const (Rhdr cap bufPtr)
              (relocatable_ptsToU64 (BitVec.ofNat 64 u.hdr.length)))
            (relocatable_spqrByteVecOwn block u.es)
            (relocatable_spqrByteVecOwn block u.ct1)
            (reloc_optProtoAuth block u.auth)
            (relocatable_ptsToU64 u.epoch)
            (reloc_optPolyEncoderPB block v.sendingCt1)
            (reloc_optPolyDecoderPB block v.receivingEk))
      simpa only [BitVec.add_assoc,
        (by decide : (8#64 : BitVec 64) + 8#64 = 16#64),
        (by decide : (8#64 : BitVec 64) + 16#64 = 0x18#64),
        (by decide : (8#64 : BitVec 64) + 40#64 = 0x30#64),
        (by decide : (8#64 : BitVec 64) + 64#64 = 0x48#64),
        (by decide : (8#64 : BitVec 64) + 112#64 = 0x78#64),
        (by decide : (8#64 : BitVec 64) + 120#64 = 0x80#64),
        (by decide : (8#64 : BitVec 64) + 176#64 = 0xb8#64)] using
        word0Split_head_tail (BitVec.ofNat 64 cap) (cap_word_ne_nicheMinus3 hcap) h216
    refine word0Split_congr (fun p hp => ⟨?_, ?_⟩) hcore
    · apply sepExists_elim; intro cap
      apply sepExists_elim; intro bufPtr
      apply pure_sepConj_elim_left; rintro ⟨_, hφ⟩
      unfold ChunkedCt1SampledPBOwn OptUnchunkedCt1SentPBOwn UnchunkedCt1SentPBOwn
      simp only [huc]
      have hp128 : p.toNat + 0x80 ≤ 2 ^ 64 := by omega
      have hp24 : p.toNat + 24 ≤ 2 ^ 64 := by omega
      refine Entails.trans ?_ (pure_intro_left hp)
      refine Entails.trans (by sep_perm : _ ⊢
        ((ptsToU64 p .full (BitVec.ofNat 64 cap) ∗
            ptsToU64 (p + 8#64) .full bufPtr ∗
            ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 u.hdr.length) ∗
            Rhdr cap bufPtr) ∗
          (SpqrByteVecOwn block (p + 0x18#64) .full u.es ∗
            SpqrByteVecOwn block (p + 0x30#64) .full u.ct1 ∗
            OptProtoAuthenticatorOwn block (p + 0x48#64) .full u.auth ∗
            ptsToU64 (p + 0x78#64) .full u.epoch)) ∗
        (OptPolyEncoderPBOwn block (p + 0x80#64) .full v.sendingCt1 ∗
          OptPolyDecoderPBOwn block (p + 0xb8#64) .full v.receivingEk)) ?_
      refine sepConj_mono ?_ Entails.rfl
      refine Entails.trans ?_ (pure_intro_left hp128)
      refine sepConj_mono ?_ Entails.rfl
      unfold SpqrByteVecOwn
      have hvec :
          p.toNat + 24 ≤ 2 ^ 64 ∧ u.hdr.length ≤ cap ∧ cap < 2 ^ 63 ∧
            bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64 :=
        ⟨hp24, hφ.1, hφ.2.1, hφ.2.2.1, hφ.2.2.2⟩
      apply Entails.trans _ (sepExists_intro _ cap)
      apply Entails.trans _ (sepExists_intro _ bufPtr)
      exact pure_intro_left hvec
    · unfold ChunkedCt1SampledPBOwn OptUnchunkedCt1SentPBOwn UnchunkedCt1SentPBOwn
      simp only [huc]
      apply pure_sepConj_elim_left; intro _
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜p.toNat + 0x80 ≤ 2 ^ 64⌝ ∗
        (SpqrByteVecOwn block p .full u.hdr ∗
          (SpqrByteVecOwn block (p + 0x18#64) .full u.es ∗
            SpqrByteVecOwn block (p + 0x30#64) .full u.ct1 ∗
            OptProtoAuthenticatorOwn block (p + 0x48#64) .full u.auth ∗
            ptsToU64 (p + 0x78#64) .full u.epoch ∗
            OptPolyEncoderPBOwn block (p + 0x80#64) .full v.sendingCt1 ∗
            OptPolyDecoderPBOwn block (p + 0xb8#64) .full v.receivingEk))) ?_
      apply pure_sepConj_elim_left; intro _
      change
        (∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
          ⌜p.toNat + 24 ≤ 2 ^ 64 ∧ u.hdr.length ≤ cap ∧ cap < 2 ^ 63 ∧
            bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
          ptsToU64 p .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (p + 8#64) .full bufPtr ∗
          ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 u.hdr.length) ∗
          Rhdr cap bufPtr) ∗
        (SpqrByteVecOwn block (p + 0x18#64) .full u.es ∗
          SpqrByteVecOwn block (p + 0x30#64) .full u.ct1 ∗
          OptProtoAuthenticatorOwn block (p + 0x48#64) .full u.auth ∗
          ptsToU64 (p + 0x78#64) .full u.epoch ∗
          OptPolyEncoderPBOwn block (p + 0x80#64) .full v.sendingCt1 ∗
          OptPolyDecoderPBOwn block (p + 0xb8#64) .full v.receivingEk) ⊢ _
      rw [Carbon.sepExists_sepConj_left]; apply sepExists_elim; intro cap
      rw [Carbon.sepExists_sepConj_left]; apply sepExists_elim; intro bufPtr
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜p.toNat + 24 ≤ 2 ^ 64 ∧ u.hdr.length ≤ cap ∧ cap < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
        (ptsToU64 p .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (p + 8#64) .full bufPtr ∗
          ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 u.hdr.length) ∗
          Rhdr cap bufPtr ∗
          SpqrByteVecOwn block (p + 0x18#64) .full u.es ∗
          SpqrByteVecOwn block (p + 0x30#64) .full u.ct1 ∗
          OptProtoAuthenticatorOwn block (p + 0x48#64) .full u.auth ∗
          ptsToU64 (p + 0x78#64) .full u.epoch ∗
          OptPolyEncoderPBOwn block (p + 0x80#64) .full v.sendingCt1 ∗
          OptPolyDecoderPBOwn block (p + 0xb8#64) .full v.receivingEk)) ?_
      apply pure_sepConj_elim_left; rintro ⟨_, h1, h2, h3, h4⟩
      have hpair : p.toNat + 0xe0 ≤ 2 ^ 64 ∧ φhdr cap bufPtr := ⟨hp, h1, h2, h3, h4⟩
      apply Entails.trans _ (sepExists_intro _ cap)
      apply Entails.trans _ (sepExists_intro _ bufPtr)
      exact pure_intro_left hpair

private theorem word0Split_v1StatePB (block : BitVec 64 → Nat → SepProp) (pb : V1State) :
    Word0Split (fun p => V1StatePBOwn block p .full pb) := by
  unfold V1StatePBOwn
  cases pb.innerState with
  | none =>
    exact word0Split_sepExists fun tail =>
      word0Split_bound_and_pure fun hlen =>
        word0Split_head_tail nicheMinus2Word (by decide) (relocatable_ptsTo tail hlen)
  | some inner =>
    cases inner with
    | keysUnsampled v =>
      exact word0Split_tagged 0x8000000000000000#64 160 (by decide)
        (reloc_chunkedKeysUnsampledPB block v)
    | keysSampled v =>
      exact word0Split_tagged 0x8000000000000001#64 56 (by decide)
        (reloc_chunkedKeysSampledPB block v)
    | headerSent v =>
      exact word0Split_tagged 0x8000000000000002#64 40 (by decide)
        (reloc_chunkedHeaderSentPB block v)
    | ct1Received v =>
      exact word0Split_tagged 0x8000000000000003#64 56 (by decide)
        (reloc_chunkedCt1ReceivedPB block v)
    | ekSentCt1Received v =>
      exact word0Split_tagged 0x8000000000000004#64 72 (by decide)
        (reloc_chunkedEkSentCt1ReceivedPB block v)
    | noHeaderReceived v =>
      exact word0Split_tagged 0x8000000000000005#64 120 (by decide)
        (reloc_chunkedNoHeaderReceivedPB block v)
    | headerReceived v =>
      exact word0Split_tagged 0x8000000000000006#64 96 (by decide)
        (reloc_chunkedHeaderReceivedPB block v)
    | ct1Sampled v =>
      exact word0Split_ct1SampledPB block v
    | ekReceivedCt1Sampled v =>
      exact word0Split_tagged 0x8000000000000008#64 32 (by decide)
        (reloc_chunkedEkReceivedCt1SampledPB block v)
    | ct1Acknowledged v =>
      exact word0Split_tagged 0x8000000000000009#64 48 (by decide)
        (reloc_chunkedCt1AcknowledgedPB block v)
    | ct2Sampled v =>
      exact word0Split_tagged 0x800000000000000a#64 104 (by decide)
        (reloc_chunkedCt2SampledPB block v)

private theorem inner_word0_ok (block : BitVec 64 → Nat → SepProp)
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ptr : BitVec 64}
    {opt : Option PqRatchetState.Inner} {A B C rest : SepProp} {post : BitVec 64 → SepProp}
    (hbnd : ptr.toNat + 0xe0 ≤ 2 ^ 64)
    (hk : ∀ (w0 : BitVec 64) (bsTail : List (BitVec 8)) (H : SepProp),
      bsTail.length = 216 →
      (w0 = nicheMinus3Word ↔ opt = none) →
      (opt = none → H = emp) →
      (∀ dst : BitVec 64, dst.toNat + 0xe0 ≤ 2 ^ 64 →
        (ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full bsTail ∗ H) ⊢
          OptPqRatchetInnerPBOwn block dst .full opt) →
      Reaches onExit pc
        (A ∗ B ∗ C ∗ ptsToU64 ptr .full w0 ∗ ptsTo (ptr + 8#64) .full bsTail ∗ H ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ OptPqRatchetInnerPBOwn block ptr .full opt ∗ rest) post := by
  cases opt with
  | none =>
    unfold OptPqRatchetInnerPBOwn
    refine Reaches.mono_pre (by sep_perm :
      (A ∗ B ∗ C ∗
        (∃ₛ tail : List (BitVec 8),
          ⌜ptr.toNat + 0xe0 ≤ 2 ^ 64 ∧ tail.length = 216⌝ ∗
          ptsToU64 ptr .full nicheMinus3Word ∗
          ptsTo (ptr + 8#64) .full tail) ∗ rest) ⊢
      (∃ₛ tail : List (BitVec 8),
        ⌜ptr.toNat + 0xe0 ≤ 2 ^ 64 ∧ tail.length = 216⌝ ∗
        ptsToU64 ptr .full nicheMinus3Word ∗
        ptsTo (ptr + 8#64) .full tail) ∗ (A ∗ B ∗ C ∗ rest)) ?_
    apply reaches_exists_elim_left; intro tail
    refine Reaches.mono_pre (by sep_perm :
      ((⌜ptr.toNat + 0xe0 ≤ 2 ^ 64 ∧ tail.length = 216⌝ ∗
          ptsToU64 ptr .full nicheMinus3Word ∗
          ptsTo (ptr + 8#64) .full tail) ∗ (A ∗ B ∗ C ∗ rest)) ⊢
      ⌜ptr.toNat + 0xe0 ≤ 2 ^ 64 ∧ tail.length = 216⌝ ∗
        (A ∗ B ∗ C ∗ ptsToU64 ptr .full nicheMinus3Word ∗
          ptsTo (ptr + 8#64) .full tail ∗ emp ∗ rest)) ?_
    refine Reaches.pure_left fun ⟨_, hlen⟩ => ?_
    refine hk nicheMinus3Word tail emp hlen ⟨fun _ => rfl, fun _ => rfl⟩ (fun _ => rfl)
      fun dst hdst => ?_
    unfold OptPqRatchetInnerPBOwn
    have hpair : dst.toNat + 0xe0 ≤ 2 ^ 64 ∧ tail.length = 216 := ⟨hdst, hlen⟩
    apply Entails.trans _ (sepExists_intro _ tail)
    refine Entails.trans ?_ (pure_intro_left hpair)
    sep_cancel
  | some inner =>
    cases inner with
    | v1 pb =>
      have hstep :
          (A ∗ B ∗ C ∗ OptPqRatchetInnerPBOwn block ptr .full (some (.v1 pb)) ∗ rest) ⊢
          (∃ₛ (w0 : BitVec 64) (bsTail : List (BitVec 8)) (H : SepProp),
            ⌜bsTail.length = 216 ∧ w0 ≠ nicheMinus3Word ∧
              (∀ dst : BitVec 64, dst.toNat + 0xe0 ≤ 2 ^ 64 →
                (ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full bsTail ∗ H) ⊢
                  V1StatePBOwn block dst .full pb)⌝ ∗
            ptsToU64 ptr .full w0 ∗ ptsTo (ptr + 8#64) .full bsTail ∗ H) ∗
          (A ∗ B ∗ C ∗ rest) := by
        unfold OptPqRatchetInnerPBOwn
        refine Entails.trans
          (by sep_perm : (A ∗ B ∗ C ∗ V1StatePBOwn block ptr .full pb ∗ rest) ⊢
            V1StatePBOwn block ptr .full pb ∗ (A ∗ B ∗ C ∗ rest)) ?_
        exact sepConj_mono (word0Split_v1StatePB block pb ptr hbnd) Entails.rfl
      refine Reaches.mono_pre hstep ?_
      apply reaches_exists_elim_left; intro w0
      apply reaches_exists_elim_left; intro bsTail
      apply reaches_exists_elim_left; intro H
      let φ := bsTail.length = 216 ∧ w0 ≠ nicheMinus3Word ∧
        (∀ dst : BitVec 64, dst.toNat + 0xe0 ≤ 2 ^ 64 →
          (ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full bsTail ∗ H) ⊢
            V1StatePBOwn block dst .full pb)
      refine Reaches.mono_pre (by sep_perm :
        ((⌜φ⌝ ∗ ptsToU64 ptr .full w0 ∗ ptsTo (ptr + 8#64) .full bsTail ∗ H) ∗
          (A ∗ B ∗ C ∗ rest)) ⊢
        ⌜φ⌝ ∗ (A ∗ B ∗ C ∗ ptsToU64 ptr .full w0 ∗ ptsTo (ptr + 8#64) .full bsTail ∗ H ∗ rest)) ?_
      exact Reaches.pure_left fun ⟨hlen, hne, hrec⟩ =>
        hk w0 bsTail H hlen ⟨fun h => absurd h hne, fun h => nomatch h⟩ (fun h => nomatch h) hrec

/-- Complete `RecvRelocFacts F block` instance for `spqr::recv` (`TopApiNegotiate`, `TopApiV1`, and
`TopApiCleanup`). -/
theorem recvRelocFacts_ok (F : ShaCompress) (block : BitVec 64 → Nat → SepProp) :
    RecvRelocFacts F block where
  reloc_err := reloc_spqrErrorOwn
  reloc_msg := reloc_messageOwn
  reloc_chain := reloc_chainOwn block
  reloc_vn := reloc_optVersionNegotiationPB block
  reloc_chain_pb := reloc_chainPB block
  reloc_opt_chain_pb := reloc_optChainPB block
  reloc_v1_pb := reloc_v1StatePB block
  reloc_opt_inner_pb := reloc_optPqRatchetInnerPB block
  reloc_pq_pb := reloc_pqRatchetStatePB block
  reloc_states := reloc_statesOwn F block
  inner_word0 hbnd hk := inner_word0_ok block hbnd hk

end LibsignalBinary.Proofs.Spqr.TopApiReloc
