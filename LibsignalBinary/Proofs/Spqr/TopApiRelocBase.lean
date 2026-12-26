/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Spqr.Defs
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs
public import LibsignalBinary.Proofs.Spqr.RelocOwn -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `spqr::recv` Base Struct & Protobuf Relocation (`TopApiRelocBase`)

Provides right-associated `Relocatable` combinators and proves `Relocatable` instances for
`SpqrErrorOwn` (`24` B), `MessageOwn` (`48` B), `ChainOwn` (`88` B), `OptVersionNegotiationPBOwn`
(`48` B), `ChainPBOwn` / `OptChainPBOwn` (`80` B), `V1StatePBOwn` / `OptPqRatchetInnerPBOwn`
(`224` B), and `PqRatchetStatePBOwn` (`352` B) in ([LibsignalBinary](../../../README.md)).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.TopApiRelocBase

open Arm64
open AtomSep (
  SepProp Dfrac Entails emp ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToUninit
  pure_sepConj_intro_left pure_sepConj_elim_left
)
open CryptoVerification.LibsignalSpqrV1 (
  ProtoPolynomialEncoder ProtoPolynomialDecoder
  Chunk ProtoAuthenticator PolynomialEncoder PolynomialDecoder
  ChainParamsPB Error ChainEpoch Chain ChainPB VersionNegotiationPB Message
  V1State PqRatchetState spqrPolyApi
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord
  SpqrByteVecOwn SpqrNestedByteVecOwn
  ProtoAuthenticatorOwn ProtoPolyEncoderOwn ProtoPolyDecoderOwn ChunkOwn
  VecDequeChainEpochOwn OptChainParamsPBOwn
  ChainEpochPBSliceOwn ChainOwn ChainPBOwn OptChainPBOwn
  VersionNegotiationPBOwn OptVersionNegotiationPBOwn
  MessageOwn SpqrErrorOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  nicheMinus2Word nicheMinus3Word
  OptProtoAuthenticatorOwn OptPolyEncoderPBOwn OptPolyDecoderPBOwn
  OptUnchunkedKeysUnsampledPBOwn OptUnchunkedHeaderSentPBOwn
  OptUnchunkedEkSentPBOwn OptUnchunkedEkSentCt1ReceivedPBOwn
  OptUnchunkedNoHeaderReceivedPBOwn OptUnchunkedHeaderReceivedPBOwn
  OptUnchunkedCt1SentPBOwn OptUnchunkedCt1SentEkReceivedPBOwn
  OptUnchunkedCt2SentPBOwn
  ChunkedKeysUnsampledPBOwn ChunkedKeysSampledPBOwn ChunkedHeaderSentPBOwn
  ChunkedCt1ReceivedPBOwn ChunkedEkSentCt1ReceivedPBOwn ChunkedNoHeaderReceivedPBOwn
  ChunkedHeaderReceivedPBOwn ChunkedCt1SampledPBOwn ChunkedEkReceivedCt1SampledPBOwn
  ChunkedCt1AcknowledgedPBOwn ChunkedCt2SampledPBOwn
  V1StatePBOwn OptPqRatchetInnerPBOwn PqRatchetStatePBOwn
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  Relocatable
  relocatable_ptsTo relocatable_ptsToU8 relocatable_ptsToU16
  relocatable_ptsToU32 relocatable_ptsToU64 relocatable_spqrByteVecOwn
)

/-! ## 1. Right-Associated `Relocatable` Combinators -/

theorem pure_intro_left {φ : Prop} {P : SepProp} (hφ : φ) : P ⊢ ⌜φ⌝ ∗ P :=
  pure_sepConj_intro_left hφ Entails.rfl

theorem reloc_bound_and_pure {sz : Nat} {φ : Prop} {P : BitVec 64 → SepProp}
    (hP : φ → Relocatable sz P) :
    Relocatable sz (fun p => ⌜p.toNat + sz ≤ 2 ^ 64 ∧ φ⌝ ∗ P p) := by
  refine Relocatable.congr (fun _ _ => ⟨?_, ?_⟩)
    (Relocatable.bound_left (Relocatable.pure_left φ hP))
  · apply pure_sepConj_elim_left; intro hbnd
    apply pure_sepConj_elim_left; intro hφ
    exact pure_intro_left ⟨hbnd, hφ⟩
  · apply pure_sepConj_elim_left; rintro ⟨hbnd, hφ⟩
    exact Entails.trans (pure_intro_left hφ) (pure_intro_left hbnd)

theorem reloc_seq2 {n1 n2 sz : Nat} {o1 : BitVec 64}
    {P1 P2 : BitVec 64 → SepProp}
    (h1 : Relocatable n1 P1) (h2 : Relocatable n2 P2)
    (hsz : n1 + n2 = sz := by decide)
    (ho1 : BitVec.ofNat 64 n1 = o1 := by decide) :
    Relocatable sz (fun p => P1 p ∗ P2 (p + o1)) := by
  subst hsz ho1
  exact h1.seq h2

theorem reloc_seq3 {n1 n2 n3 sz : Nat} {o1 o2 : BitVec 64}
    {P1 P2 P3 : BitVec 64 → SepProp}
    (h1 : Relocatable n1 P1) (h2 : Relocatable n2 P2) (h3 : Relocatable n3 P3)
    (hsz : n1 + (n2 + n3) = sz := by decide)
    (ho1 : BitVec.ofNat 64 n1 = o1 := by decide)
    (ho2 : BitVec.ofNat 64 n1 + BitVec.ofNat 64 n2 = o2 := by decide) :
    Relocatable sz (fun p => P1 p ∗ P2 (p + o1) ∗ P3 (p + o2)) := by
  subst hsz ho1 ho2
  simpa only [BitVec.add_assoc] using h1.seq (h2.seq h3)

theorem reloc_seq4 {n1 n2 n3 n4 sz : Nat} {o1 o2 o3 : BitVec 64}
    {P1 P2 P3 P4 : BitVec 64 → SepProp}
    (h1 : Relocatable n1 P1) (h2 : Relocatable n2 P2)
    (h3 : Relocatable n3 P3) (h4 : Relocatable n4 P4)
    (hsz : n1 + (n2 + (n3 + n4)) = sz := by decide)
    (ho1 : BitVec.ofNat 64 n1 = o1 := by decide)
    (ho2 : BitVec.ofNat 64 n1 + BitVec.ofNat 64 n2 = o2 := by decide)
    (ho3 : BitVec.ofNat 64 n1 + (BitVec.ofNat 64 n2 + BitVec.ofNat 64 n3) = o3 := by decide) :
    Relocatable sz (fun p => P1 p ∗ P2 (p + o1) ∗ P3 (p + o2) ∗ P4 (p + o3)) := by
  subst hsz ho1 ho2 ho3
  simpa only [BitVec.add_assoc] using h1.seq (h2.seq (h3.seq h4))

theorem reloc_seq5 {n1 n2 n3 n4 n5 sz : Nat} {o1 o2 o3 o4 : BitVec 64}
    {P1 P2 P3 P4 P5 : BitVec 64 → SepProp}
    (h1 : Relocatable n1 P1) (h2 : Relocatable n2 P2) (h3 : Relocatable n3 P3)
    (h4 : Relocatable n4 P4) (h5 : Relocatable n5 P5)
    (hsz : n1 + (n2 + (n3 + (n4 + n5))) = sz := by decide)
    (ho1 : BitVec.ofNat 64 n1 = o1 := by decide)
    (ho2 : BitVec.ofNat 64 n1 + BitVec.ofNat 64 n2 = o2 := by decide)
    (ho3 : BitVec.ofNat 64 n1 + (BitVec.ofNat 64 n2 + BitVec.ofNat 64 n3) = o3 := by decide)
    (ho4 : BitVec.ofNat 64 n1 +
      (BitVec.ofNat 64 n2 + (BitVec.ofNat 64 n3 + BitVec.ofNat 64 n4)) = o4 := by decide) :
    Relocatable sz (fun p =>
      P1 p ∗ P2 (p + o1) ∗ P3 (p + o2) ∗ P4 (p + o3) ∗ P5 (p + o4)) := by
  subst hsz ho1 ho2 ho3 ho4
  simpa only [BitVec.add_assoc] using h1.seq (h2.seq (h3.seq (h4.seq h5)))

theorem reloc_seq8 {n1 n2 n3 n4 n5 n6 n7 n8 sz : Nat}
    {o1 o2 o3 o4 o5 o6 o7 : BitVec 64}
    {P1 P2 P3 P4 P5 P6 P7 P8 : BitVec 64 → SepProp}
    (h1 : Relocatable n1 P1) (h2 : Relocatable n2 P2) (h3 : Relocatable n3 P3)
    (h4 : Relocatable n4 P4) (h5 : Relocatable n5 P5) (h6 : Relocatable n6 P6)
    (h7 : Relocatable n7 P7) (h8 : Relocatable n8 P8)
    (hsz : n1 + (n2 + (n3 + (n4 + (n5 + (n6 + (n7 + n8)))))) = sz := by decide)
    (ho1 : BitVec.ofNat 64 n1 = o1 := by decide)
    (ho2 : BitVec.ofNat 64 n1 + BitVec.ofNat 64 n2 = o2 := by decide)
    (ho3 : BitVec.ofNat 64 n1 + (BitVec.ofNat 64 n2 + BitVec.ofNat 64 n3) = o3 := by decide)
    (ho4 : BitVec.ofNat 64 n1 +
      (BitVec.ofNat 64 n2 + (BitVec.ofNat 64 n3 + BitVec.ofNat 64 n4)) = o4 := by decide)
    (ho5 : BitVec.ofNat 64 n1 + (BitVec.ofNat 64 n2 +
      (BitVec.ofNat 64 n3 + (BitVec.ofNat 64 n4 + BitVec.ofNat 64 n5))) = o5 := by decide)
    (ho6 : BitVec.ofNat 64 n1 + (BitVec.ofNat 64 n2 + (BitVec.ofNat 64 n3 +
      (BitVec.ofNat 64 n4 + (BitVec.ofNat 64 n5 + BitVec.ofNat 64 n6)))) = o6 := by decide)
    (ho7 : BitVec.ofNat 64 n1 + (BitVec.ofNat 64 n2 + (BitVec.ofNat 64 n3 +
      (BitVec.ofNat 64 n4 + (BitVec.ofNat 64 n5 +
        (BitVec.ofNat 64 n6 + BitVec.ofNat 64 n7))))) = o7 := by decide) :
    Relocatable sz (fun p =>
      P1 p ∗ P2 (p + o1) ∗ P3 (p + o2) ∗ P4 (p + o3) ∗
      P5 (p + o4) ∗ P6 (p + o5) ∗ P7 (p + o6) ∗ P8 (p + o7)) := by
  subst hsz ho1 ho2 ho3 ho4 ho5 ho6 ho7
  simpa only [BitVec.add_assoc] using
    h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq (h7.seq h8))))))

theorem reloc_niche_tail {sz : Nat} (w : BitVec 64) (tailLen : Nat)
    (hsz : 8 + tailLen = sz := by decide) :
    Relocatable sz (fun p =>
      ∃ₛ tail : List (BitVec 8),
        ⌜p.toNat + sz ≤ 2 ^ 64 ∧ tail.length = tailLen⌝ ∗
        ptsToU64 p .full w ∗
        ptsTo (p + 8#64) .full tail) := by
  subst hsz
  exact Relocatable.sepExists fun tail =>
    reloc_bound_and_pure fun hlen =>
      (relocatable_ptsToU64 w).seq (relocatable_ptsTo tail hlen)

theorem reloc_tagged_tail {nPay sz : Nat} {offTail : BitVec 64} {Pay : BitVec 64 → SepProp}
    (tag : BitVec 64) (tailLen : Nat) (hPay : Relocatable nPay Pay)
    (hsz : 8 + (nPay + tailLen) = sz := by decide)
    (hoff : 8#64 + BitVec.ofNat 64 nPay = offTail := by decide) :
    Relocatable sz (fun p =>
      ∃ₛ tail : List (BitVec 8),
        ⌜p.toNat + sz ≤ 2 ^ 64 ∧ tail.length = tailLen⌝ ∗
        ptsToU64 p .full tag ∗
        Pay (p + 8#64) ∗
        ptsTo (p + offTail) .full tail) := by
  subst hsz hoff
  exact Relocatable.sepExists fun tail =>
    reloc_bound_and_pure fun hlen =>
      reloc_seq3 (relocatable_ptsToU64 tag) hPay (relocatable_ptsTo tail hlen) rfl rfl rfl

theorem reloc_tagged2_tail {n1 n2 sz : Nat} {off2 offTail : BitVec 64}
    {P1 P2 : BitVec 64 → SepProp}
    (tag : BitVec 64) (tailLen : Nat) (h1 : Relocatable n1 P1) (h2 : Relocatable n2 P2)
    (hsz : 8 + (n1 + (n2 + tailLen)) = sz := by decide)
    (hoff2 : 8#64 + BitVec.ofNat 64 n1 = off2 := by decide)
    (hoffTail : 8#64 + (BitVec.ofNat 64 n1 + BitVec.ofNat 64 n2) = offTail := by decide) :
    Relocatable sz (fun p =>
      ∃ₛ tail : List (BitVec 8),
        ⌜p.toNat + sz ≤ 2 ^ 64 ∧ tail.length = tailLen⌝ ∗
        ptsToU64 p .full tag ∗
        P1 (p + 8#64) ∗
        P2 (p + off2) ∗
        ptsTo (p + offTail) .full tail) := by
  subst hsz hoff2 hoffTail
  exact Relocatable.sepExists fun tail =>
    reloc_bound_and_pure fun hlen =>
      reloc_seq4 (relocatable_ptsToU64 tag) h1 h2 (relocatable_ptsTo tail hlen) rfl rfl rfl rfl

/-! ## 2. `Error`, `Message`, `Chain`, `VersionNegotiationPB`, & `ChainPB` Relocation -/

theorem reloc_spqrErrorOwn (err : Error) :
    Relocatable 24 (fun p => SpqrErrorOwn p .full err) := by
  unfold SpqrErrorOwn
  apply Relocatable.sepExists; intro bs
  exact reloc_bound_and_pure fun hmatch =>
    Relocatable.frame_const _ (relocatable_ptsTo bs hmatch.1)

private theorem reloc_chunkOwn (c : Chunk) :
    Relocatable 34 (fun p => ChunkOwn p .full c) :=
  Relocatable.bound_left
    (reloc_seq2 (relocatable_ptsTo c.data.toList c.data.2) (relocatable_ptsToU16 c.index))

private theorem reloc_msg_tag (ep : BitVec 64) (tag : BitVec 8) :
    Relocatable 48 (fun p =>
      ⌜p.toNat + 48 ≤ 2 ^ 64⌝ ∗
      ptsToU64 p .full ep ∗
      ∃ₛ tail : List (BitVec 8),
        ⌜tail.length = 39⌝ ∗ ptsToU8 (p + 8#64) .full tag ∗ ptsTo (p + 9#64) .full tail) := by
  have hpay : Relocatable 40 (fun q =>
      ∃ₛ tail : List (BitVec 8),
        ⌜tail.length = 39⌝ ∗ ptsToU8 q .full tag ∗ ptsTo (q + 1#64) .full tail) :=
    Relocatable.sepExists fun tail =>
      Relocatable.pure_left _ fun hlen =>
        reloc_seq2 (relocatable_ptsToU8 tag) (relocatable_ptsTo tail hlen)
  have hseq := reloc_seq2 (sz := 48) (o1 := 8#64) (relocatable_ptsToU64 ep) hpay
  have h9 : (8#64 : BitVec 64) + 1#64 = 9#64 := by decide
  exact Relocatable.bound_left (by simpa only [BitVec.add_assoc, h9] using hseq)

private theorem reloc_msg_chunk (ep : BitVec 64) (tag : BitVec 8) (c : Chunk) :
    Relocatable 48 (fun p =>
      ⌜p.toNat + 48 ≤ 2 ^ 64⌝ ∗
      ptsToU64 p .full ep ∗
      ∃ₛ p0 p1 : List (BitVec 8),
        ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗
        ptsToU8 (p + 8#64) .full tag ∗ ptsTo (p + 9#64) .full p0 ∗
        ChunkOwn (p + 0x0a#64) .full c ∗ ptsTo (p + 0x2c#64) .full p1) := by
  have hpay : Relocatable 40 (fun q =>
      ∃ₛ p0 p1 : List (BitVec 8),
        ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗
        ptsToU8 q .full tag ∗ ptsTo (q + 1#64) .full p0 ∗
        ChunkOwn (q + 2#64) .full c ∗ ptsTo (q + 36#64) .full p1) :=
    Relocatable.sepExists fun p0 =>
      Relocatable.sepExists fun p1 =>
        Relocatable.pure_left _ fun ⟨hp0, hp1⟩ =>
          reloc_seq4 (relocatable_ptsToU8 tag) (relocatable_ptsTo p0 hp0)
            (reloc_chunkOwn c) (relocatable_ptsTo p1 hp1)
  have hseq := reloc_seq2 (sz := 48) (o1 := 8#64) (relocatable_ptsToU64 ep) hpay
  have h9 : (8#64 : BitVec 64) + 1#64 = 9#64 := by decide
  have h10 : (8#64 : BitVec 64) + 2#64 = 0x0a#64 := by decide
  have h44 : (8#64 : BitVec 64) + 36#64 = 0x2c#64 := by decide
  exact Relocatable.bound_left (by simpa only [BitVec.add_assoc, h9, h10, h44] using hseq)

theorem reloc_messageOwn (msg : Message spqrPolyApi) :
    Relocatable 48 (fun p => MessageOwn p .full msg) := by
  unfold MessageOwn
  cases msg.payload with
  | none => exact reloc_msg_tag msg.epoch 0#8
  | hdr c => exact reloc_msg_chunk msg.epoch 1#8 c
  | ek c => exact reloc_msg_chunk msg.epoch 2#8 c
  | ekCt1Ack c => exact reloc_msg_chunk msg.epoch 3#8 c
  | ct1Ack _ => exact reloc_msg_tag msg.epoch 4#8
  | ct1 c => exact reloc_msg_chunk msg.epoch 5#8 c
  | ct2 c => exact reloc_msg_chunk msg.epoch 6#8 c

private theorem reloc_vecDequeChainEpochOwn (block : BitVec 64 → Nat → SepProp)
    (links : List ChainEpoch) :
    Relocatable 32 (fun p => VecDequeChainEpochOwn block p .full links) := by
  unfold VecDequeChainEpochOwn
  apply Relocatable.sepExists; intro cap
  apply Relocatable.sepExists; intro head
  apply Relocatable.sepExists; intro bufPtr
  exact reloc_bound_and_pure fun _ =>
    reloc_seq4
      (relocatable_ptsToU64 (BitVec.ofNat 64 cap))
      (relocatable_ptsToU64 bufPtr)
      (relocatable_ptsToU64 (BitVec.ofNat 64 head))
      (Relocatable.frame_const _ (relocatable_ptsToU64 (BitVec.ofNat 64 links.length)))

theorem reloc_chainOwn (block : BitVec 64 → Nat → SepProp) (ch : Chain) :
    Relocatable 88 (fun p => ChainOwn block p .full ch) := by
  unfold ChainOwn
  apply Relocatable.sepExists; intro pad
  exact reloc_bound_and_pure fun hpad =>
    reloc_seq8
      (reloc_vecDequeChainEpochOwn block ch.links)
      (relocatable_spqrByteVecOwn block ch.nextRoot)
      (relocatable_ptsToU64 ch.currentEpoch)
      (relocatable_ptsToU64 ch.sendEpoch)
      (relocatable_ptsToU32 ch.params.maxJump)
      (relocatable_ptsToU32 ch.params.maxOooKeys)
      (relocatable_ptsToU32 ch.dir.toI32)
      (relocatable_ptsTo pad hpad)

private theorem reloc_optChainParamsPB (opt : Option ChainParamsPB) :
    Relocatable 12 (fun p => OptChainParamsPBOwn p .full opt) := by
  cases opt with
  | none =>
    exact Relocatable.sepExists fun tail =>
      reloc_bound_and_pure fun hlen =>
        reloc_seq2 (relocatable_ptsToU32 0#32) (relocatable_ptsTo tail hlen)
  | some cp =>
    exact Relocatable.bound_left
      (reloc_seq3 (relocatable_ptsToU32 1#32)
        (relocatable_ptsToU32 cp.maxJump) (relocatable_ptsToU32 cp.maxOooKeys))

private theorem reloc_versionNegotiationPB (block : BitVec 64 → Nat → SepProp)
    (vn : VersionNegotiationPB) :
    Relocatable 48 (fun p => VersionNegotiationPBOwn block p .full vn) := by
  unfold VersionNegotiationPBOwn
  apply Relocatable.sepExists; intro pad
  exact reloc_bound_and_pure fun hpad =>
    reloc_seq5
      (relocatable_spqrByteVecOwn block vn.authKey)
      (reloc_optChainParamsPB vn.chainParams)
      (relocatable_ptsToU32 vn.direction)
      (relocatable_ptsToU32 vn.minVersion)
      (relocatable_ptsTo pad hpad)

theorem reloc_optVersionNegotiationPB (block : BitVec 64 → Nat → SepProp)
    (opt : Option VersionNegotiationPB) :
    Relocatable 48 (fun p => OptVersionNegotiationPBOwn block p .full opt) := by
  cases opt with
  | none => exact reloc_niche_tail vecNoneNicheWord 40
  | some vn => exact reloc_versionNegotiationPB block vn

theorem reloc_chainPB (block : BitVec 64 → Nat → SepProp) (pb : ChainPB) :
    Relocatable 80 (fun p => ChainPBOwn block p .full pb) := by
  unfold ChainPBOwn
  apply Relocatable.sepExists; intro cap
  apply Relocatable.sepExists; intro bufPtr
  let R : SepProp :=
    if cap = 0 then emp
    else ChainEpochPBSliceOwn block bufPtr .full pb.links ∗
      (if Dfrac.full = .full then
         ptsToUninit (bufPtr + BitVec.ofNat 64 (pb.links.length * 112))
           ((cap - pb.links.length) * 112) ∗
         block bufPtr (cap * 112)
       else emp)
  refine reloc_bound_and_pure fun _ => ?_
  have h8 : Relocatable 80 (fun p =>
      ptsToU64 p .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (p + 8#64) .full bufPtr ∗
      (ptsToU64 (p + 0x10#64) .full (BitVec.ofNat 64 pb.links.length) ∗ R) ∗
      SpqrByteVecOwn block (p + 0x18#64) .full pb.nextRoot ∗
      ptsToU64 (p + 0x30#64) .full pb.currentEpoch ∗
      ptsToU64 (p + 0x38#64) .full pb.sendEpoch ∗
      OptChainParamsPBOwn (p + 0x40#64) .full pb.params ∗
      ptsToU32 (p + 0x4c#64) .full pb.direction) :=
    reloc_seq8
      (relocatable_ptsToU64 (BitVec.ofNat 64 cap))
      (relocatable_ptsToU64 bufPtr)
      (Relocatable.frame_const R (relocatable_ptsToU64 (BitVec.ofNat 64 pb.links.length)))
      (relocatable_spqrByteVecOwn block pb.nextRoot)
      (relocatable_ptsToU64 pb.currentEpoch)
      (relocatable_ptsToU64 pb.sendEpoch)
      (reloc_optChainParamsPB pb.params)
      (relocatable_ptsToU32 pb.direction)
  exact Relocatable.congr (fun _ _ => ⟨by sep_perm, by sep_perm⟩) h8

theorem reloc_optChainPB (block : BitVec 64 → Nat → SepProp) (opt : Option ChainPB) :
    Relocatable 80 (fun p => OptChainPBOwn block p .full opt) := by
  cases opt with
  | none => exact reloc_niche_tail vecNoneNicheWord 72
  | some pb => exact reloc_chainPB block pb

/-! ## 3. `V1StatePB`, `OptPqRatchetInnerPB`, & `PqRatchetStatePB` Relocation -/

private theorem reloc_spqrNestedByteVec (block : BitVec 64 → Nat → SepProp)
    (vecs : List (List (BitVec 8))) :
    Relocatable 24 (fun p => SpqrNestedByteVecOwn block p .full vecs) := by
  unfold SpqrNestedByteVecOwn
  apply Relocatable.sepExists; intro cap
  apply Relocatable.sepExists; intro bufPtr
  exact reloc_bound_and_pure fun _ =>
    reloc_seq3
      (relocatable_ptsToU64 (BitVec.ofNat 64 cap))
      (relocatable_ptsToU64 bufPtr)
      (Relocatable.frame_const _ (relocatable_ptsToU64 (BitVec.ofNat 64 vecs.length)))

theorem reloc_optProtoAuth (block : BitVec 64 → Nat → SepProp)
    (opt : Option ProtoAuthenticator) :
    Relocatable 48 (fun p => OptProtoAuthenticatorOwn block p .full opt) := by
  cases opt with
  | none => exact reloc_niche_tail vecNoneNicheWord 40
  | some a =>
    exact Relocatable.bound_left
      (reloc_seq2 (relocatable_spqrByteVecOwn block a.rootKey)
        (relocatable_spqrByteVecOwn block a.macKey))

private theorem reloc_protoPolyEncoder (block : BitVec 64 → Nat → SepProp)
    (pb : ProtoPolynomialEncoder) :
    Relocatable 56 (fun p => ProtoPolyEncoderOwn block p .full pb) :=
  Relocatable.sepExists fun pad =>
    reloc_bound_and_pure fun hpad =>
      reloc_seq4
        (reloc_spqrNestedByteVec block pb.pts)
        (reloc_spqrNestedByteVec block pb.polys)
        (relocatable_ptsToU32 pb.idx)
        (relocatable_ptsTo pad hpad)

theorem reloc_optPolyEncoderPB (block : BitVec 64 → Nat → SepProp)
    (opt : Option PolynomialEncoder) :
    Relocatable 56 (fun p => OptPolyEncoderPBOwn block p .full opt) := by
  cases opt with
  | none => exact reloc_niche_tail vecNoneNicheWord 48
  | some _ => exact reloc_protoPolyEncoder block _

private theorem reloc_protoPolyDecoder (block : BitVec 64 → Nat → SepProp)
    (pb : ProtoPolynomialDecoder) :
    Relocatable 40 (fun p => ProtoPolyDecoderOwn block p .full pb) :=
  Relocatable.sepExists fun pad =>
    reloc_bound_and_pure fun hpad =>
      reloc_seq5
        (reloc_spqrNestedByteVec block pb.pts)
        (relocatable_ptsToU32 pb.ptsNeeded)
        (relocatable_ptsToU32 pb.polys)
        (relocatable_ptsToU8 (if pb.isComplete then 1#8 else 0#8))
        (relocatable_ptsTo pad hpad)

theorem reloc_optPolyDecoderPB (block : BitVec 64 → Nat → SepProp)
    (opt : Option PolynomialDecoder) :
    Relocatable 40 (fun p => OptPolyDecoderPBOwn block p .full opt) := by
  cases opt with
  | none => exact reloc_niche_tail vecNoneNicheWord 32
  | some _ => exact reloc_protoPolyDecoder block _

private theorem reloc_optUcKeysUnsampledPB (block : BitVec 64 → Nat → SepProp)
    (opt : Option V1State.Unchunked.KeysUnsampled) :
    Relocatable 56 (fun p => OptUnchunkedKeysUnsampledPBOwn block p .full opt) := by
  cases opt with
  | none => exact reloc_niche_tail nicheMinus2Word 48
  | some u =>
    exact Relocatable.bound_left
      (reloc_seq2 (reloc_optProtoAuth block u.auth) (relocatable_ptsToU64 u.epoch))

private theorem reloc_optUcHeaderSentPB (block : BitVec 64 → Nat → SepProp)
    (opt : Option V1State.Unchunked.HeaderSent) :
    Relocatable 104 (fun p => OptUnchunkedHeaderSentPBOwn block p .full opt) := by
  cases opt with
  | none => exact reloc_niche_tail vecNoneNicheWord 96
  | some u =>
    exact Relocatable.bound_left
      (reloc_seq4 (relocatable_spqrByteVecOwn block u.ek) (relocatable_spqrByteVecOwn block u.dk)
        (reloc_optProtoAuth block u.auth) (relocatable_ptsToU64 u.epoch))

private theorem reloc_optUcEkSentPB (block : BitVec 64 → Nat → SepProp)
    (opt : Option V1State.Unchunked.EkSent) :
    Relocatable 80 (fun p => OptUnchunkedEkSentPBOwn block p .full opt) := by
  cases opt with
  | none => exact reloc_niche_tail vecNoneNicheWord 72
  | some u =>
    exact Relocatable.bound_left
      (reloc_seq3 (relocatable_spqrByteVecOwn block u.dk)
        (reloc_optProtoAuth block u.auth) (relocatable_ptsToU64 u.epoch))

private theorem reloc_optUcEkSentCt1ReceivedPB (block : BitVec 64 → Nat → SepProp)
    (opt : Option V1State.Unchunked.EkSentCt1Received) :
    Relocatable 104 (fun p => OptUnchunkedEkSentCt1ReceivedPBOwn block p .full opt) := by
  cases opt with
  | none => exact reloc_niche_tail vecNoneNicheWord 96
  | some u =>
    exact Relocatable.bound_left
      (reloc_seq4 (relocatable_spqrByteVecOwn block u.dk) (relocatable_spqrByteVecOwn block u.ct1)
        (reloc_optProtoAuth block u.auth) (relocatable_ptsToU64 u.epoch))

private theorem reloc_optUcNoHeaderReceivedPB (block : BitVec 64 → Nat → SepProp)
    (opt : Option V1State.Unchunked.NoHeaderReceived) :
    Relocatable 56 (fun p => OptUnchunkedNoHeaderReceivedPBOwn block p .full opt) := by
  cases opt with
  | none => exact reloc_niche_tail nicheMinus2Word 48
  | some u =>
    exact Relocatable.bound_left
      (reloc_seq2 (reloc_optProtoAuth block u.auth) (relocatable_ptsToU64 u.epoch))

private theorem reloc_optUcHeaderReceivedPB (block : BitVec 64 → Nat → SepProp)
    (opt : Option V1State.Unchunked.HeaderReceived) :
    Relocatable 80 (fun p => OptUnchunkedHeaderReceivedPBOwn block p .full opt) := by
  cases opt with
  | none => exact reloc_niche_tail vecNoneNicheWord 72
  | some u =>
    exact Relocatable.bound_left
      (reloc_seq3 (relocatable_spqrByteVecOwn block u.hdr)
        (reloc_optProtoAuth block u.auth) (relocatable_ptsToU64 u.epoch))

private theorem reloc_optUcCt1SentPB (block : BitVec 64 → Nat → SepProp)
    (opt : Option V1State.Unchunked.Ct1Sent) :
    Relocatable 128 (fun p => OptUnchunkedCt1SentPBOwn block p .full opt) := by
  cases opt with
  | none => exact reloc_niche_tail vecNoneNicheWord 120
  | some u =>
    exact Relocatable.bound_left
      (reloc_seq5 (relocatable_spqrByteVecOwn block u.hdr) (relocatable_spqrByteVecOwn block u.es)
        (relocatable_spqrByteVecOwn block u.ct1) (reloc_optProtoAuth block u.auth)
        (relocatable_ptsToU64 u.epoch))

private theorem reloc_optUcCt1SentEkReceivedPB (block : BitVec 64 → Nat → SepProp)
    (opt : Option V1State.Unchunked.Ct1SentEkReceived) :
    Relocatable 128 (fun p => OptUnchunkedCt1SentEkReceivedPBOwn block p .full opt) := by
  cases opt with
  | none => exact reloc_niche_tail vecNoneNicheWord 120
  | some u =>
    exact Relocatable.bound_left
      (reloc_seq5 (relocatable_spqrByteVecOwn block u.es) (relocatable_spqrByteVecOwn block u.ek)
        (relocatable_spqrByteVecOwn block u.ct1) (reloc_optProtoAuth block u.auth)
        (relocatable_ptsToU64 u.epoch))

private theorem reloc_optUcCt2SentPB (block : BitVec 64 → Nat → SepProp)
    (opt : Option V1State.Unchunked.Ct2Sent) :
    Relocatable 56 (fun p => OptUnchunkedCt2SentPBOwn block p .full opt) := by
  cases opt with
  | none => exact reloc_niche_tail nicheMinus2Word 48
  | some u =>
    exact Relocatable.bound_left
      (reloc_seq2 (reloc_optProtoAuth block u.auth) (relocatable_ptsToU64 u.epoch))

theorem reloc_chunkedKeysUnsampledPB (block : BitVec 64 → Nat → SepProp)
    (v : V1State.Chunked.KeysUnsampled) :
    Relocatable 56 (fun p => ChunkedKeysUnsampledPBOwn block p .full v) :=
  reloc_optUcKeysUnsampledPB block v.uc

theorem reloc_chunkedKeysSampledPB (block : BitVec 64 → Nat → SepProp)
    (v : V1State.Chunked.KeysSampled) :
    Relocatable 160 (fun p => ChunkedKeysSampledPBOwn block p .full v) :=
  Relocatable.bound_left
    (reloc_seq2 (reloc_optUcHeaderSentPB block v.uc) (reloc_optPolyEncoderPB block v.sendingHdr))

theorem reloc_chunkedHeaderSentPB (block : BitVec 64 → Nat → SepProp)
    (v : V1State.Chunked.HeaderSent) :
    Relocatable 176 (fun p => ChunkedHeaderSentPBOwn block p .full v) :=
  Relocatable.bound_left
    (reloc_seq3 (reloc_optUcEkSentPB block v.uc)
      (reloc_optPolyEncoderPB block v.sendingEk)
      (reloc_optPolyDecoderPB block v.receivingCt1))

theorem reloc_chunkedCt1ReceivedPB (block : BitVec 64 → Nat → SepProp)
    (v : V1State.Chunked.Ct1Received) :
    Relocatable 160 (fun p => ChunkedCt1ReceivedPBOwn block p .full v) :=
  Relocatable.bound_left
    (reloc_seq2 (reloc_optUcEkSentCt1ReceivedPB block v.uc)
      (reloc_optPolyEncoderPB block v.sendingEk))

theorem reloc_chunkedEkSentCt1ReceivedPB (block : BitVec 64 → Nat → SepProp)
    (v : V1State.Chunked.EkSentCt1Received) :
    Relocatable 144 (fun p => ChunkedEkSentCt1ReceivedPBOwn block p .full v) :=
  Relocatable.bound_left
    (reloc_seq2 (reloc_optUcEkSentCt1ReceivedPB block v.uc)
      (reloc_optPolyDecoderPB block v.receivingCt2))

theorem reloc_chunkedNoHeaderReceivedPB (block : BitVec 64 → Nat → SepProp)
    (v : V1State.Chunked.NoHeaderReceived) :
    Relocatable 96 (fun p => ChunkedNoHeaderReceivedPBOwn block p .full v) :=
  Relocatable.bound_left
    (reloc_seq2 (reloc_optPolyDecoderPB block v.receivingHdr)
      (reloc_optUcNoHeaderReceivedPB block v.uc))

theorem reloc_chunkedHeaderReceivedPB (block : BitVec 64 → Nat → SepProp)
    (v : V1State.Chunked.HeaderReceived) :
    Relocatable 120 (fun p => ChunkedHeaderReceivedPBOwn block p .full v) :=
  Relocatable.bound_left
    (reloc_seq2 (reloc_optUcHeaderReceivedPB block v.uc)
      (reloc_optPolyDecoderPB block v.receivingEk))

theorem reloc_chunkedCt1SampledPB (block : BitVec 64 → Nat → SepProp)
    (v : V1State.Chunked.Ct1Sampled) :
    Relocatable 224 (fun p => ChunkedCt1SampledPBOwn block p .full v) :=
  Relocatable.bound_left
    (reloc_seq3 (reloc_optUcCt1SentPB block v.uc)
      (reloc_optPolyEncoderPB block v.sendingCt1)
      (reloc_optPolyDecoderPB block v.receivingEk))

theorem reloc_chunkedEkReceivedCt1SampledPB (block : BitVec 64 → Nat → SepProp)
    (v : V1State.Chunked.EkReceivedCt1Sampled) :
    Relocatable 184 (fun p => ChunkedEkReceivedCt1SampledPBOwn block p .full v) :=
  Relocatable.bound_left
    (reloc_seq2 (reloc_optUcCt1SentEkReceivedPB block v.uc)
      (reloc_optPolyEncoderPB block v.sendingCt1))

theorem reloc_chunkedCt1AcknowledgedPB (block : BitVec 64 → Nat → SepProp)
    (v : V1State.Chunked.Ct1Acknowledged) :
    Relocatable 168 (fun p => ChunkedCt1AcknowledgedPBOwn block p .full v) :=
  Relocatable.bound_left
    (reloc_seq2 (reloc_optUcCt1SentPB block v.uc)
      (reloc_optPolyDecoderPB block v.receivingEk))

theorem reloc_chunkedCt2SampledPB (block : BitVec 64 → Nat → SepProp)
    (v : V1State.Chunked.Ct2Sampled) :
    Relocatable 112 (fun p => ChunkedCt2SampledPBOwn block p .full v) :=
  Relocatable.bound_left
    (reloc_seq2 (reloc_optPolyEncoderPB block v.sendingCt2)
      (reloc_optUcCt2SentPB block v.uc))

theorem reloc_v1StatePB (block : BitVec 64 → Nat → SepProp) (pb : V1State) :
    Relocatable 224 (fun p => V1StatePBOwn block p .full pb) := by
  unfold V1StatePBOwn
  cases pb.innerState with
  | none => exact reloc_niche_tail nicheMinus2Word 216
  | some inner =>
    cases inner with
    | keysUnsampled v =>
      exact reloc_tagged_tail 0x8000000000000000#64 160 (reloc_chunkedKeysUnsampledPB block v)
    | keysSampled v =>
      exact reloc_tagged_tail 0x8000000000000001#64 56 (reloc_chunkedKeysSampledPB block v)
    | headerSent v =>
      exact reloc_tagged_tail 0x8000000000000002#64 40 (reloc_chunkedHeaderSentPB block v)
    | ct1Received v =>
      exact reloc_tagged_tail 0x8000000000000003#64 56 (reloc_chunkedCt1ReceivedPB block v)
    | ekSentCt1Received v =>
      exact reloc_tagged_tail 0x8000000000000004#64 72 (reloc_chunkedEkSentCt1ReceivedPB block v)
    | noHeaderReceived v =>
      exact reloc_tagged_tail 0x8000000000000005#64 120 (reloc_chunkedNoHeaderReceivedPB block v)
    | headerReceived v =>
      exact reloc_tagged_tail 0x8000000000000006#64 96 (reloc_chunkedHeaderReceivedPB block v)
    | ct1Sampled v =>
      exact reloc_chunkedCt1SampledPB block v
    | ekReceivedCt1Sampled v =>
      exact reloc_tagged_tail 0x8000000000000008#64 32 (reloc_chunkedEkReceivedCt1SampledPB block v)
    | ct1Acknowledged v =>
      exact reloc_tagged_tail 0x8000000000000009#64 48 (reloc_chunkedCt1AcknowledgedPB block v)
    | ct2Sampled v =>
      exact reloc_tagged_tail 0x800000000000000a#64 104 (reloc_chunkedCt2SampledPB block v)

theorem reloc_optPqRatchetInnerPB (block : BitVec 64 → Nat → SepProp)
    (opt : Option PqRatchetState.Inner) :
    Relocatable 224 (fun p => OptPqRatchetInnerPBOwn block p .full opt) := by
  cases opt with
  | none => exact reloc_niche_tail nicheMinus3Word 216
  | some inner =>
    cases inner with
    | v1 pb => exact reloc_v1StatePB block pb

theorem reloc_pqRatchetStatePB (block : BitVec 64 → Nat → SepProp)
    (st : PqRatchetState) :
    Relocatable 352 (fun p => PqRatchetStatePBOwn block p .full st) :=
  Relocatable.bound_left
    (reloc_seq3
      (reloc_optVersionNegotiationPB block st.versionNegotiation)
      (reloc_optChainPB block st.chain)
      (reloc_optPqRatchetInnerPB block st.inner))

end LibsignalBinary.Proofs.Spqr.TopApiRelocBase
