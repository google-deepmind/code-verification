/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.ProtoEncodeV2Defs

/-!
# SPQR v1.6.0 `States::into_pb` `V1StatePBOwn` Packing Lemmas (`StatesIntoPbWordsBase`)

Pure `V1StatePBOwn` reassembly lemmas (`pack_pb_*`) for all 11 constructors of `States::into_pb`
in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesIntoPbWordsBase

open Arm64
open AtomSep (
  SepProp Dfrac Entails ptsTo ptsToU64 ptsTo_append
  sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro pure_sepConj_intro_left
)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (States spqrPolyApi spqrAuthApi)
open CryptoVerification.LibsignalSpqrV1.Chunked.SendEk (KeysUnsampled KeysSampled HeaderSent Ct1Received EkSentCt1Received)
open CryptoVerification.LibsignalSpqrV1.Chunked.SendCt (NoHeaderReceived HeaderReceived Ct1Sampled EkReceivedCt1Sampled Ct1Acknowledged Ct2Sampled)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrByteVecOwn AuthenticatorOwn ProtoPolyEncoderOwn ProtoPolyDecoderOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  OptProtoAuthenticatorOwn OptPolyEncoderPBOwn OptPolyDecoderPBOwn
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
  ChunkedCt1AcknowledgedPBOwn ChunkedCt2SampledPBOwn V1StatePBOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeV2Defs (add_bound_le pure_intro_left)

private theorem optProtoAuthenticatorOwn_some_intoPb {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac)
    (auth : CryptoVerification.LibsignalSpqrV1.Authenticator) :
    OptProtoAuthenticatorOwn block ptr dq (some ((spqrAuthApi F).into_pb auth)) =
      AuthenticatorOwn block ptr dq auth := rfl

private theorem optPolyEncoderPBOwn_some_intoPb
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac)
    (enc : CryptoVerification.LibsignalSpqrV1.PolyEncoder) :
    OptPolyEncoderPBOwn block ptr dq (some (spqrPolyApi.encoder_into_pb enc)) =
      ProtoPolyEncoderOwn block ptr dq enc.intoPb := rfl

private theorem optPolyDecoderPBOwn_some_intoPb
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac)
    (dec : CryptoVerification.LibsignalSpqrV1.PolyDecoder) :
    OptPolyDecoderPBOwn block ptr dq (some (spqrPolyApi.decoder_into_pb dec)) =
      ProtoPolyDecoderOwn block ptr dq dec.intoPb := rfl

private theorem ptsTo_split_at (ptr : BitVec 64) (n1 : Nat) (b1 b2 : List (BitVec 8))
    (h1 : b1.length = n1) (h64 : b1.length + b2.length ≤ 2 ^ 64) :
    ptsTo ptr .full (b1 ++ b2) =
      (ptsTo ptr .full b1 ∗ ptsTo (ptr + BitVec.ofNat 64 n1) .full b2) := by
  subst h1; exact ptsTo_append h64

private theorem ptsTo_split_off (base : BitVec 64) (o1 o2 : Nat) (b1 b2 : List (BitVec 8))
    (ho : o1 + b1.length = o2) (h64 : b1.length + b2.length ≤ 2 ^ 64) :
    ptsTo (base + BitVec.ofNat 64 o1) .full (b1 ++ b2) =
      (ptsTo (base + BitVec.ofNat 64 o1) .full b1 ∗
       ptsTo (base + BitVec.ofNat 64 o2) .full b2) := by
  subst ho; rw [ptsTo_append h64, BitVec.add_assoc, ← BitVec.ofNat_add]

/-! ## Pure `V1StatePBOwn` Reassembly Lemmas for All 11 Variants -/

theorem pack_pb_keysUnsampled {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (sret : BitVec 64)
    (s : KeysUnsampled (spqrAuthApi F))
    (sretBs authBs tail : List (BitVec 8)) (Hauth : SepProp)
    (hbnd : sret.toNat + 0xe0 ≤ 2 ^ 64)
    (hauth_len : authBs.length = 48) (htail_len : tail.length = 160)
    (hauth_rec : ∀ dst : BitVec 64, dst.toNat + 48 ≤ 2 ^ 64 →
      (ptsTo dst .full authBs ∗ Hauth) ⊢ AuthenticatorOwn block dst .full s.uc.auth)
    (hsret : sretBs =
      leBytes64 0x8000000000000000#64 ++ (authBs ++ (leBytes64 s.uc.epoch ++ tail)) := by
      simp only [List.append_assoc]) :
    (ptsTo sret .full sretBs ∗ Hauth) ⊢
      V1StatePBOwn block sret .full
        (States.keysUnsampled s : States spqrPolyApi (spqrAuthApi F)).into_pb := by
  rw [hsret,
      ptsTo_split_at sret 8 _ _ rfl (by simp [hauth_len, htail_len]),
      ptsTo_split_off sret 8 56 _ _ (by omega) (by simp [hauth_len, htail_len]),
      ptsTo_split_off sret 56 64 _ _ rfl (by simp [htail_len])]
  dsimp only [States.into_pb, KeysUnsampled.into_pb,
    CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.KeysUnsampled.into_pb,
    V1StatePBOwn, ChunkedKeysUnsampledPBOwn, OptUnchunkedKeysUnsampledPBOwn,
    UnchunkedKeysUnsampledPBOwn]
  erw [optProtoAuthenticatorOwn_some_intoPb (F := F)]
  refine Entails.trans ?_
    (sepExists_intro (fun t =>
      ⌜sret.toNat + 224 ≤ 2 ^ 64 ∧ t.length = 160⌝ ∗
      ptsToU64 sret .full 0x8000000000000000#64 ∗
      (⌜(sret + 8#64).toNat + 56 ≤ 2 ^ 64⌝ ∗
       AuthenticatorOwn block (sret + 8#64) .full s.uc.auth ∗
       ptsToU64 ((sret + 8#64) + 0x30#64) .full s.uc.epoch) ∗
      ptsTo (sret + 0x40#64) .full t) tail)
  rw [BitVec.add_assoc, show (8#64 : BitVec 64) + 0x30#64 = 56#64 from rfl]
  refine Entails.trans ?_ (pure_intro_left ⟨hbnd, htail_len⟩)
  refine Entails.trans (by sep_frame; exact Entails.rfl :
    _ ⊢ (ptsTo (sret + 8#64) .full authBs ∗ Hauth) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (hauth_rec (sret + 8#64) (add_bound_le hbnd))) ?_
  refine Entails.trans ?_
    (sepConj_mono_right _ (sepConj_mono_left _ (pure_intro_left (add_bound_le hbnd))))
  sep_cancel

theorem pack_pb_keysSampled {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (sret : BitVec 64)
    (s : KeysSampled spqrPolyApi (spqrAuthApi F))
    (sretBs ekBs dkBs authBs encPbBs tail : List (BitVec 8))
    (Hek Hdk Hauth HencPb : SepProp)
    (hbnd : sret.toNat + 0xe0 ≤ 2 ^ 64)
    (hek_len : ekBs.length = 24) (hdk_len : dkBs.length = 24)
    (hauth_len : authBs.length = 48) (henc_len : encPbBs.length = 56)
    (htail_len : tail.length = 56)
    (hek_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full ekBs ∗ Hek) ⊢ SpqrByteVecOwn block dst .full s.uc.ek)
    (hdk_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full dkBs ∗ Hdk) ⊢ SpqrByteVecOwn block dst .full s.uc.dk)
    (hauth_rec : ∀ dst, dst.toNat + 48 ≤ 2 ^ 64 →
      (ptsTo dst .full authBs ∗ Hauth) ⊢ AuthenticatorOwn block dst .full s.uc.auth)
    (henc_rec : ∀ dst, dst.toNat + 56 ≤ 2 ^ 64 →
      (ptsTo dst .full encPbBs ∗ HencPb) ⊢
        ProtoPolyEncoderOwn block dst .full s.sending_hdr.intoPb)
    (hsret : sretBs =
      leBytes64 0x8000000000000001#64 ++
        (ekBs ++ (dkBs ++ (authBs ++ (leBytes64 s.uc.epoch ++ (encPbBs ++ tail))))) := by
      simp only [List.append_assoc]) :
    (ptsTo sret .full sretBs ∗ Hek ∗ Hdk ∗ Hauth ∗ HencPb) ⊢
      V1StatePBOwn block sret .full
        (States.keysSampled s : States spqrPolyApi (spqrAuthApi F)).into_pb := by
  rw [hsret,
      ptsTo_split_at sret 8 _ _ rfl (by simp [hek_len, hdk_len, hauth_len, henc_len, htail_len]),
      ptsTo_split_off sret 8 32 _ _ (by omega) (by simp [hek_len, hdk_len, hauth_len, henc_len, htail_len]),
      ptsTo_split_off sret 32 56 _ _ (by omega) (by simp [hdk_len, hauth_len, henc_len, htail_len]),
      ptsTo_split_off sret 56 104 _ _ (by omega) (by simp [hauth_len, henc_len, htail_len]),
      ptsTo_split_off sret 104 112 _ _ rfl (by simp [henc_len, htail_len]),
      ptsTo_split_off sret 112 168 _ _ (by omega) (by simp [henc_len, htail_len])]
  dsimp only [States.into_pb, KeysSampled.into_pb,
    CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.HeaderSent.into_pb,
    V1StatePBOwn, ChunkedKeysSampledPBOwn, OptUnchunkedHeaderSentPBOwn, UnchunkedHeaderSentPBOwn]
  erw [optProtoAuthenticatorOwn_some_intoPb (F := F), optPolyEncoderPBOwn_some_intoPb]
  refine Entails.trans ?_ (sepExists_intro _ tail)
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine Entails.trans ?_ (pure_intro_left ⟨hbnd, htail_len⟩)
  refine Entails.trans ?_
    (sepConj_mono_right _ (sepConj_mono_left _
      (Entails.trans (sepConj_mono_left _ (pure_intro_left (add_bound_le hbnd)))
        (pure_intro_left (add_bound_le hbnd)))))
  have h4 := sepConj_mono (hek_rec (sret + 8#64) (add_bound_le hbnd))
    (sepConj_mono (hdk_rec (sret + 32#64) (add_bound_le hbnd))
      (sepConj_mono (hauth_rec (sret + 56#64) (add_bound_le hbnd))
        (henc_rec (sret + 112#64) (add_bound_le hbnd))))
  refine Entails.trans (by sep_frame; exact Entails.rfl) (Entails.trans (sepConj_mono_left _ h4) ?_)
  sep_cancel

theorem pack_pb_headerSent {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (sret : BitVec 64)
    (s : HeaderSent spqrPolyApi (spqrAuthApi F))
    (sretBs dkBs authBs encPbBs decPbBs tail : List (BitVec 8))
    (Hdk Hauth HencPb HdecPb : SepProp)
    (hbnd : sret.toNat + 0xe0 ≤ 2 ^ 64)
    (hdk_len : dkBs.length = 24) (hauth_len : authBs.length = 48)
    (henc_len : encPbBs.length = 56) (hdec_len : decPbBs.length = 40)
    (htail_len : tail.length = 40)
    (hdk_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full dkBs ∗ Hdk) ⊢ SpqrByteVecOwn block dst .full s.uc.dk)
    (hauth_rec : ∀ dst, dst.toNat + 48 ≤ 2 ^ 64 →
      (ptsTo dst .full authBs ∗ Hauth) ⊢ AuthenticatorOwn block dst .full s.uc.auth)
    (henc_rec : ∀ dst, dst.toNat + 56 ≤ 2 ^ 64 →
      (ptsTo dst .full encPbBs ∗ HencPb) ⊢
        ProtoPolyEncoderOwn block dst .full s.sending_ek.intoPb)
    (hdec_rec : ∀ dst, dst.toNat + 40 ≤ 2 ^ 64 →
      (ptsTo dst .full decPbBs ∗ HdecPb) ⊢
        ProtoPolyDecoderOwn block dst .full s.receiving_ct1.intoPb)
    (hsret : sretBs =
      leBytes64 0x8000000000000002#64 ++
        (dkBs ++ (authBs ++ (leBytes64 s.uc.epoch ++ (encPbBs ++ (decPbBs ++ tail))))) := by
      simp only [List.append_assoc]) :
    (ptsTo sret .full sretBs ∗ Hdk ∗ Hauth ∗ HencPb ∗ HdecPb) ⊢
      V1StatePBOwn block sret .full
        (States.headerSent s : States spqrPolyApi (spqrAuthApi F)).into_pb := by
  rw [hsret,
      ptsTo_split_at sret 8 _ _ rfl (by simp [hdk_len, hauth_len, henc_len, hdec_len, htail_len]),
      ptsTo_split_off sret 8 32 _ _ (by omega) (by simp [hdk_len, hauth_len, henc_len, hdec_len, htail_len]),
      ptsTo_split_off sret 32 80 _ _ (by omega) (by simp [hauth_len, henc_len, hdec_len, htail_len]),
      ptsTo_split_off sret 80 88 _ _ rfl (by simp [henc_len, hdec_len, htail_len]),
      ptsTo_split_off sret 88 144 _ _ (by omega) (by simp [henc_len, hdec_len, htail_len]),
      ptsTo_split_off sret 144 184 _ _ (by omega) (by simp [hdec_len, htail_len])]
  dsimp only [States.into_pb, HeaderSent.into_pb,
    CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.EkSent.into_pb,
    V1StatePBOwn, ChunkedHeaderSentPBOwn, OptUnchunkedEkSentPBOwn, UnchunkedEkSentPBOwn]
  erw [optProtoAuthenticatorOwn_some_intoPb (F := F), optPolyEncoderPBOwn_some_intoPb,
      optPolyDecoderPBOwn_some_intoPb]
  refine Entails.trans ?_ (sepExists_intro _ tail)
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine Entails.trans ?_ (pure_intro_left ⟨hbnd, htail_len⟩)
  refine Entails.trans ?_
    (sepConj_mono_right _ (sepConj_mono_left _
      (Entails.trans (sepConj_mono_left _ (pure_intro_left (add_bound_le hbnd)))
        (pure_intro_left (add_bound_le hbnd)))))
  have h4 := sepConj_mono (hdk_rec (sret + 8#64) (add_bound_le hbnd))
    (sepConj_mono (hauth_rec (sret + 32#64) (add_bound_le hbnd))
      (sepConj_mono (henc_rec (sret + 88#64) (add_bound_le hbnd))
        (hdec_rec (sret + 144#64) (add_bound_le hbnd))))
  refine Entails.trans (by sep_frame; exact Entails.rfl) (Entails.trans (sepConj_mono_left _ h4) ?_)
  sep_cancel

theorem pack_pb_ct1Received {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (sret : BitVec 64)
    (s : Ct1Received spqrPolyApi (spqrAuthApi F))
    (sretBs dkBs ct1Bs authBs encPbBs tail : List (BitVec 8))
    (Hdk Hct1 Hauth HencPb : SepProp)
    (hbnd : sret.toNat + 0xe0 ≤ 2 ^ 64)
    (hdk_len : dkBs.length = 24) (hct1_len : ct1Bs.length = 24)
    (hauth_len : authBs.length = 48) (henc_len : encPbBs.length = 56)
    (htail_len : tail.length = 56)
    (hdk_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full dkBs ∗ Hdk) ⊢ SpqrByteVecOwn block dst .full s.uc.dk)
    (hct1_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full ct1Bs ∗ Hct1) ⊢ SpqrByteVecOwn block dst .full s.uc.ct1)
    (hauth_rec : ∀ dst, dst.toNat + 48 ≤ 2 ^ 64 →
      (ptsTo dst .full authBs ∗ Hauth) ⊢ AuthenticatorOwn block dst .full s.uc.auth)
    (henc_rec : ∀ dst, dst.toNat + 56 ≤ 2 ^ 64 →
      (ptsTo dst .full encPbBs ∗ HencPb) ⊢
        ProtoPolyEncoderOwn block dst .full s.sending_ek.intoPb)
    (hsret : sretBs =
      leBytes64 0x8000000000000003#64 ++
        (dkBs ++ (ct1Bs ++ (authBs ++ (leBytes64 s.uc.epoch ++ (encPbBs ++ tail))))) := by
      simp only [List.append_assoc]) :
    (ptsTo sret .full sretBs ∗ Hdk ∗ Hct1 ∗ Hauth ∗ HencPb) ⊢
      V1StatePBOwn block sret .full
        (States.ct1Received s : States spqrPolyApi (spqrAuthApi F)).into_pb := by
  rw [hsret,
      ptsTo_split_at sret 8 _ _ rfl (by simp [hdk_len, hct1_len, hauth_len, henc_len, htail_len]),
      ptsTo_split_off sret 8 32 _ _ (by omega) (by simp [hdk_len, hct1_len, hauth_len, henc_len, htail_len]),
      ptsTo_split_off sret 32 56 _ _ (by omega) (by simp [hct1_len, hauth_len, henc_len, htail_len]),
      ptsTo_split_off sret 56 104 _ _ (by omega) (by simp [hauth_len, henc_len, htail_len]),
      ptsTo_split_off sret 104 112 _ _ rfl (by simp [henc_len, htail_len]),
      ptsTo_split_off sret 112 168 _ _ (by omega) (by simp [henc_len, htail_len])]
  dsimp only [States.into_pb, Ct1Received.into_pb,
    CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.EkSentCt1Received.into_pb,
    V1StatePBOwn, ChunkedCt1ReceivedPBOwn, OptUnchunkedEkSentCt1ReceivedPBOwn,
    UnchunkedEkSentCt1ReceivedPBOwn]
  erw [optProtoAuthenticatorOwn_some_intoPb (F := F), optPolyEncoderPBOwn_some_intoPb]
  refine Entails.trans ?_ (sepExists_intro _ tail)
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine Entails.trans ?_ (pure_intro_left ⟨hbnd, htail_len⟩)
  refine Entails.trans ?_
    (sepConj_mono_right _ (sepConj_mono_left _
      (Entails.trans (sepConj_mono_left _ (pure_intro_left (add_bound_le hbnd)))
        (pure_intro_left (add_bound_le hbnd)))))
  have h4 := sepConj_mono (hdk_rec (sret + 8#64) (add_bound_le hbnd))
    (sepConj_mono (hct1_rec (sret + 32#64) (add_bound_le hbnd))
      (sepConj_mono (hauth_rec (sret + 56#64) (add_bound_le hbnd))
        (henc_rec (sret + 112#64) (add_bound_le hbnd))))
  refine Entails.trans (by sep_frame; exact Entails.rfl) (Entails.trans (sepConj_mono_left _ h4) ?_)
  sep_cancel

theorem pack_pb_ekSentCt1Received {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (sret : BitVec 64)
    (s : EkSentCt1Received spqrPolyApi (spqrAuthApi F))
    (sretBs dkBs ct1Bs authBs decPbBs tail : List (BitVec 8))
    (Hdk Hct1 Hauth HdecPb : SepProp)
    (hbnd : sret.toNat + 0xe0 ≤ 2 ^ 64)
    (hdk_len : dkBs.length = 24) (hct1_len : ct1Bs.length = 24)
    (hauth_len : authBs.length = 48) (hdec_len : decPbBs.length = 40)
    (htail_len : tail.length = 72)
    (hdk_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full dkBs ∗ Hdk) ⊢ SpqrByteVecOwn block dst .full s.uc.dk)
    (hct1_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full ct1Bs ∗ Hct1) ⊢ SpqrByteVecOwn block dst .full s.uc.ct1)
    (hauth_rec : ∀ dst, dst.toNat + 48 ≤ 2 ^ 64 →
      (ptsTo dst .full authBs ∗ Hauth) ⊢ AuthenticatorOwn block dst .full s.uc.auth)
    (hdec_rec : ∀ dst, dst.toNat + 40 ≤ 2 ^ 64 →
      (ptsTo dst .full decPbBs ∗ HdecPb) ⊢
        ProtoPolyDecoderOwn block dst .full s.receiving_ct2.intoPb)
    (hsret : sretBs =
      leBytes64 0x8000000000000004#64 ++
        (dkBs ++ (ct1Bs ++ (authBs ++ (leBytes64 s.uc.epoch ++ (decPbBs ++ tail))))) := by
      simp only [List.append_assoc]) :
    (ptsTo sret .full sretBs ∗ Hdk ∗ Hct1 ∗ Hauth ∗ HdecPb) ⊢
      V1StatePBOwn block sret .full
        (States.ekSentCt1Received s : States spqrPolyApi (spqrAuthApi F)).into_pb := by
  rw [hsret,
      ptsTo_split_at sret 8 _ _ rfl (by simp [hdk_len, hct1_len, hauth_len, hdec_len, htail_len]),
      ptsTo_split_off sret 8 32 _ _ (by omega) (by simp [hdk_len, hct1_len, hauth_len, hdec_len, htail_len]),
      ptsTo_split_off sret 32 56 _ _ (by omega) (by simp [hct1_len, hauth_len, hdec_len, htail_len]),
      ptsTo_split_off sret 56 104 _ _ (by omega) (by simp [hauth_len, hdec_len, htail_len]),
      ptsTo_split_off sret 104 112 _ _ rfl (by simp [hdec_len, htail_len]),
      ptsTo_split_off sret 112 152 _ _ (by omega) (by simp [hdec_len, htail_len])]
  dsimp only [States.into_pb, EkSentCt1Received.into_pb,
    CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.EkSentCt1Received.into_pb,
    V1StatePBOwn, ChunkedEkSentCt1ReceivedPBOwn, OptUnchunkedEkSentCt1ReceivedPBOwn,
    UnchunkedEkSentCt1ReceivedPBOwn]
  erw [optProtoAuthenticatorOwn_some_intoPb (F := F), optPolyDecoderPBOwn_some_intoPb]
  refine Entails.trans ?_ (sepExists_intro _ tail)
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine Entails.trans ?_ (pure_intro_left ⟨hbnd, htail_len⟩)
  refine Entails.trans ?_
    (sepConj_mono_right _ (sepConj_mono_left _
      (Entails.trans (sepConj_mono_left _ (pure_intro_left (add_bound_le hbnd)))
        (pure_intro_left (add_bound_le hbnd)))))
  have h4 := sepConj_mono (hdk_rec (sret + 8#64) (add_bound_le hbnd))
    (sepConj_mono (hct1_rec (sret + 32#64) (add_bound_le hbnd))
      (sepConj_mono (hauth_rec (sret + 56#64) (add_bound_le hbnd))
        (hdec_rec (sret + 112#64) (add_bound_le hbnd))))
  refine Entails.trans (by sep_frame; exact Entails.rfl) (Entails.trans (sepConj_mono_left _ h4) ?_)
  sep_cancel

theorem pack_pb_noHeaderReceived {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (sret : BitVec 64)
    (s : NoHeaderReceived spqrPolyApi (spqrAuthApi F))
    (sretBs decPbBs authBs tail : List (BitVec 8))
    (HdecPb Hauth : SepProp)
    (hbnd : sret.toNat + 0xe0 ≤ 2 ^ 64)
    (hdec_len : decPbBs.length = 40) (hauth_len : authBs.length = 48)
    (htail_len : tail.length = 120)
    (hdec_rec : ∀ dst, dst.toNat + 40 ≤ 2 ^ 64 →
      (ptsTo dst .full decPbBs ∗ HdecPb) ⊢
        ProtoPolyDecoderOwn block dst .full s.receiving_hdr.intoPb)
    (hauth_rec : ∀ dst, dst.toNat + 48 ≤ 2 ^ 64 →
      (ptsTo dst .full authBs ∗ Hauth) ⊢ AuthenticatorOwn block dst .full s.uc.auth)
    (hsret : sretBs =
      leBytes64 0x8000000000000005#64 ++
        (decPbBs ++ (authBs ++ (leBytes64 s.uc.epoch ++ tail))) := by
      simp only [List.append_assoc]) :
    (ptsTo sret .full sretBs ∗ HdecPb ∗ Hauth) ⊢
      V1StatePBOwn block sret .full
        (States.noHeaderReceived s : States spqrPolyApi (spqrAuthApi F)).into_pb := by
  rw [hsret,
      ptsTo_split_at sret 8 _ _ rfl (by simp [hdec_len, hauth_len, htail_len]),
      ptsTo_split_off sret 8 48 _ _ (by omega) (by simp [hdec_len, hauth_len, htail_len]),
      ptsTo_split_off sret 48 96 _ _ (by omega) (by simp [hauth_len, htail_len]),
      ptsTo_split_off sret 96 104 _ _ rfl (by simp [htail_len])]
  dsimp only [States.into_pb, NoHeaderReceived.into_pb,
    CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.NoHeaderReceived.into_pb,
    V1StatePBOwn, ChunkedNoHeaderReceivedPBOwn, OptUnchunkedNoHeaderReceivedPBOwn,
    UnchunkedNoHeaderReceivedPBOwn]
  erw [optProtoAuthenticatorOwn_some_intoPb (F := F), optPolyDecoderPBOwn_some_intoPb]
  refine Entails.trans ?_ (sepExists_intro _ tail)
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine Entails.trans ?_ (pure_intro_left ⟨hbnd, htail_len⟩)
  refine Entails.trans ?_
    (sepConj_mono_right _ (sepConj_mono_left _
      (Entails.trans (sepConj_mono_right _ (pure_intro_left (add_bound_le hbnd)))
        (pure_intro_left (add_bound_le hbnd)))))
  have h2 := sepConj_mono (hdec_rec (sret + 8#64) (add_bound_le hbnd))
    (hauth_rec (sret + 48#64) (add_bound_le hbnd))
  refine Entails.trans (by sep_frame; exact Entails.rfl) (Entails.trans (sepConj_mono_left _ h2) ?_)
  sep_cancel

theorem pack_pb_headerReceived {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (sret : BitVec 64)
    (s : HeaderReceived spqrPolyApi (spqrAuthApi F))
    (sretBs hdrBs authBs decPbBs tail : List (BitVec 8))
    (Hhdr Hauth HdecPb : SepProp)
    (hbnd : sret.toNat + 0xe0 ≤ 2 ^ 64)
    (hhdr_len : hdrBs.length = 24) (hauth_len : authBs.length = 48)
    (hdec_len : decPbBs.length = 40) (htail_len : tail.length = 96)
    (hhdr_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full hdrBs ∗ Hhdr) ⊢ SpqrByteVecOwn block dst .full s.uc.hdr)
    (hauth_rec : ∀ dst, dst.toNat + 48 ≤ 2 ^ 64 →
      (ptsTo dst .full authBs ∗ Hauth) ⊢ AuthenticatorOwn block dst .full s.uc.auth)
    (hdec_rec : ∀ dst, dst.toNat + 40 ≤ 2 ^ 64 →
      (ptsTo dst .full decPbBs ∗ HdecPb) ⊢
        ProtoPolyDecoderOwn block dst .full s.receiving_ek.intoPb)
    (hsret : sretBs =
      leBytes64 0x8000000000000006#64 ++
        (hdrBs ++ (authBs ++ (leBytes64 s.uc.epoch ++ (decPbBs ++ tail)))) := by
      simp only [List.append_assoc]) :
    (ptsTo sret .full sretBs ∗ Hhdr ∗ Hauth ∗ HdecPb) ⊢
      V1StatePBOwn block sret .full
        (States.headerReceived s : States spqrPolyApi (spqrAuthApi F)).into_pb := by
  rw [hsret,
      ptsTo_split_at sret 8 _ _ rfl (by simp [hhdr_len, hauth_len, hdec_len, htail_len]),
      ptsTo_split_off sret 8 32 _ _ (by omega) (by simp [hhdr_len, hauth_len, hdec_len, htail_len]),
      ptsTo_split_off sret 32 80 _ _ (by omega) (by simp [hauth_len, hdec_len, htail_len]),
      ptsTo_split_off sret 80 88 _ _ rfl (by simp [hdec_len, htail_len]),
      ptsTo_split_off sret 88 128 _ _ (by omega) (by simp [hdec_len, htail_len])]
  dsimp only [States.into_pb, HeaderReceived.into_pb,
    CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.HeaderReceived.into_pb,
    V1StatePBOwn, ChunkedHeaderReceivedPBOwn, OptUnchunkedHeaderReceivedPBOwn,
    UnchunkedHeaderReceivedPBOwn]
  erw [optProtoAuthenticatorOwn_some_intoPb (F := F), optPolyDecoderPBOwn_some_intoPb]
  refine Entails.trans ?_ (sepExists_intro _ tail)
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine Entails.trans ?_ (pure_intro_left ⟨hbnd, htail_len⟩)
  refine Entails.trans ?_
    (sepConj_mono_right _ (sepConj_mono_left _
      (Entails.trans (sepConj_mono_left _ (pure_intro_left (add_bound_le hbnd)))
        (pure_intro_left (add_bound_le hbnd)))))
  have h3 := sepConj_mono (hhdr_rec (sret + 8#64) (add_bound_le hbnd))
    (sepConj_mono (hauth_rec (sret + 32#64) (add_bound_le hbnd))
      (hdec_rec (sret + 88#64) (add_bound_le hbnd)))
  refine Entails.trans (by sep_frame; exact Entails.rfl) (Entails.trans (sepConj_mono_left _ h3) ?_)
  sep_cancel

theorem pack_pb_ct1Sampled {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (sret : BitVec 64)
    (s : Ct1Sampled spqrPolyApi (spqrAuthApi F))
    (sretBs hdrBs esBs ct1Bs authBs encPbBs decPbBs : List (BitVec 8))
    (Hhdr Hes Hct1 Hauth HencPb HdecPb : SepProp)
    (hbnd : sret.toNat + 0xe0 ≤ 2 ^ 64)
    (hhdr_len : hdrBs.length = 24) (hes_len : esBs.length = 24) (hct1_len : ct1Bs.length = 24)
    (hauth_len : authBs.length = 48) (henc_len : encPbBs.length = 56) (hdec_len : decPbBs.length = 40)
    (hhdr_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full hdrBs ∗ Hhdr) ⊢ SpqrByteVecOwn block dst .full s.uc.hdr)
    (hes_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full esBs ∗ Hes) ⊢ SpqrByteVecOwn block dst .full s.uc.es)
    (hct1_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full ct1Bs ∗ Hct1) ⊢ SpqrByteVecOwn block dst .full s.uc.ct1)
    (hauth_rec : ∀ dst, dst.toNat + 48 ≤ 2 ^ 64 →
      (ptsTo dst .full authBs ∗ Hauth) ⊢ AuthenticatorOwn block dst .full s.uc.auth)
    (henc_rec : ∀ dst, dst.toNat + 56 ≤ 2 ^ 64 →
      (ptsTo dst .full encPbBs ∗ HencPb) ⊢
        ProtoPolyEncoderOwn block dst .full s.sending_ct1.intoPb)
    (hdec_rec : ∀ dst, dst.toNat + 40 ≤ 2 ^ 64 →
      (ptsTo dst .full decPbBs ∗ HdecPb) ⊢
        ProtoPolyDecoderOwn block dst .full s.receiving_ek.intoPb)
    (hsret : sretBs =
      hdrBs ++ (esBs ++ (ct1Bs ++ (authBs ++ (leBytes64 s.uc.epoch ++ (encPbBs ++ decPbBs))))) := by
      simp only [List.append_assoc]) :
    (ptsTo sret .full sretBs ∗ Hhdr ∗ Hes ∗ Hct1 ∗ Hauth ∗ HencPb ∗ HdecPb) ⊢
      V1StatePBOwn block sret .full
        (States.ct1Sampled s : States spqrPolyApi (spqrAuthApi F)).into_pb := by
  rw [hsret,
      ptsTo_split_at sret 24 _ _ hhdr_len (by simp [hhdr_len, hes_len, hct1_len, hauth_len, henc_len, hdec_len]),
      ptsTo_split_off sret 24 48 _ _ (by omega) (by simp [hes_len, hct1_len, hauth_len, henc_len, hdec_len]),
      ptsTo_split_off sret 48 72 _ _ (by omega) (by simp [hct1_len, hauth_len, henc_len, hdec_len]),
      ptsTo_split_off sret 72 120 _ _ (by omega) (by simp [hauth_len, henc_len, hdec_len]),
      ptsTo_split_off sret 120 128 _ _ rfl (by simp [henc_len, hdec_len]),
      ptsTo_split_off sret 128 184 _ _ (by omega) (by simp [henc_len, hdec_len])]
  dsimp only [States.into_pb, Ct1Sampled.into_pb,
    CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1Sent.into_pb,
    V1StatePBOwn, ChunkedCt1SampledPBOwn, OptUnchunkedCt1SentPBOwn, UnchunkedCt1SentPBOwn]
  erw [optProtoAuthenticatorOwn_some_intoPb (F := F), optPolyEncoderPBOwn_some_intoPb,
      optPolyDecoderPBOwn_some_intoPb]
  refine Entails.trans ?_
    (Entails.trans (sepConj_mono_left _ (pure_intro_left (by omega))) (pure_intro_left hbnd))
  have h6 := sepConj_mono (hhdr_rec sret (by omega))
    (sepConj_mono (hes_rec (sret + 24#64) (add_bound_le hbnd))
      (sepConj_mono (hct1_rec (sret + 48#64) (add_bound_le hbnd))
        (sepConj_mono (hauth_rec (sret + 72#64) (add_bound_le hbnd))
          (sepConj_mono (henc_rec (sret + 128#64) (add_bound_le hbnd))
            (hdec_rec (sret + 184#64) (add_bound_le hbnd))))))
  refine Entails.trans (by sep_frame; exact Entails.rfl) (Entails.trans (sepConj_mono_left _ h6) ?_)
  sep_cancel

theorem pack_pb_ekReceivedCt1Sampled {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (sret : BitVec 64)
    (s : EkReceivedCt1Sampled spqrPolyApi (spqrAuthApi F))
    (sretBs esBs ekBs ct1Bs authBs encPbBs tail : List (BitVec 8))
    (Hes Hek Hct1 Hauth HencPb : SepProp)
    (hbnd : sret.toNat + 0xe0 ≤ 2 ^ 64)
    (hes_len : esBs.length = 24) (hek_len : ekBs.length = 24) (hct1_len : ct1Bs.length = 24)
    (hauth_len : authBs.length = 48) (henc_len : encPbBs.length = 56)
    (htail_len : tail.length = 32)
    (hes_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full esBs ∗ Hes) ⊢ SpqrByteVecOwn block dst .full s.uc.es)
    (hek_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full ekBs ∗ Hek) ⊢ SpqrByteVecOwn block dst .full s.uc.ek)
    (hct1_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full ct1Bs ∗ Hct1) ⊢ SpqrByteVecOwn block dst .full s.uc.ct1)
    (hauth_rec : ∀ dst, dst.toNat + 48 ≤ 2 ^ 64 →
      (ptsTo dst .full authBs ∗ Hauth) ⊢ AuthenticatorOwn block dst .full s.uc.auth)
    (henc_rec : ∀ dst, dst.toNat + 56 ≤ 2 ^ 64 →
      (ptsTo dst .full encPbBs ∗ HencPb) ⊢
        ProtoPolyEncoderOwn block dst .full s.sending_ct1.intoPb)
    (hsret : sretBs =
      leBytes64 0x8000000000000008#64 ++
        (esBs ++ (ekBs ++ (ct1Bs ++ (authBs ++ (leBytes64 s.uc.epoch ++ (encPbBs ++ tail)))))) := by
      simp only [List.append_assoc]) :
    (ptsTo sret .full sretBs ∗ Hes ∗ Hek ∗ Hct1 ∗ Hauth ∗ HencPb) ⊢
      V1StatePBOwn block sret .full
        (States.ekReceivedCt1Sampled s : States spqrPolyApi (spqrAuthApi F)).into_pb := by
  rw [hsret,
      ptsTo_split_at sret 8 _ _ rfl (by simp [hes_len, hek_len, hct1_len, hauth_len, henc_len, htail_len]),
      ptsTo_split_off sret 8 32 _ _ (by omega) (by simp [hes_len, hek_len, hct1_len, hauth_len, henc_len, htail_len]),
      ptsTo_split_off sret 32 56 _ _ (by omega) (by simp [hek_len, hct1_len, hauth_len, henc_len, htail_len]),
      ptsTo_split_off sret 56 80 _ _ (by omega) (by simp [hct1_len, hauth_len, henc_len, htail_len]),
      ptsTo_split_off sret 80 128 _ _ (by omega) (by simp [hauth_len, henc_len, htail_len]),
      ptsTo_split_off sret 128 136 _ _ rfl (by simp [henc_len, htail_len]),
      ptsTo_split_off sret 136 192 _ _ (by omega) (by simp [henc_len, htail_len])]
  dsimp only [States.into_pb, EkReceivedCt1Sampled.into_pb,
    CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1SentEkReceived.into_pb,
    V1StatePBOwn, ChunkedEkReceivedCt1SampledPBOwn, OptUnchunkedCt1SentEkReceivedPBOwn,
    UnchunkedCt1SentEkReceivedPBOwn]
  erw [optProtoAuthenticatorOwn_some_intoPb (F := F), optPolyEncoderPBOwn_some_intoPb]
  refine Entails.trans ?_ (sepExists_intro _ tail)
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine Entails.trans ?_ (pure_intro_left ⟨hbnd, htail_len⟩)
  refine Entails.trans ?_
    (sepConj_mono_right _ (sepConj_mono_left _
      (Entails.trans (sepConj_mono_left _ (pure_intro_left (add_bound_le hbnd)))
        (pure_intro_left (add_bound_le hbnd)))))
  have h5 := sepConj_mono (hes_rec (sret + 8#64) (add_bound_le hbnd))
    (sepConj_mono (hek_rec (sret + 32#64) (add_bound_le hbnd))
      (sepConj_mono (hct1_rec (sret + 56#64) (add_bound_le hbnd))
        (sepConj_mono (hauth_rec (sret + 80#64) (add_bound_le hbnd))
          (henc_rec (sret + 136#64) (add_bound_le hbnd)))))
  refine Entails.trans (by sep_frame; exact Entails.rfl) (Entails.trans (sepConj_mono_left _ h5) ?_)
  sep_cancel

theorem pack_pb_ct1Acknowledged {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (sret : BitVec 64)
    (s : Ct1Acknowledged spqrPolyApi (spqrAuthApi F))
    (sretBs hdrBs esBs ct1Bs authBs decPbBs tail : List (BitVec 8))
    (Hhdr Hes Hct1 Hauth HdecPb : SepProp)
    (hbnd : sret.toNat + 0xe0 ≤ 2 ^ 64)
    (hhdr_len : hdrBs.length = 24) (hes_len : esBs.length = 24) (hct1_len : ct1Bs.length = 24)
    (hauth_len : authBs.length = 48) (hdec_len : decPbBs.length = 40)
    (htail_len : tail.length = 48)
    (hhdr_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full hdrBs ∗ Hhdr) ⊢ SpqrByteVecOwn block dst .full s.uc.hdr)
    (hes_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full esBs ∗ Hes) ⊢ SpqrByteVecOwn block dst .full s.uc.es)
    (hct1_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full ct1Bs ∗ Hct1) ⊢ SpqrByteVecOwn block dst .full s.uc.ct1)
    (hauth_rec : ∀ dst, dst.toNat + 48 ≤ 2 ^ 64 →
      (ptsTo dst .full authBs ∗ Hauth) ⊢ AuthenticatorOwn block dst .full s.uc.auth)
    (hdec_rec : ∀ dst, dst.toNat + 40 ≤ 2 ^ 64 →
      (ptsTo dst .full decPbBs ∗ HdecPb) ⊢
        ProtoPolyDecoderOwn block dst .full s.receiving_ek.intoPb)
    (hsret : sretBs =
      leBytes64 0x8000000000000009#64 ++
        (hdrBs ++ (esBs ++ (ct1Bs ++ (authBs ++ (leBytes64 s.uc.epoch ++ (decPbBs ++ tail)))))) := by
      simp only [List.append_assoc]) :
    (ptsTo sret .full sretBs ∗ Hhdr ∗ Hes ∗ Hct1 ∗ Hauth ∗ HdecPb) ⊢
      V1StatePBOwn block sret .full
        (States.ct1Acknowledged s : States spqrPolyApi (spqrAuthApi F)).into_pb := by
  rw [hsret,
      ptsTo_split_at sret 8 _ _ rfl (by simp [hhdr_len, hes_len, hct1_len, hauth_len, hdec_len, htail_len]),
      ptsTo_split_off sret 8 32 _ _ (by omega) (by simp [hhdr_len, hes_len, hct1_len, hauth_len, hdec_len, htail_len]),
      ptsTo_split_off sret 32 56 _ _ (by omega) (by simp [hes_len, hct1_len, hauth_len, hdec_len, htail_len]),
      ptsTo_split_off sret 56 80 _ _ (by omega) (by simp [hct1_len, hauth_len, hdec_len, htail_len]),
      ptsTo_split_off sret 80 128 _ _ (by omega) (by simp [hauth_len, hdec_len, htail_len]),
      ptsTo_split_off sret 128 136 _ _ rfl (by simp [hdec_len, htail_len]),
      ptsTo_split_off sret 136 176 _ _ (by omega) (by simp [hdec_len, htail_len])]
  dsimp only [States.into_pb, Ct1Acknowledged.into_pb,
    CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1Sent.into_pb,
    V1StatePBOwn, ChunkedCt1AcknowledgedPBOwn, OptUnchunkedCt1SentPBOwn,
    UnchunkedCt1SentPBOwn]
  erw [optProtoAuthenticatorOwn_some_intoPb (F := F), optPolyDecoderPBOwn_some_intoPb]
  refine Entails.trans ?_ (sepExists_intro _ tail)
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine Entails.trans ?_ (pure_intro_left ⟨hbnd, htail_len⟩)
  refine Entails.trans ?_
    (sepConj_mono_right _ (sepConj_mono_left _
      (Entails.trans (sepConj_mono_left _ (pure_intro_left (add_bound_le hbnd)))
        (pure_intro_left (add_bound_le hbnd)))))
  have h5 := sepConj_mono (hhdr_rec (sret + 8#64) (add_bound_le hbnd))
    (sepConj_mono (hes_rec (sret + 32#64) (add_bound_le hbnd))
      (sepConj_mono (hct1_rec (sret + 56#64) (add_bound_le hbnd))
        (sepConj_mono (hauth_rec (sret + 80#64) (add_bound_le hbnd))
          (hdec_rec (sret + 136#64) (add_bound_le hbnd)))))
  refine Entails.trans (by sep_frame; exact Entails.rfl) (Entails.trans (sepConj_mono_left _ h5) ?_)
  sep_cancel

theorem pack_pb_ct2Sampled {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (sret : BitVec 64)
    (s : Ct2Sampled spqrPolyApi (spqrAuthApi F))
    (sretBs encPbBs authBs tail : List (BitVec 8))
    (HencPb Hauth : SepProp)
    (hbnd : sret.toNat + 0xe0 ≤ 2 ^ 64)
    (henc_len : encPbBs.length = 56) (hauth_len : authBs.length = 48)
    (htail_len : tail.length = 104)
    (henc_rec : ∀ dst, dst.toNat + 56 ≤ 2 ^ 64 →
      (ptsTo dst .full encPbBs ∗ HencPb) ⊢
        ProtoPolyEncoderOwn block dst .full s.sending_ct2.intoPb)
    (hauth_rec : ∀ dst, dst.toNat + 48 ≤ 2 ^ 64 →
      (ptsTo dst .full authBs ∗ Hauth) ⊢ AuthenticatorOwn block dst .full s.uc.auth)
    (hsret : sretBs =
      leBytes64 0x800000000000000a#64 ++
        (encPbBs ++ (authBs ++ (leBytes64 s.uc.epoch ++ tail))) := by
      simp only [List.append_assoc]) :
    (ptsTo sret .full sretBs ∗ HencPb ∗ Hauth) ⊢
      V1StatePBOwn block sret .full
        (States.ct2Sampled s : States spqrPolyApi (spqrAuthApi F)).into_pb := by
  rw [hsret,
      ptsTo_split_at sret 8 _ _ rfl (by simp [henc_len, hauth_len, htail_len]),
      ptsTo_split_off sret 8 64 _ _ (by omega) (by simp [henc_len, hauth_len, htail_len]),
      ptsTo_split_off sret 64 112 _ _ (by omega) (by simp [hauth_len, htail_len]),
      ptsTo_split_off sret 112 120 _ _ rfl (by simp [htail_len])]
  dsimp only [States.into_pb, Ct2Sampled.into_pb,
    CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct2Sent.into_pb,
    V1StatePBOwn, ChunkedCt2SampledPBOwn, OptUnchunkedCt2SentPBOwn, UnchunkedCt2SentPBOwn]
  erw [optProtoAuthenticatorOwn_some_intoPb (F := F), optPolyEncoderPBOwn_some_intoPb]
  refine Entails.trans ?_ (sepExists_intro _ tail)
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine Entails.trans ?_ (pure_intro_left ⟨hbnd, htail_len⟩)
  refine Entails.trans ?_
    (sepConj_mono_right _ (sepConj_mono_left _
      (Entails.trans (sepConj_mono_right _ (pure_intro_left (add_bound_le hbnd)))
        (pure_intro_left (add_bound_le hbnd)))))
  have h2 := sepConj_mono (henc_rec (sret + 8#64) (add_bound_le hbnd))
    (hauth_rec (sret + 64#64) (add_bound_le hbnd))
  refine Entails.trans (by sep_frame; exact Entails.rfl) (Entails.trans (sepConj_mono_left _ h2) ?_)
  sep_cancel

end LibsignalBinary.Proofs.Spqr.StatesIntoPbWordsBase
