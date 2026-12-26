/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 Protobuf Ownership `Relocatable` Instances (`ProtoMergeReloc`)

Proves `Relocatable sz P` for all nested SPQR protobuf ownership predicates (`SpqrNestedByteVecOwn`,
`Polynomial{Decoder,Encoder}PBOwn`, `ProtoAuthenticatorOwn`, `Unchunked*PBOwn`, `Chunked*PBOwn`,
`V1StatePBOwn`, `ChainEpochPBOwn`, `ChainPBOwn`, `VersionNegotiationPBOwn`, and
`PqRatchetStatePBOwn`) plus 8/16-byte SIMD copy splitting for `V1State::merge` and
`spqr::decode_state` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoMergeReloc

open Arm64
open AtomSep (SepProp Dfrac Entails emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  sepConj_assoc sepConj_mono sepExists_intro sepExists_elim
  pure_sepConj_elim_left pure_sepConj_intro_left ptsTo_append length_leBytes64)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator PolynomialEncoder PolynomialDecoder
  ChainParamsPB EpochDirectionPB ChainEpochPB ChainPB VersionNegotiationPB
  V1State PqRatchetState)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecOwn SpqrByteVecSliceOwn
  SpqrNestedByteVecOwn ProtoAuthenticatorOwn ProtoPolyEncoderOwn ProtoPolyDecoderOwn
  EpochDirectionPBOwn OptEpochDirectionPBOwn ChainEpochPBOwn ChainEpochPBSliceOwn
  OptChainParamsPBOwn ChainPBOwn OptChainPBOwn VersionNegotiationPBOwn OptVersionNegotiationPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (nicheMinus2Word nicheMinus3Word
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
  V1StatePBOwn OptPqRatchetInnerPBOwn PqRatchetStatePBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (Relocatable relocatable_ptsTo relocatable_ptsToU64
  relocatable_sepConj relocatable_extra_right relocatable_exists relocatable_spqrByteVecOwn)

/-! ## 1. Combinators for Guarded Bounds, Niche `None`, & Tagged Enum Variants -/

theorem relocatable_ptsToU32 (w : BitVec 32) : Relocatable 4 (fun p => ptsToU32 p .full w) :=
  relocatable_ptsTo (show (leBytes32 w).length = 4 from rfl)

theorem relocatable_ptsToU8 (b : BitVec 8) : Relocatable 1 (fun p => ptsToU8 p .full b) :=
  relocatable_ptsTo (show ([b] : List (BitVec 8)).length = 1 from rfl)

theorem relocatable_bound {sz : Nat} {P : BitVec 64 → SepProp} (hP : Relocatable sz P) :
    Relocatable sz (fun p => ⌜p.toNat + sz ≤ 2 ^ 64⌝ ∗ P p) := by
  intro src hbnd
  apply pure_sepConj_elim_left; intro _
  refine Entails.trans (hP src hbnd) ?_
  apply sepExists_elim; intro bs; apply sepExists_elim; intro H
  apply pure_sepConj_elim_left; rintro ⟨hlen, hmk⟩
  refine Entails.trans ?_ (sepExists_intro _ bs)
  refine Entails.trans ?_ (sepExists_intro _ H)
  exact pure_sepConj_intro_left
    ⟨hlen, fun dst hdst => pure_sepConj_intro_left hdst (hmk dst hdst)⟩ Entails.rfl

theorem relocatable_bound_and {sz : Nat} {Q : Prop} {P : BitVec 64 → SepProp}
    (hP : Q → Relocatable sz P) :
    Relocatable sz (fun p => ⌜p.toNat + sz ≤ 2 ^ 64 ∧ Q⌝ ∗ P p) := by
  intro src hbnd
  apply pure_sepConj_elim_left; rintro ⟨_, hQ⟩
  refine Entails.trans (hP hQ src hbnd) ?_
  apply sepExists_elim; intro bs; apply sepExists_elim; intro H
  apply pure_sepConj_elim_left; rintro ⟨hlen, hmk⟩
  refine Entails.trans ?_ (sepExists_intro _ bs)
  refine Entails.trans ?_ (sepExists_intro _ H)
  exact pure_sepConj_intro_left
    ⟨hlen, fun dst hdst => pure_sepConj_intro_left ⟨hdst, hQ⟩ (hmk dst hdst)⟩ Entails.rfl

theorem relocatable_niche_none (sz tailSz : Nat) (nicheWord : BitVec 64)
    (hsz : 8 + tailSz = sz := by rfl) :
    Relocatable sz (fun p => ∃ₛ tail : List (BitVec 8),
      ⌜p.toNat + sz ≤ 2 ^ 64 ∧ tail.length = tailSz⌝ ∗
      ptsToU64 p .full nicheWord ∗ ptsTo (p + 8#64) .full tail) := by
  subst hsz
  refine relocatable_exists fun tail => relocatable_bound_and fun htail => ?_
  simpa only [show BitVec.ofNat 64 8 = 8#64 from rfl] using
    relocatable_sepConj (relocatable_ptsToU64 nicheWord) (relocatable_ptsTo htail)

theorem relocatable_tagged_tail (sz innerSz tailSz : Nat) (tagWord : BitVec 64)
    {P : BitVec 64 → SepProp} (hP : Relocatable innerSz P)
    (hsz : 8 + (innerSz + tailSz) = sz := by rfl) :
    Relocatable sz (fun p => ∃ₛ tail : List (BitVec 8),
      ⌜p.toNat + sz ≤ 2 ^ 64 ∧ tail.length = tailSz⌝ ∗
      ptsToU64 p .full tagWord ∗ P (p + 8#64) ∗
      ptsTo (p + BitVec.ofNat 64 (8 + innerSz)) .full tail) := by
  subst hsz
  refine relocatable_exists fun tail => relocatable_bound_and fun htail => ?_
  have h1 := relocatable_sepConj hP (relocatable_ptsTo htail)
  have h2 := relocatable_sepConj (relocatable_ptsToU64 tagWord) h1
  have hadd : ∀ p : BitVec 64,
      (p + 8#64) + BitVec.ofNat 64 innerSz = p + BitVec.ofNat 64 (8 + innerSz) := fun p => by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, show BitVec.ofNat 64 8 = 8#64 from rfl]
  simpa only [show BitVec.ofNat 64 8 = 8#64 from rfl, hadd, sepConj_assoc] using h2

private theorem add_bv_eq (p : BitVec 64) (a b c : Nat) (h : a + b = c := by rfl) :
    (p + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = p + BitVec.ofNat 64 c := by
  subst h; rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-! ## 2. Leaf & `Unchunked` Ownership `Relocatable` Instances -/

theorem relocatable_spqrNestedByteVecOwn (block : BitVec 64 → Nat → SepProp)
    (vecs : List (List (BitVec 8))) :
    Relocatable 24 (fun p => SpqrNestedByteVecOwn block p .full vecs) := by
  unfold SpqrNestedByteVecOwn
  refine relocatable_exists fun cap => relocatable_exists fun bufPtr => ?_
  intro src hbnd; apply pure_sepConj_elim_left; rintro ⟨_, hle, hcap63, hnz, hal, hbuf_bnd⟩
  have hrel3 : Relocatable 24 (fun p =>
      (ptsToU64 p .full (BitVec.ofNat 64 cap) ∗
        (ptsToU64 (p + 8#64) .full bufPtr ∗
         ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 vecs.length))) ∗
      (if cap = 0 then emp
       else SpqrByteVecSliceOwn block bufPtr .full vecs ∗
         (if Dfrac.full = .full then
            ptsToUninit (bufPtr + BitVec.ofNat 64 (vecs.length * 24)) ((cap - vecs.length) * 24) ∗
            block bufPtr (cap * 24)
          else emp))) := by
    refine relocatable_extra_right _ ?_
    have h := relocatable_sepConj (relocatable_ptsToU64 (BitVec.ofNat 64 cap))
      (relocatable_sepConj (relocatable_ptsToU64 bufPtr)
        (relocatable_ptsToU64 (BitVec.ofNat 64 vecs.length)))
    have h16 : ∀ p : BitVec 64, (p + 8#64) + 8#64 = p + 16#64 := fun p => add_bv_eq p 8 8 16
    simpa only [show BitVec.ofNat 64 8 = 8#64 from rfl, h16] using h
  refine Entails.trans (by dsimp only; sep_perm) (Entails.trans (hrel3 src hbnd) ?_)
  apply sepExists_elim; intro bs; apply sepExists_elim; intro H
  apply pure_sepConj_elim_left; rintro ⟨hlen, hmk⟩
  refine Entails.trans ?_ (sepExists_intro _ bs)
  refine Entails.trans ?_ (sepExists_intro _ H)
  exact pure_sepConj_intro_left ⟨hlen, fun dst hdst =>
    pure_sepConj_intro_left ⟨hdst, hle, hcap63, hnz, hal, hbuf_bnd⟩
      (Entails.trans (hmk dst hdst) (by dsimp only; sep_perm))⟩ Entails.rfl

theorem relocatable_polyEncoderPBOwn (block : BitVec 64 → Nat → SepProp) (pb : PolynomialEncoder) :
    Relocatable 0x38 (fun p => PolynomialEncoderPBOwn block p .full pb) := by
  unfold PolynomialEncoderPBOwn ProtoPolyEncoderOwn
  let q := CryptoVerification.LibsignalSpqrV1.pbToProtoPolyEncoder pb
  refine relocatable_exists fun pad => relocatable_bound_and fun hpad => ?_
  have h := relocatable_sepConj (relocatable_spqrNestedByteVecOwn block q.pts)
    (relocatable_sepConj (relocatable_spqrNestedByteVecOwn block q.polys)
      (relocatable_sepConj (relocatable_ptsToU32 q.idx) (relocatable_ptsTo hpad)))
  simpa only [show BitVec.ofNat 64 24 = 0x18#64 from rfl,
    show BitVec.ofNat 64 4 = 4#64 from rfl,
    show ∀ p : BitVec 64, (p + 0x18#64) + 0x18#64 = p + 0x30#64 from fun p => add_bv_eq p 24 24 48,
    show ∀ p : BitVec 64, (p + 0x30#64) + 4#64 = p + 0x34#64 from fun p => add_bv_eq p 48 4 52,
    sepConj_assoc] using h

theorem relocatable_optPolyEncoderPBOwn (block : BitVec 64 → Nat → SepProp)
    (opt : Option PolynomialEncoder) :
    Relocatable 0x38 (fun p => OptPolyEncoderPBOwn block p .full opt) := by
  cases opt with
  | none => exact relocatable_niche_none 0x38 48 vecNoneNicheWord
  | some pb => exact relocatable_polyEncoderPBOwn block pb

theorem relocatable_polyDecoderPBOwn (block : BitVec 64 → Nat → SepProp) (pb : PolynomialDecoder) :
    Relocatable 0x28 (fun p => PolynomialDecoderPBOwn block p .full pb) := by
  unfold PolynomialDecoderPBOwn ProtoPolyDecoderOwn
  let q := CryptoVerification.LibsignalSpqrV1.pbToProtoPolyDecoder pb
  refine relocatable_exists fun pad => relocatable_bound_and fun hpad => ?_
  have h := relocatable_sepConj (relocatable_spqrNestedByteVecOwn block q.pts)
    (relocatable_sepConj (relocatable_ptsToU32 q.ptsNeeded)
      (relocatable_sepConj (relocatable_ptsToU32 q.polys)
        (relocatable_sepConj (relocatable_ptsToU8 (if q.isComplete then 1#8 else 0#8))
          (relocatable_ptsTo hpad))))
  simpa only [show BitVec.ofNat 64 24 = 0x18#64 from rfl,
    show BitVec.ofNat 64 4 = 4#64 from rfl, show BitVec.ofNat 64 1 = 1#64 from rfl,
    show ∀ p : BitVec 64, (p + 0x18#64) + 4#64 = p + 0x1c#64 from fun p => add_bv_eq p 24 4 28,
    show ∀ p : BitVec 64, (p + 0x1c#64) + 4#64 = p + 0x20#64 from fun p => add_bv_eq p 28 4 32,
    show ∀ p : BitVec 64, (p + 0x20#64) + 1#64 = p + 0x21#64 from fun p => add_bv_eq p 32 1 33,
    sepConj_assoc] using h

theorem relocatable_optPolyDecoderPBOwn (block : BitVec 64 → Nat → SepProp)
    (opt : Option PolynomialDecoder) :
    Relocatable 0x28 (fun p => OptPolyDecoderPBOwn block p .full opt) := by
  cases opt with
  | none => exact relocatable_niche_none 0x28 32 vecNoneNicheWord
  | some pb => exact relocatable_polyDecoderPBOwn block pb

theorem relocatable_protoAuthenticatorOwn (block : BitVec 64 → Nat → SepProp)
    (pb : ProtoAuthenticator) :
    Relocatable 0x30 (fun p => ProtoAuthenticatorOwn block p .full pb) := by
  unfold ProtoAuthenticatorOwn
  refine relocatable_bound ?_
  simpa only [show BitVec.ofNat 64 24 = 24#64 from rfl] using
    relocatable_sepConj (relocatable_spqrByteVecOwn block pb.rootKey)
      (relocatable_spqrByteVecOwn block pb.macKey)

theorem relocatable_optProtoAuthenticatorOwn (block : BitVec 64 → Nat → SepProp)
    (opt : Option ProtoAuthenticator) :
    Relocatable 0x30 (fun p => OptProtoAuthenticatorOwn block p .full opt) := by
  cases opt with
  | none => exact relocatable_niche_none 0x30 40 vecNoneNicheWord
  | some a => exact relocatable_protoAuthenticatorOwn block a

theorem relocatable_optUnchunkedKeysUnsampled (block : BitVec 64 → Nat → SepProp)
    (opt : Option V1State.Unchunked.KeysUnsampled) :
    Relocatable 0x38 (fun p => OptUnchunkedKeysUnsampledPBOwn block p .full opt) := by
  cases opt with
  | none => exact relocatable_niche_none 0x38 48 nicheMinus2Word
  | some u =>
    unfold OptUnchunkedKeysUnsampledPBOwn UnchunkedKeysUnsampledPBOwn
    refine relocatable_bound ?_
    simpa only [show BitVec.ofNat 64 0x30 = 0x30#64 from rfl] using
      relocatable_sepConj (relocatable_optProtoAuthenticatorOwn block u.auth)
        (relocatable_ptsToU64 u.epoch)

theorem relocatable_optUnchunkedHeaderSent (block : BitVec 64 → Nat → SepProp)
    (opt : Option V1State.Unchunked.HeaderSent) :
    Relocatable 0x68 (fun p => OptUnchunkedHeaderSentPBOwn block p .full opt) := by
  cases opt with
  | none => exact relocatable_niche_none 0x68 96 vecNoneNicheWord
  | some u =>
    unfold OptUnchunkedHeaderSentPBOwn UnchunkedHeaderSentPBOwn
    refine relocatable_bound ?_
    have h := relocatable_sepConj (relocatable_spqrByteVecOwn block u.ek)
      (relocatable_sepConj (relocatable_spqrByteVecOwn block u.dk)
        (relocatable_sepConj (relocatable_optProtoAuthenticatorOwn block u.auth)
          (relocatable_ptsToU64 u.epoch)))
    simpa only [show BitVec.ofNat 64 24 = 0x18#64 from rfl,
      show BitVec.ofNat 64 0x30 = 0x30#64 from rfl,
      show ∀ p : BitVec 64, (p + 0x18#64) + 0x18#64 = p + 0x30#64 from fun p => add_bv_eq p 24 24 48,
      show ∀ p : BitVec 64, (p + 0x30#64) + 0x30#64 = p + 0x60#64 from fun p => add_bv_eq p 48 48 96,
      sepConj_assoc] using h

theorem relocatable_optUnchunkedEkSent (block : BitVec 64 → Nat → SepProp)
    (opt : Option V1State.Unchunked.EkSent) :
    Relocatable 0x50 (fun p => OptUnchunkedEkSentPBOwn block p .full opt) := by
  cases opt with
  | none => exact relocatable_niche_none 0x50 72 vecNoneNicheWord
  | some u =>
    unfold OptUnchunkedEkSentPBOwn UnchunkedEkSentPBOwn
    refine relocatable_bound ?_
    have h := relocatable_sepConj (relocatable_spqrByteVecOwn block u.dk)
      (relocatable_sepConj (relocatable_optProtoAuthenticatorOwn block u.auth)
        (relocatable_ptsToU64 u.epoch))
    simpa only [show BitVec.ofNat 64 24 = 0x18#64 from rfl,
      show BitVec.ofNat 64 0x30 = 0x30#64 from rfl,
      show ∀ p : BitVec 64, (p + 0x18#64) + 0x30#64 = p + 0x48#64 from fun p => add_bv_eq p 24 48 72,
      sepConj_assoc] using h

theorem relocatable_optUnchunkedEkSentCt1Received (block : BitVec 64 → Nat → SepProp)
    (opt : Option V1State.Unchunked.EkSentCt1Received) :
    Relocatable 0x68 (fun p => OptUnchunkedEkSentCt1ReceivedPBOwn block p .full opt) := by
  cases opt with
  | none => exact relocatable_niche_none 0x68 96 vecNoneNicheWord
  | some u =>
    unfold OptUnchunkedEkSentCt1ReceivedPBOwn UnchunkedEkSentCt1ReceivedPBOwn
    refine relocatable_bound ?_
    have h := relocatable_sepConj (relocatable_spqrByteVecOwn block u.dk)
      (relocatable_sepConj (relocatable_spqrByteVecOwn block u.ct1)
        (relocatable_sepConj (relocatable_optProtoAuthenticatorOwn block u.auth)
          (relocatable_ptsToU64 u.epoch)))
    simpa only [show BitVec.ofNat 64 24 = 0x18#64 from rfl,
      show BitVec.ofNat 64 0x30 = 0x30#64 from rfl,
      show ∀ p : BitVec 64, (p + 0x18#64) + 0x18#64 = p + 0x30#64 from fun p => add_bv_eq p 24 24 48,
      show ∀ p : BitVec 64, (p + 0x30#64) + 0x30#64 = p + 0x60#64 from fun p => add_bv_eq p 48 48 96,
      sepConj_assoc] using h

theorem relocatable_optUnchunkedNoHeaderReceived (block : BitVec 64 → Nat → SepProp)
    (opt : Option V1State.Unchunked.NoHeaderReceived) :
    Relocatable 0x38 (fun p => OptUnchunkedNoHeaderReceivedPBOwn block p .full opt) := by
  cases opt with
  | none => exact relocatable_niche_none 0x38 48 nicheMinus2Word
  | some u =>
    unfold OptUnchunkedNoHeaderReceivedPBOwn UnchunkedNoHeaderReceivedPBOwn
    refine relocatable_bound ?_
    simpa only [show BitVec.ofNat 64 0x30 = 0x30#64 from rfl] using
      relocatable_sepConj (relocatable_optProtoAuthenticatorOwn block u.auth)
        (relocatable_ptsToU64 u.epoch)

theorem relocatable_optUnchunkedHeaderReceived (block : BitVec 64 → Nat → SepProp)
    (opt : Option V1State.Unchunked.HeaderReceived) :
    Relocatable 0x50 (fun p => OptUnchunkedHeaderReceivedPBOwn block p .full opt) := by
  cases opt with
  | none => exact relocatable_niche_none 0x50 72 vecNoneNicheWord
  | some u =>
    unfold OptUnchunkedHeaderReceivedPBOwn UnchunkedHeaderReceivedPBOwn
    refine relocatable_bound ?_
    have h := relocatable_sepConj (relocatable_spqrByteVecOwn block u.hdr)
      (relocatable_sepConj (relocatable_optProtoAuthenticatorOwn block u.auth)
        (relocatable_ptsToU64 u.epoch))
    simpa only [show BitVec.ofNat 64 24 = 0x18#64 from rfl,
      show BitVec.ofNat 64 0x30 = 0x30#64 from rfl,
      show ∀ p : BitVec 64, (p + 0x18#64) + 0x30#64 = p + 0x48#64 from fun p => add_bv_eq p 24 48 72,
      sepConj_assoc] using h

theorem relocatable_optUnchunkedCt1Sent (block : BitVec 64 → Nat → SepProp)
    (opt : Option V1State.Unchunked.Ct1Sent) :
    Relocatable 0x80 (fun p => OptUnchunkedCt1SentPBOwn block p .full opt) := by
  cases opt with
  | none => exact relocatable_niche_none 0x80 120 vecNoneNicheWord
  | some u =>
    unfold OptUnchunkedCt1SentPBOwn UnchunkedCt1SentPBOwn
    refine relocatable_bound ?_
    have h := relocatable_sepConj (relocatable_spqrByteVecOwn block u.hdr)
      (relocatable_sepConj (relocatable_spqrByteVecOwn block u.es)
        (relocatable_sepConj (relocatable_spqrByteVecOwn block u.ct1)
          (relocatable_sepConj (relocatable_optProtoAuthenticatorOwn block u.auth)
            (relocatable_ptsToU64 u.epoch))))
    simpa only [show BitVec.ofNat 64 24 = 0x18#64 from rfl,
      show BitVec.ofNat 64 0x30 = 0x30#64 from rfl,
      show ∀ p : BitVec 64, (p + 0x18#64) + 0x18#64 = p + 0x30#64 from fun p => add_bv_eq p 24 24 48,
      show ∀ p : BitVec 64, (p + 0x30#64) + 0x18#64 = p + 0x48#64 from fun p => add_bv_eq p 48 24 72,
      show ∀ p : BitVec 64, (p + 0x48#64) + 0x30#64 = p + 0x78#64 from fun p => add_bv_eq p 72 48 120,
      sepConj_assoc] using h

theorem relocatable_optUnchunkedCt1SentEkReceived (block : BitVec 64 → Nat → SepProp)
    (opt : Option V1State.Unchunked.Ct1SentEkReceived) :
    Relocatable 0x80 (fun p => OptUnchunkedCt1SentEkReceivedPBOwn block p .full opt) := by
  cases opt with
  | none => exact relocatable_niche_none 0x80 120 vecNoneNicheWord
  | some u =>
    unfold OptUnchunkedCt1SentEkReceivedPBOwn UnchunkedCt1SentEkReceivedPBOwn
    refine relocatable_bound ?_
    have h := relocatable_sepConj (relocatable_spqrByteVecOwn block u.es)
      (relocatable_sepConj (relocatable_spqrByteVecOwn block u.ek)
        (relocatable_sepConj (relocatable_spqrByteVecOwn block u.ct1)
          (relocatable_sepConj (relocatable_optProtoAuthenticatorOwn block u.auth)
            (relocatable_ptsToU64 u.epoch))))
    simpa only [show BitVec.ofNat 64 24 = 0x18#64 from rfl,
      show BitVec.ofNat 64 0x30 = 0x30#64 from rfl,
      show ∀ p : BitVec 64, (p + 0x18#64) + 0x18#64 = p + 0x30#64 from fun p => add_bv_eq p 24 24 48,
      show ∀ p : BitVec 64, (p + 0x30#64) + 0x18#64 = p + 0x48#64 from fun p => add_bv_eq p 48 24 72,
      show ∀ p : BitVec 64, (p + 0x48#64) + 0x30#64 = p + 0x78#64 from fun p => add_bv_eq p 72 48 120,
      sepConj_assoc] using h

theorem relocatable_optUnchunkedCt2Sent (block : BitVec 64 → Nat → SepProp)
    (opt : Option V1State.Unchunked.Ct2Sent) :
    Relocatable 0x38 (fun p => OptUnchunkedCt2SentPBOwn block p .full opt) := by
  cases opt with
  | none => exact relocatable_niche_none 0x38 48 nicheMinus2Word
  | some u =>
    unfold OptUnchunkedCt2SentPBOwn UnchunkedCt2SentPBOwn
    refine relocatable_bound ?_
    simpa only [show BitVec.ofNat 64 0x30 = 0x30#64 from rfl] using
      relocatable_sepConj (relocatable_optProtoAuthenticatorOwn block u.auth)
        (relocatable_ptsToU64 u.epoch)

/-! ## 3. `Chunked*`, `V1StatePBOwn`, `Chain*`, & `PqRatchetStatePBOwn` `Relocatable` Instances -/

theorem relocatable_chunkedKeysUnsampled (block : BitVec 64 → Nat → SepProp)
    (v : V1State.Chunked.KeysUnsampled) :
    Relocatable 0x38 (fun p => ChunkedKeysUnsampledPBOwn block p .full v) :=
  relocatable_optUnchunkedKeysUnsampled block v.uc

theorem relocatable_chunkedKeysSampled (block : BitVec 64 → Nat → SepProp)
    (v : V1State.Chunked.KeysSampled) :
    Relocatable 0xa0 (fun p => ChunkedKeysSampledPBOwn block p .full v) := by
  unfold ChunkedKeysSampledPBOwn
  refine relocatable_bound ?_
  simpa only [show BitVec.ofNat 64 0x68 = 0x68#64 from rfl] using
    relocatable_sepConj (relocatable_optUnchunkedHeaderSent block v.uc)
      (relocatable_optPolyEncoderPBOwn block v.sendingHdr)

theorem relocatable_chunkedHeaderSent (block : BitVec 64 → Nat → SepProp)
    (v : V1State.Chunked.HeaderSent) :
    Relocatable 0xb0 (fun p => ChunkedHeaderSentPBOwn block p .full v) := by
  unfold ChunkedHeaderSentPBOwn
  refine relocatable_bound ?_
  have h := relocatable_sepConj (relocatable_optUnchunkedEkSent block v.uc)
    (relocatable_sepConj (relocatable_optPolyEncoderPBOwn block v.sendingEk)
      (relocatable_optPolyDecoderPBOwn block v.receivingCt1))
  simpa only [show BitVec.ofNat 64 0x50 = 0x50#64 from rfl,
    show BitVec.ofNat 64 0x38 = 0x38#64 from rfl,
    show ∀ p : BitVec 64, (p + 0x50#64) + 0x38#64 = p + 0x88#64 from fun p => add_bv_eq p 80 56 136,
    sepConj_assoc] using h

theorem relocatable_chunkedCt1Received (block : BitVec 64 → Nat → SepProp)
    (v : V1State.Chunked.Ct1Received) :
    Relocatable 0xa0 (fun p => ChunkedCt1ReceivedPBOwn block p .full v) := by
  unfold ChunkedCt1ReceivedPBOwn
  refine relocatable_bound ?_
  simpa only [show BitVec.ofNat 64 0x68 = 0x68#64 from rfl] using
    relocatable_sepConj (relocatable_optUnchunkedEkSentCt1Received block v.uc)
      (relocatable_optPolyEncoderPBOwn block v.sendingEk)

theorem relocatable_chunkedEkSentCt1Received (block : BitVec 64 → Nat → SepProp)
    (v : V1State.Chunked.EkSentCt1Received) :
    Relocatable 0x90 (fun p => ChunkedEkSentCt1ReceivedPBOwn block p .full v) := by
  unfold ChunkedEkSentCt1ReceivedPBOwn
  refine relocatable_bound ?_
  simpa only [show BitVec.ofNat 64 0x68 = 0x68#64 from rfl] using
    relocatable_sepConj (relocatable_optUnchunkedEkSentCt1Received block v.uc)
      (relocatable_optPolyDecoderPBOwn block v.receivingCt2)

theorem relocatable_chunkedNoHeaderReceived (block : BitVec 64 → Nat → SepProp)
    (v : V1State.Chunked.NoHeaderReceived) :
    Relocatable 0x60 (fun p => ChunkedNoHeaderReceivedPBOwn block p .full v) := by
  unfold ChunkedNoHeaderReceivedPBOwn
  refine relocatable_bound ?_
  simpa only [show BitVec.ofNat 64 0x28 = 0x28#64 from rfl] using
    relocatable_sepConj (relocatable_optPolyDecoderPBOwn block v.receivingHdr)
      (relocatable_optUnchunkedNoHeaderReceived block v.uc)

theorem relocatable_chunkedHeaderReceived (block : BitVec 64 → Nat → SepProp)
    (v : V1State.Chunked.HeaderReceived) :
    Relocatable 0x78 (fun p => ChunkedHeaderReceivedPBOwn block p .full v) := by
  unfold ChunkedHeaderReceivedPBOwn
  refine relocatable_bound ?_
  simpa only [show BitVec.ofNat 64 0x50 = 0x50#64 from rfl] using
    relocatable_sepConj (relocatable_optUnchunkedHeaderReceived block v.uc)
      (relocatable_optPolyDecoderPBOwn block v.receivingEk)

theorem relocatable_chunkedCt1Sampled (block : BitVec 64 → Nat → SepProp)
    (v : V1State.Chunked.Ct1Sampled) :
    Relocatable 0xe0 (fun p => ChunkedCt1SampledPBOwn block p .full v) := by
  unfold ChunkedCt1SampledPBOwn
  refine relocatable_bound ?_
  have h := relocatable_sepConj (relocatable_optUnchunkedCt1Sent block v.uc)
    (relocatable_sepConj (relocatable_optPolyEncoderPBOwn block v.sendingCt1)
      (relocatable_optPolyDecoderPBOwn block v.receivingEk))
  simpa only [show BitVec.ofNat 64 0x80 = 0x80#64 from rfl,
    show BitVec.ofNat 64 0x38 = 0x38#64 from rfl,
    show ∀ p : BitVec 64, (p + 0x80#64) + 0x38#64 = p + 0xb8#64 from fun p => add_bv_eq p 128 56 184,
    sepConj_assoc] using h

theorem relocatable_chunkedEkReceivedCt1Sampled (block : BitVec 64 → Nat → SepProp)
    (v : V1State.Chunked.EkReceivedCt1Sampled) :
    Relocatable 0xb8 (fun p => ChunkedEkReceivedCt1SampledPBOwn block p .full v) := by
  unfold ChunkedEkReceivedCt1SampledPBOwn
  refine relocatable_bound ?_
  simpa only [show BitVec.ofNat 64 0x80 = 0x80#64 from rfl] using
    relocatable_sepConj (relocatable_optUnchunkedCt1SentEkReceived block v.uc)
      (relocatable_optPolyEncoderPBOwn block v.sendingCt1)

theorem relocatable_chunkedCt1Acknowledged (block : BitVec 64 → Nat → SepProp)
    (v : V1State.Chunked.Ct1Acknowledged) :
    Relocatable 0xa8 (fun p => ChunkedCt1AcknowledgedPBOwn block p .full v) := by
  unfold ChunkedCt1AcknowledgedPBOwn
  refine relocatable_bound ?_
  simpa only [show BitVec.ofNat 64 0x80 = 0x80#64 from rfl] using
    relocatable_sepConj (relocatable_optUnchunkedCt1Sent block v.uc)
      (relocatable_optPolyDecoderPBOwn block v.receivingEk)

theorem relocatable_chunkedCt2Sampled (block : BitVec 64 → Nat → SepProp)
    (v : V1State.Chunked.Ct2Sampled) :
    Relocatable 0x70 (fun p => ChunkedCt2SampledPBOwn block p .full v) := by
  unfold ChunkedCt2SampledPBOwn
  refine relocatable_bound ?_
  simpa only [show BitVec.ofNat 64 0x38 = 0x38#64 from rfl] using
    relocatable_sepConj (relocatable_optPolyEncoderPBOwn block v.sendingCt2)
      (relocatable_optUnchunkedCt2Sent block v.uc)

theorem relocatable_v1StatePBOwn (block : BitVec 64 → Nat → SepProp) (pb : V1State) :
    Relocatable 0xe0 (fun p => V1StatePBOwn block p .full pb) := by
  unfold V1StatePBOwn
  rcases pb.innerState with _ | inner
  · exact relocatable_niche_none 0xe0 216 nicheMinus2Word
  · cases inner with
    | keysUnsampled v =>
      exact relocatable_tagged_tail 0xe0 0x38 160 0x8000000000000000#64
        (relocatable_chunkedKeysUnsampled block v)
    | keysSampled v =>
      exact relocatable_tagged_tail 0xe0 0xa0 56 0x8000000000000001#64
        (relocatable_chunkedKeysSampled block v)
    | headerSent v =>
      exact relocatable_tagged_tail 0xe0 0xb0 40 0x8000000000000002#64
        (relocatable_chunkedHeaderSent block v)
    | ct1Received v =>
      exact relocatable_tagged_tail 0xe0 0xa0 56 0x8000000000000003#64
        (relocatable_chunkedCt1Received block v)
    | ekSentCt1Received v =>
      exact relocatable_tagged_tail 0xe0 0x90 72 0x8000000000000004#64
        (relocatable_chunkedEkSentCt1Received block v)
    | noHeaderReceived v =>
      exact relocatable_tagged_tail 0xe0 0x60 120 0x8000000000000005#64
        (relocatable_chunkedNoHeaderReceived block v)
    | headerReceived v =>
      exact relocatable_tagged_tail 0xe0 0x78 96 0x8000000000000006#64
        (relocatable_chunkedHeaderReceived block v)
    | ct1Sampled v =>
      exact relocatable_chunkedCt1Sampled block v
    | ekReceivedCt1Sampled v =>
      exact relocatable_tagged_tail 0xe0 0xb8 32 0x8000000000000008#64
        (relocatable_chunkedEkReceivedCt1Sampled block v)
    | ct1Acknowledged v =>
      exact relocatable_tagged_tail 0xe0 0xa8 48 0x8000000000000009#64
        (relocatable_chunkedCt1Acknowledged block v)
    | ct2Sampled v =>
      exact relocatable_tagged_tail 0xe0 0x70 104 0x800000000000000a#64
        (relocatable_chunkedCt2Sampled block v)

theorem relocatable_optPqRatchetInner (block : BitVec 64 → Nat → SepProp)
    (opt : Option PqRatchetState.Inner) :
    Relocatable 0xe0 (fun p => OptPqRatchetInnerPBOwn block p .full opt) := by
  cases opt with
  | none => exact relocatable_niche_none 0xe0 216 nicheMinus3Word
  | some inner =>
    cases inner with
    | v1 v => exact relocatable_v1StatePBOwn block v

theorem relocatable_optEpochDirectionPBOwn (block : BitVec 64 → Nat → SepProp)
    (opt : Option EpochDirectionPB) :
    Relocatable 0x38 (fun p => OptEpochDirectionPBOwn block p .full opt) := by
  cases opt with
  | none => exact relocatable_niche_none 0x38 48 vecNoneNicheWord
  | some pb =>
    unfold OptEpochDirectionPBOwn EpochDirectionPBOwn
    refine relocatable_exists fun pad => relocatable_bound_and fun hpad => ?_
    have h := relocatable_sepConj (relocatable_spqrByteVecOwn block pb.next)
      (relocatable_sepConj (relocatable_spqrByteVecOwn block pb.prev)
        (relocatable_sepConj (relocatable_ptsToU32 pb.ctr) (relocatable_ptsTo hpad)))
    simpa only [show BitVec.ofNat 64 24 = 0x18#64 from rfl,
      show BitVec.ofNat 64 4 = 4#64 from rfl,
      show ∀ p : BitVec 64, (p + 0x18#64) + 0x18#64 = p + 0x30#64 from fun p => add_bv_eq p 24 24 48,
      show ∀ p : BitVec 64, (p + 0x30#64) + 4#64 = p + 0x34#64 from fun p => add_bv_eq p 48 4 52,
      sepConj_assoc] using h

theorem relocatable_chainEpochPBOwn (block : BitVec 64 → Nat → SepProp) (ep : ChainEpochPB) :
    Relocatable 0x70 (fun p => ChainEpochPBOwn block p .full ep) := by
  unfold ChainEpochPBOwn
  refine relocatable_bound ?_
  simpa only [show BitVec.ofNat 64 0x38 = 0x38#64 from rfl] using
    relocatable_sepConj (relocatable_optEpochDirectionPBOwn block ep.send)
      (relocatable_optEpochDirectionPBOwn block ep.recv)

theorem relocatable_optChainParamsPBOwn (opt : Option ChainParamsPB) :
    Relocatable 12 (fun p => OptChainParamsPBOwn p .full opt) := by
  cases opt with
  | none =>
    unfold OptChainParamsPBOwn
    refine relocatable_exists fun tail => relocatable_bound_and fun htail => ?_
    simpa only [show BitVec.ofNat 64 4 = 4#64 from rfl] using
      relocatable_sepConj (relocatable_ptsToU32 0#32) (relocatable_ptsTo htail)
  | some cp =>
    unfold OptChainParamsPBOwn
    refine relocatable_bound ?_
    have h := relocatable_sepConj (relocatable_ptsToU32 1#32)
      (relocatable_sepConj (relocatable_ptsToU32 cp.maxJump) (relocatable_ptsToU32 cp.maxOooKeys))
    simpa only [show BitVec.ofNat 64 4 = 4#64 from rfl,
      show ∀ p : BitVec 64, (p + 4#64) + 4#64 = p + 8#64 from fun p => add_bv_eq p 4 4 8,
      sepConj_assoc] using h

theorem relocatable_optVersionNegotiationPBOwn (block : BitVec 64 → Nat → SepProp)
    (opt : Option VersionNegotiationPB) :
    Relocatable 0x30 (fun p => OptVersionNegotiationPBOwn block p .full opt) := by
  cases opt with
  | none => exact relocatable_niche_none 0x30 40 vecNoneNicheWord
  | some vn =>
    unfold OptVersionNegotiationPBOwn VersionNegotiationPBOwn
    refine relocatable_exists fun pad => relocatable_bound_and fun hpad => ?_
    have h := relocatable_sepConj (relocatable_spqrByteVecOwn block vn.authKey)
      (relocatable_sepConj (relocatable_optChainParamsPBOwn vn.chainParams)
        (relocatable_sepConj (relocatable_ptsToU32 vn.direction)
          (relocatable_sepConj (relocatable_ptsToU32 vn.minVersion) (relocatable_ptsTo hpad))))
    simpa only [show BitVec.ofNat 64 24 = 0x18#64 from rfl,
      show BitVec.ofNat 64 12 = 12#64 from rfl, show BitVec.ofNat 64 4 = 4#64 from rfl,
      show ∀ p : BitVec 64, (p + 0x18#64) + 12#64 = p + 0x24#64 from fun p => add_bv_eq p 24 12 36,
      show ∀ p : BitVec 64, (p + 0x24#64) + 4#64 = p + 0x28#64 from fun p => add_bv_eq p 36 4 40,
      show ∀ p : BitVec 64, (p + 0x28#64) + 4#64 = p + 0x2c#64 from fun p => add_bv_eq p 40 4 44,
      sepConj_assoc] using h

theorem relocatable_optChainPBOwn (block : BitVec 64 → Nat → SepProp) (opt : Option ChainPB) :
    Relocatable 0x50 (fun p => OptChainPBOwn block p .full opt) := by
  cases opt with
  | none => exact relocatable_niche_none 0x50 72 vecNoneNicheWord
  | some pb =>
    unfold OptChainPBOwn ChainPBOwn
    refine relocatable_exists fun cap => relocatable_exists fun bufPtr => ?_
    intro src hbnd; apply pure_sepConj_elim_left; rintro ⟨_, hle, hcap63, hnz, hal, hbuf_bnd⟩
    have hhdr : Relocatable 0x50 (fun p =>
        (ptsToU64 p .full (BitVec.ofNat 64 cap) ∗
         ptsToU64 (p + 8#64) .full bufPtr ∗
         ptsToU64 (p + 0x10#64) .full (BitVec.ofNat 64 pb.links.length) ∗
         SpqrByteVecOwn block (p + 0x18#64) .full pb.nextRoot ∗
         ptsToU64 (p + 0x30#64) .full pb.currentEpoch ∗
         ptsToU64 (p + 0x38#64) .full pb.sendEpoch ∗
         OptChainParamsPBOwn (p + 0x40#64) .full pb.params ∗
         ptsToU32 (p + 0x4c#64) .full pb.direction) ∗
        (if cap = 0 then emp
         else ChainEpochPBSliceOwn block bufPtr .full pb.links ∗
           (if Dfrac.full = .full then
              ptsToUninit (bufPtr + BitVec.ofNat 64 (pb.links.length * 112))
                ((cap - pb.links.length) * 112) ∗ block bufPtr (cap * 112)
            else emp))) := by
      refine relocatable_extra_right _ ?_
      have h := relocatable_sepConj (relocatable_ptsToU64 (BitVec.ofNat 64 cap))
        (relocatable_sepConj (relocatable_ptsToU64 bufPtr)
          (relocatable_sepConj (relocatable_ptsToU64 (BitVec.ofNat 64 pb.links.length))
            (relocatable_sepConj (relocatable_spqrByteVecOwn block pb.nextRoot)
              (relocatable_sepConj (relocatable_ptsToU64 pb.currentEpoch)
                (relocatable_sepConj (relocatable_ptsToU64 pb.sendEpoch)
                  (relocatable_sepConj (relocatable_optChainParamsPBOwn pb.params)
                    (relocatable_ptsToU32 pb.direction)))))))
      simpa only [show BitVec.ofNat 64 8 = 8#64 from rfl,
        show BitVec.ofNat 64 24 = 0x18#64 from rfl, show BitVec.ofNat 64 12 = 12#64 from rfl,
        show ∀ p : BitVec 64, (p + 8#64) + 8#64 = p + 0x10#64 from fun p => add_bv_eq p 8 8 16,
        show ∀ p : BitVec 64, (p + 0x10#64) + 8#64 = p + 0x18#64 from fun p => add_bv_eq p 16 8 24,
        show ∀ p : BitVec 64, (p + 0x18#64) + 0x18#64 = p + 0x30#64 from fun p => add_bv_eq p 24 24 48,
        show ∀ p : BitVec 64, (p + 0x30#64) + 8#64 = p + 0x38#64 from fun p => add_bv_eq p 48 8 56,
        show ∀ p : BitVec 64, (p + 0x38#64) + 8#64 = p + 0x40#64 from fun p => add_bv_eq p 56 8 64,
        show ∀ p : BitVec 64, (p + 0x40#64) + 12#64 = p + 0x4c#64 from fun p => add_bv_eq p 64 12 76,
        sepConj_assoc] using h
    refine Entails.trans (by dsimp only; sep_perm) (Entails.trans (hhdr src hbnd) ?_)
    apply sepExists_elim; intro bs; apply sepExists_elim; intro H
    apply pure_sepConj_elim_left; rintro ⟨hlen, hmk⟩
    refine Entails.trans ?_ (sepExists_intro _ bs)
    refine Entails.trans ?_ (sepExists_intro _ H)
    exact pure_sepConj_intro_left ⟨hlen, fun dst hdst =>
      pure_sepConj_intro_left ⟨hdst, hle, hcap63, hnz, hal, hbuf_bnd⟩
        (Entails.trans (hmk dst hdst) (by dsimp only; sep_perm))⟩ Entails.rfl

theorem relocatable_pqRatchetStatePBOwn (block : BitVec 64 → Nat → SepProp) (st : PqRatchetState) :
    Relocatable 0x160 (fun p => PqRatchetStatePBOwn block p .full st) := by
  unfold PqRatchetStatePBOwn
  refine relocatable_bound ?_
  have h := relocatable_sepConj (relocatable_optVersionNegotiationPBOwn block st.versionNegotiation)
    (relocatable_sepConj (relocatable_optChainPBOwn block st.chain)
      (relocatable_optPqRatchetInner block st.inner))
  simpa only [show BitVec.ofNat 64 0x30 = 0x30#64 from rfl,
    show BitVec.ofNat 64 0x50 = 0x50#64 from rfl,
    show ∀ p : BitVec 64, (p + 0x30#64) + 0x50#64 = p + 0x80#64 from fun p => add_bv_eq p 48 80 128,
    sepConj_assoc] using h

end LibsignalBinary.Proofs.Spqr.ProtoMergeReloc
