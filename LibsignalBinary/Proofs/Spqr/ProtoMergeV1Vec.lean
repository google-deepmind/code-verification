/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.SpqrV1.Prost.MessageMerge.Append -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.ProtoMergeBase
import LibsignalBinary.Proofs.Spqr.ProtoMergePolyVec
import LibsignalBinary.Proofs.Spqr.ProtoMergePolyDec
import LibsignalBinary.Proofs.Spqr.ProtoMergePolyEnc

/-!
# SPQR v1.6.0 `V1State` Nested-Vector Bounds, ICF Layout Equalities, & Tag-Word Discrimination (`ProtoMergeV1Vec`)

Pure `mergeMessage` nested-vector length-bound preservation (`merge_v1_vec_le` and per-`Chunked`
bounds), LLVM ICF layout equalities (`Chunked::KeysSampled ≡ Chunked::Ct1Received` and
`Unchunked::Ct1Sent ≡ Unchunked::Ct1SentEkReceived`), and `V1StatePBOwn` word-0 discrimination
(`V1Word0Spec`) for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoMergeV1Vec

open Arm64
open AtomSep (SepProp Dfrac Entails ptsTo ptsToU64
  sepConj_assoc sepConj_mono_left sepExists_intro sepExists_elim sepExists_sepConj_left
  pure_sepConj_intro_left pure_sepConj_elim_left)
open CryptoVerification.LibsignalSpqrV1 (PolynomialEncoder PolynomialDecoder V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType DecodeErr skipField mergeMessage mergeOptMessage)
open CryptoVerification.SpqrV1.Prost.MessageMerge (
  protoPrefixStep_chunked_keysSampled_mergeField
  protoPrefixStep_chunked_headerSent_mergeField
  protoPrefixStep_chunked_ct1Received_mergeField
  protoPrefixStep_chunked_ekSentCt1Received_mergeField
  protoPrefixStep_chunked_noHeaderReceived_mergeField
  protoPrefixStep_chunked_headerReceived_mergeField
  protoPrefixStep_chunked_ct1Sampled_mergeField
  protoPrefixStep_chunked_ekReceivedCt1Sampled_mergeField
  protoPrefixStep_chunked_ct1Acknowledged_mergeField
  protoPrefixStep_chunked_ct2Sampled_mergeField
  protoPrefixStep_v1State_mergeField)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (nicheMinus2Word
  UnchunkedCt1SentPBOwn OptUnchunkedCt1SentPBOwn UnchunkedCt1SentEkReceivedPBOwn
  ChunkedKeysSampledPBOwn ChunkedCt1ReceivedPBOwn ChunkedCt1SampledPBOwn V1StatePBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (skipField_suffix mergeMessage_suffix)
open LibsignalBinary.Proofs.Spqr.ProtoMergePolyVec (mergeMessage_count_le)
open LibsignalBinary.Proofs.Spqr.ProtoMergePolyDec (polyDec_mergeMessage_pts_le)
open LibsignalBinary.Proofs.Spqr.ProtoMergePolyEnc (polyEnc_mergeMessage_pts_le polyEnc_mergeMessage_polys_le)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase (optEncMax optDecMax v1InnerMaxVecLen v1MaxVecLen)

/-! ## 1. Pure `mergeOptMessage` & `Chunked.*` Nested-Vector Length Bounds -/

theorem mergeOptMessage_suffix {M : Type} [Inhabited M]
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {wt : WireType} {opt opt' : Option M} {bs rest' : List (BitVec 8)} {d : Nat}
    (hok : mergeOptMessage mf wt opt bs d = .ok (opt', rest')) :
    rest'.length ≤ bs.length := by
  unfold mergeOptMessage at hok
  rcases hm : mergeMessage mf wt (opt.getD default) bs d with _ | ⟨_, _⟩ <;>
    simp [hm, Bind.bind, Except.bind] at hok
  rcases hok with ⟨_, rfl⟩
  exact Nat.le_of_lt (mergeMessage_suffix hm).1

theorem optEncMax_mergeOptMessage_le {wt : WireType} {opt opt' : Option PolynomialEncoder}
    {bs rest' : List (BitVec 8)} {d : Nat}
    (hok : mergeOptMessage PolynomialEncoder.mergeField wt opt bs d = .ok (opt', rest')) :
    optEncMax opt' + rest'.length ≤ optEncMax opt + bs.length := by
  unfold mergeOptMessage at hok
  rcases hopt : opt with _ | e0 <;> simp only [hopt, Option.getD] at hok
  · rcases hm : mergeMessage PolynomialEncoder.mergeField wt default bs d with _ | ⟨e', rest''⟩ <;>
      simp [hm, Bind.bind, Except.bind] at hok
    rcases hok with ⟨rfl, rfl⟩
    have hpts := polyEnc_mergeMessage_pts_le hm
    have hpolys := polyEnc_mergeMessage_polys_le hm
    change e'.pts.length + rest''.length ≤ 0 + bs.length at hpts
    change e'.polys.length + rest''.length ≤ 0 + bs.length at hpolys
    dsimp only [optEncMax, Nat.max_def]; split_ifs <;> omega
  · rcases hm : mergeMessage PolynomialEncoder.mergeField wt e0 bs d with _ | ⟨e', rest''⟩ <;>
      simp [hm, Bind.bind, Except.bind] at hok
    rcases hok with ⟨rfl, rfl⟩
    have hpts := polyEnc_mergeMessage_pts_le hm
    have hpolys := polyEnc_mergeMessage_polys_le hm
    dsimp only [optEncMax, Nat.max_def]; split_ifs <;> omega

theorem optDecMax_mergeOptMessage_le {wt : WireType} {opt opt' : Option PolynomialDecoder}
    {bs rest' : List (BitVec 8)} {d : Nat}
    (hok : mergeOptMessage PolynomialDecoder.mergeField wt opt bs d = .ok (opt', rest')) :
    optDecMax opt' + rest'.length ≤ optDecMax opt + bs.length := by
  unfold mergeOptMessage at hok
  rcases hopt : opt with _ | d0 <;> simp only [hopt, Option.getD] at hok
  · rcases hm : mergeMessage PolynomialDecoder.mergeField wt default bs d with _ | ⟨d', rest''⟩ <;>
      simp [hm, Bind.bind, Except.bind] at hok
    rcases hok with ⟨rfl, rfl⟩
    have hpts := polyDec_mergeMessage_pts_le hm
    change d'.pts.length + rest''.length ≤ 0 + bs.length at hpts
    dsimp only [optDecMax]; omega
  · rcases hm : mergeMessage PolynomialDecoder.mergeField wt d0 bs d with _ | ⟨d', rest''⟩ <;>
      simp [hm, Bind.bind, Except.bind] at hok
    rcases hok with ⟨rfl, rfl⟩
    have hpts := polyDec_mergeMessage_pts_le hm
    dsimp only [optDecMax]; omega

private theorem chunkedKS_step (m : V1State.Chunked.KeysSampled) (tag : BitVec 32)
    (wt : WireType) (rest : List (BitVec 8)) (d : Nat) (m' : V1State.Chunked.KeysSampled) (rest' : List (BitVec 8))
    (hok : V1State.Chunked.KeysSampled.mergeField m tag wt rest d = .ok (m', rest')) :
    optEncMax m'.sendingHdr + rest'.length ≤ optEncMax m.sendingHdr + rest.length + 1 := by
  unfold V1State.Chunked.KeysSampled.mergeField at hok
  by_cases h1 : tag == 1#32
  · simp only [h1, ↓reduceIte] at hok
    rcases hm : mergeOptMessage V1State.Unchunked.HeaderSent.mergeField wt m.uc rest d with _ | ⟨_, _⟩ <;>
      simp [hm, Bind.bind, Except.bind] at hok
    rcases hok with ⟨rfl, rfl⟩; have := mergeOptMessage_suffix hm; dsimp only; omega
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h2 : tag == 2#32
    · simp only [h2, ↓reduceIte] at hok
      rcases hm : mergeOptMessage PolynomialEncoder.mergeField wt m.sendingHdr rest d with _ | ⟨_, _⟩ <;>
        simp [hm, Bind.bind, Except.bind] at hok
      rcases hok with ⟨rfl, rfl⟩; have := optEncMax_mergeOptMessage_le hm; dsimp only; omega
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hm : skipField wt tag rest d with _ | _ <;> simp [hm, Bind.bind, Except.bind] at hok
      rcases hok with ⟨rfl, rfl⟩; have := (skipField_suffix hm).1; omega

theorem chunkedKS_mergeMessage_vec_le {wt : WireType} {m m' : V1State.Chunked.KeysSampled}
    {bs rest' : List (BitVec 8)} {d : Nat}
    (hok : mergeMessage V1State.Chunked.KeysSampled.mergeField wt m bs d = .ok (m', rest')) :
    optEncMax m'.sendingHdr + rest'.length ≤ optEncMax m.sendingHdr + bs.length :=
  mergeMessage_count_le protoPrefixStep_chunked_keysSampled_mergeField chunkedKS_step hok

private theorem chunkedHS_step (m : V1State.Chunked.HeaderSent) (tag : BitVec 32)
    (wt : WireType) (rest : List (BitVec 8)) (d : Nat) (m' : V1State.Chunked.HeaderSent) (rest' : List (BitVec 8))
    (hok : V1State.Chunked.HeaderSent.mergeField m tag wt rest d = .ok (m', rest')) :
    Nat.max (optEncMax m'.sendingEk) (optDecMax m'.receivingCt1) + rest'.length ≤
      Nat.max (optEncMax m.sendingEk) (optDecMax m.receivingCt1) + rest.length + 1 := by
  unfold V1State.Chunked.HeaderSent.mergeField at hok
  by_cases h1 : tag == 1#32
  · simp only [h1, ↓reduceIte] at hok
    rcases hm : mergeOptMessage V1State.Unchunked.EkSent.mergeField wt m.uc rest d with _ | ⟨_, _⟩ <;>
      simp [hm, Bind.bind, Except.bind] at hok
    rcases hok with ⟨rfl, rfl⟩; have := mergeOptMessage_suffix hm; dsimp only [Nat.max_def]; split_ifs <;> omega
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h2 : tag == 2#32
    · simp only [h2, ↓reduceIte] at hok
      rcases hm : mergeOptMessage PolynomialEncoder.mergeField wt m.sendingEk rest d with _ | ⟨_, _⟩ <;>
        simp [hm, Bind.bind, Except.bind] at hok
      rcases hok with ⟨rfl, rfl⟩; have := optEncMax_mergeOptMessage_le hm
      have := mergeOptMessage_suffix hm; dsimp only [Nat.max_def]; split_ifs <;> omega
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hok
      by_cases h3 : tag == 3#32
      · simp only [h3, ↓reduceIte] at hok
        rcases hm : mergeOptMessage PolynomialDecoder.mergeField wt m.receivingCt1 rest d with _ | ⟨_, _⟩ <;>
          simp [hm, Bind.bind, Except.bind] at hok
        rcases hok with ⟨rfl, rfl⟩; have := optDecMax_mergeOptMessage_le hm
        have := mergeOptMessage_suffix hm; dsimp only [Nat.max_def]; split_ifs <;> omega
      · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hok
        rcases hm : skipField wt tag rest d with _ | _ <;> simp [hm, Bind.bind, Except.bind] at hok
        rcases hok with ⟨rfl, rfl⟩; have := (skipField_suffix hm).1; omega

theorem chunkedHS_mergeMessage_vec_le {wt : WireType} {m m' : V1State.Chunked.HeaderSent}
    {bs rest' : List (BitVec 8)} {d : Nat}
    (hok : mergeMessage V1State.Chunked.HeaderSent.mergeField wt m bs d = .ok (m', rest')) :
    Nat.max (optEncMax m'.sendingEk) (optDecMax m'.receivingCt1) + rest'.length ≤
      Nat.max (optEncMax m.sendingEk) (optDecMax m.receivingCt1) + bs.length :=
  mergeMessage_count_le protoPrefixStep_chunked_headerSent_mergeField chunkedHS_step hok

private theorem chunkedCR_step (m : V1State.Chunked.Ct1Received) (tag : BitVec 32)
    (wt : WireType) (rest : List (BitVec 8)) (d : Nat) (m' : V1State.Chunked.Ct1Received) (rest' : List (BitVec 8))
    (hok : V1State.Chunked.Ct1Received.mergeField m tag wt rest d = .ok (m', rest')) :
    optEncMax m'.sendingEk + rest'.length ≤ optEncMax m.sendingEk + rest.length + 1 := by
  unfold V1State.Chunked.Ct1Received.mergeField at hok
  by_cases h1 : tag == 1#32
  · simp only [h1, ↓reduceIte] at hok
    rcases hm : mergeOptMessage V1State.Unchunked.EkSentCt1Received.mergeField wt m.uc rest d with _ | ⟨_, _⟩ <;>
      simp [hm, Bind.bind, Except.bind] at hok
    rcases hok with ⟨rfl, rfl⟩; have := mergeOptMessage_suffix hm; dsimp only; omega
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h2 : tag == 2#32
    · simp only [h2, ↓reduceIte] at hok
      rcases hm : mergeOptMessage PolynomialEncoder.mergeField wt m.sendingEk rest d with _ | ⟨_, _⟩ <;>
        simp [hm, Bind.bind, Except.bind] at hok
      rcases hok with ⟨rfl, rfl⟩; have := optEncMax_mergeOptMessage_le hm; dsimp only; omega
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hm : skipField wt tag rest d with _ | _ <;> simp [hm, Bind.bind, Except.bind] at hok
      rcases hok with ⟨rfl, rfl⟩; have := (skipField_suffix hm).1; omega

theorem chunkedCR_mergeMessage_vec_le {wt : WireType} {m m' : V1State.Chunked.Ct1Received}
    {bs rest' : List (BitVec 8)} {d : Nat}
    (hok : mergeMessage V1State.Chunked.Ct1Received.mergeField wt m bs d = .ok (m', rest')) :
    optEncMax m'.sendingEk + rest'.length ≤ optEncMax m.sendingEk + bs.length :=
  mergeMessage_count_le protoPrefixStep_chunked_ct1Received_mergeField chunkedCR_step hok

private theorem chunkedESCR_step (m : V1State.Chunked.EkSentCt1Received) (tag : BitVec 32)
    (wt : WireType) (rest : List (BitVec 8)) (d : Nat) (m' : V1State.Chunked.EkSentCt1Received) (rest' : List (BitVec 8))
    (hok : V1State.Chunked.EkSentCt1Received.mergeField m tag wt rest d = .ok (m', rest')) :
    optDecMax m'.receivingCt2 + rest'.length ≤ optDecMax m.receivingCt2 + rest.length + 1 := by
  unfold V1State.Chunked.EkSentCt1Received.mergeField at hok
  by_cases h1 : tag == 1#32
  · simp only [h1, ↓reduceIte] at hok
    rcases hm : mergeOptMessage V1State.Unchunked.EkSentCt1Received.mergeField wt m.uc rest d with _ | ⟨_, _⟩ <;>
      simp [hm, Bind.bind, Except.bind] at hok
    rcases hok with ⟨rfl, rfl⟩; have := mergeOptMessage_suffix hm; dsimp only; omega
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h3 : tag == 3#32
    · simp only [h3, ↓reduceIte] at hok
      rcases hm : mergeOptMessage PolynomialDecoder.mergeField wt m.receivingCt2 rest d with _ | ⟨_, _⟩ <;>
        simp [hm, Bind.bind, Except.bind] at hok
      rcases hok with ⟨rfl, rfl⟩; have := optDecMax_mergeOptMessage_le hm; dsimp only; omega
    · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hm : skipField wt tag rest d with _ | _ <;> simp [hm, Bind.bind, Except.bind] at hok
      rcases hok with ⟨rfl, rfl⟩; have := (skipField_suffix hm).1; omega

theorem chunkedESCR_mergeMessage_vec_le {wt : WireType} {m m' : V1State.Chunked.EkSentCt1Received}
    {bs rest' : List (BitVec 8)} {d : Nat}
    (hok : mergeMessage V1State.Chunked.EkSentCt1Received.mergeField wt m bs d = .ok (m', rest')) :
    optDecMax m'.receivingCt2 + rest'.length ≤ optDecMax m.receivingCt2 + bs.length :=
  mergeMessage_count_le protoPrefixStep_chunked_ekSentCt1Received_mergeField chunkedESCR_step hok

private theorem chunkedNHR_step (m : V1State.Chunked.NoHeaderReceived) (tag : BitVec 32)
    (wt : WireType) (rest : List (BitVec 8)) (d : Nat) (m' : V1State.Chunked.NoHeaderReceived) (rest' : List (BitVec 8))
    (hok : V1State.Chunked.NoHeaderReceived.mergeField m tag wt rest d = .ok (m', rest')) :
    optDecMax m'.receivingHdr + rest'.length ≤ optDecMax m.receivingHdr + rest.length + 1 := by
  unfold V1State.Chunked.NoHeaderReceived.mergeField at hok
  by_cases h1 : tag == 1#32
  · simp only [h1, ↓reduceIte] at hok
    rcases hm : mergeOptMessage V1State.Unchunked.NoHeaderReceived.mergeField wt m.uc rest d with _ | ⟨_, _⟩ <;>
      simp [hm, Bind.bind, Except.bind] at hok
    rcases hok with ⟨rfl, rfl⟩; have := mergeOptMessage_suffix hm; dsimp only; omega
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h2 : tag == 2#32
    · simp only [h2, ↓reduceIte] at hok
      rcases hm : mergeOptMessage PolynomialDecoder.mergeField wt m.receivingHdr rest d with _ | ⟨_, _⟩ <;>
        simp [hm, Bind.bind, Except.bind] at hok
      rcases hok with ⟨rfl, rfl⟩; have := optDecMax_mergeOptMessage_le hm; dsimp only; omega
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hm : skipField wt tag rest d with _ | _ <;> simp [hm, Bind.bind, Except.bind] at hok
      rcases hok with ⟨rfl, rfl⟩; have := (skipField_suffix hm).1; omega

theorem chunkedNHR_mergeMessage_vec_le {wt : WireType} {m m' : V1State.Chunked.NoHeaderReceived}
    {bs rest' : List (BitVec 8)} {d : Nat}
    (hok : mergeMessage V1State.Chunked.NoHeaderReceived.mergeField wt m bs d = .ok (m', rest')) :
    optDecMax m'.receivingHdr + rest'.length ≤ optDecMax m.receivingHdr + bs.length :=
  mergeMessage_count_le protoPrefixStep_chunked_noHeaderReceived_mergeField chunkedNHR_step hok

private theorem chunkedHR_step (m : V1State.Chunked.HeaderReceived) (tag : BitVec 32)
    (wt : WireType) (rest : List (BitVec 8)) (d : Nat) (m' : V1State.Chunked.HeaderReceived) (rest' : List (BitVec 8))
    (hok : V1State.Chunked.HeaderReceived.mergeField m tag wt rest d = .ok (m', rest')) :
    optDecMax m'.receivingEk + rest'.length ≤ optDecMax m.receivingEk + rest.length + 1 := by
  unfold V1State.Chunked.HeaderReceived.mergeField at hok
  by_cases h1 : tag == 1#32
  · simp only [h1, ↓reduceIte] at hok
    rcases hm : mergeOptMessage V1State.Unchunked.HeaderReceived.mergeField wt m.uc rest d with _ | ⟨_, _⟩ <;>
      simp [hm, Bind.bind, Except.bind] at hok
    rcases hok with ⟨rfl, rfl⟩; have := mergeOptMessage_suffix hm; dsimp only; omega
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h2 : tag == 2#32
    · simp only [h2, ↓reduceIte] at hok
      rcases hm : mergeOptMessage PolynomialDecoder.mergeField wt m.receivingEk rest d with _ | ⟨_, _⟩ <;>
        simp [hm, Bind.bind, Except.bind] at hok
      rcases hok with ⟨rfl, rfl⟩; have := optDecMax_mergeOptMessage_le hm; dsimp only; omega
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hm : skipField wt tag rest d with _ | _ <;> simp [hm, Bind.bind, Except.bind] at hok
      rcases hok with ⟨rfl, rfl⟩; have := (skipField_suffix hm).1; omega

theorem chunkedHR_mergeMessage_vec_le {wt : WireType} {m m' : V1State.Chunked.HeaderReceived}
    {bs rest' : List (BitVec 8)} {d : Nat}
    (hok : mergeMessage V1State.Chunked.HeaderReceived.mergeField wt m bs d = .ok (m', rest')) :
    optDecMax m'.receivingEk + rest'.length ≤ optDecMax m.receivingEk + bs.length :=
  mergeMessage_count_le protoPrefixStep_chunked_headerReceived_mergeField chunkedHR_step hok

private theorem chunkedCS_step (m : V1State.Chunked.Ct1Sampled) (tag : BitVec 32)
    (wt : WireType) (rest : List (BitVec 8)) (d : Nat) (m' : V1State.Chunked.Ct1Sampled) (rest' : List (BitVec 8))
    (hok : V1State.Chunked.Ct1Sampled.mergeField m tag wt rest d = .ok (m', rest')) :
    Nat.max (optEncMax m'.sendingCt1) (optDecMax m'.receivingEk) + rest'.length ≤
      Nat.max (optEncMax m.sendingCt1) (optDecMax m.receivingEk) + rest.length + 1 := by
  unfold V1State.Chunked.Ct1Sampled.mergeField at hok
  by_cases h1 : tag == 1#32
  · simp only [h1, ↓reduceIte] at hok
    rcases hm : mergeOptMessage V1State.Unchunked.Ct1Sent.mergeField wt m.uc rest d with _ | ⟨_, _⟩ <;>
      simp [hm, Bind.bind, Except.bind] at hok
    rcases hok with ⟨rfl, rfl⟩; have := mergeOptMessage_suffix hm; dsimp only [Nat.max_def]; split_ifs <;> omega
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h2 : tag == 2#32
    · simp only [h2, ↓reduceIte] at hok
      rcases hm : mergeOptMessage PolynomialEncoder.mergeField wt m.sendingCt1 rest d with _ | ⟨_, _⟩ <;>
        simp [hm, Bind.bind, Except.bind] at hok
      rcases hok with ⟨rfl, rfl⟩; have := optEncMax_mergeOptMessage_le hm
      have := mergeOptMessage_suffix hm; dsimp only [Nat.max_def]; split_ifs <;> omega
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hok
      by_cases h3 : tag == 3#32
      · simp only [h3, ↓reduceIte] at hok
        rcases hm : mergeOptMessage PolynomialDecoder.mergeField wt m.receivingEk rest d with _ | ⟨_, _⟩ <;>
          simp [hm, Bind.bind, Except.bind] at hok
        rcases hok with ⟨rfl, rfl⟩; have := optDecMax_mergeOptMessage_le hm
        have := mergeOptMessage_suffix hm; dsimp only [Nat.max_def]; split_ifs <;> omega
      · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hok
        rcases hm : skipField wt tag rest d with _ | _ <;> simp [hm, Bind.bind, Except.bind] at hok
        rcases hok with ⟨rfl, rfl⟩; have := (skipField_suffix hm).1; omega

theorem chunkedCS_mergeMessage_vec_le {wt : WireType} {m m' : V1State.Chunked.Ct1Sampled}
    {bs rest' : List (BitVec 8)} {d : Nat}
    (hok : mergeMessage V1State.Chunked.Ct1Sampled.mergeField wt m bs d = .ok (m', rest')) :
    Nat.max (optEncMax m'.sendingCt1) (optDecMax m'.receivingEk) + rest'.length ≤
      Nat.max (optEncMax m.sendingCt1) (optDecMax m.receivingEk) + bs.length :=
  mergeMessage_count_le protoPrefixStep_chunked_ct1Sampled_mergeField chunkedCS_step hok

private theorem chunkedERCS_step (m : V1State.Chunked.EkReceivedCt1Sampled) (tag : BitVec 32)
    (wt : WireType) (rest : List (BitVec 8)) (d : Nat) (m' : V1State.Chunked.EkReceivedCt1Sampled) (rest' : List (BitVec 8))
    (hok : V1State.Chunked.EkReceivedCt1Sampled.mergeField m tag wt rest d = .ok (m', rest')) :
    optEncMax m'.sendingCt1 + rest'.length ≤ optEncMax m.sendingCt1 + rest.length + 1 := by
  unfold V1State.Chunked.EkReceivedCt1Sampled.mergeField at hok
  by_cases h1 : tag == 1#32
  · simp only [h1, ↓reduceIte] at hok
    rcases hm : mergeOptMessage V1State.Unchunked.Ct1SentEkReceived.mergeField wt m.uc rest d with _ | ⟨_, _⟩ <;>
      simp [hm, Bind.bind, Except.bind] at hok
    rcases hok with ⟨rfl, rfl⟩; have := mergeOptMessage_suffix hm; dsimp only; omega
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h2 : tag == 2#32
    · simp only [h2, ↓reduceIte] at hok
      rcases hm : mergeOptMessage PolynomialEncoder.mergeField wt m.sendingCt1 rest d with _ | ⟨_, _⟩ <;>
        simp [hm, Bind.bind, Except.bind] at hok
      rcases hok with ⟨rfl, rfl⟩; have := optEncMax_mergeOptMessage_le hm; dsimp only; omega
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hm : skipField wt tag rest d with _ | _ <;> simp [hm, Bind.bind, Except.bind] at hok
      rcases hok with ⟨rfl, rfl⟩; have := (skipField_suffix hm).1; omega

theorem chunkedERCS_mergeMessage_vec_le {wt : WireType} {m m' : V1State.Chunked.EkReceivedCt1Sampled}
    {bs rest' : List (BitVec 8)} {d : Nat}
    (hok : mergeMessage V1State.Chunked.EkReceivedCt1Sampled.mergeField wt m bs d = .ok (m', rest')) :
    optEncMax m'.sendingCt1 + rest'.length ≤ optEncMax m.sendingCt1 + bs.length :=
  mergeMessage_count_le protoPrefixStep_chunked_ekReceivedCt1Sampled_mergeField chunkedERCS_step hok

private theorem chunkedCA_step (m : V1State.Chunked.Ct1Acknowledged) (tag : BitVec 32)
    (wt : WireType) (rest : List (BitVec 8)) (d : Nat) (m' : V1State.Chunked.Ct1Acknowledged) (rest' : List (BitVec 8))
    (hok : V1State.Chunked.Ct1Acknowledged.mergeField m tag wt rest d = .ok (m', rest')) :
    optDecMax m'.receivingEk + rest'.length ≤ optDecMax m.receivingEk + rest.length + 1 := by
  unfold V1State.Chunked.Ct1Acknowledged.mergeField at hok
  by_cases h1 : tag == 1#32
  · simp only [h1, ↓reduceIte] at hok
    rcases hm : mergeOptMessage V1State.Unchunked.Ct1Sent.mergeField wt m.uc rest d with _ | ⟨_, _⟩ <;>
      simp [hm, Bind.bind, Except.bind] at hok
    rcases hok with ⟨rfl, rfl⟩; have := mergeOptMessage_suffix hm; dsimp only; omega
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h2 : tag == 2#32
    · simp only [h2, ↓reduceIte] at hok
      rcases hm : mergeOptMessage PolynomialDecoder.mergeField wt m.receivingEk rest d with _ | ⟨_, _⟩ <;>
        simp [hm, Bind.bind, Except.bind] at hok
      rcases hok with ⟨rfl, rfl⟩; have := optDecMax_mergeOptMessage_le hm; dsimp only; omega
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hm : skipField wt tag rest d with _ | _ <;> simp [hm, Bind.bind, Except.bind] at hok
      rcases hok with ⟨rfl, rfl⟩; have := (skipField_suffix hm).1; omega

theorem chunkedCA_mergeMessage_vec_le {wt : WireType} {m m' : V1State.Chunked.Ct1Acknowledged}
    {bs rest' : List (BitVec 8)} {d : Nat}
    (hok : mergeMessage V1State.Chunked.Ct1Acknowledged.mergeField wt m bs d = .ok (m', rest')) :
    optDecMax m'.receivingEk + rest'.length ≤ optDecMax m.receivingEk + bs.length :=
  mergeMessage_count_le protoPrefixStep_chunked_ct1Acknowledged_mergeField chunkedCA_step hok

private theorem chunkedC2S_step (m : V1State.Chunked.Ct2Sampled) (tag : BitVec 32)
    (wt : WireType) (rest : List (BitVec 8)) (d : Nat) (m' : V1State.Chunked.Ct2Sampled) (rest' : List (BitVec 8))
    (hok : V1State.Chunked.Ct2Sampled.mergeField m tag wt rest d = .ok (m', rest')) :
    optEncMax m'.sendingCt2 + rest'.length ≤ optEncMax m.sendingCt2 + rest.length + 1 := by
  unfold V1State.Chunked.Ct2Sampled.mergeField at hok
  by_cases h1 : tag == 1#32
  · simp only [h1, ↓reduceIte] at hok
    rcases hm : mergeOptMessage V1State.Unchunked.Ct2Sent.mergeField wt m.uc rest d with _ | ⟨_, _⟩ <;>
      simp [hm, Bind.bind, Except.bind] at hok
    rcases hok with ⟨rfl, rfl⟩; have := mergeOptMessage_suffix hm; dsimp only; omega
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h2 : tag == 2#32
    · simp only [h2, ↓reduceIte] at hok
      rcases hm : mergeOptMessage PolynomialEncoder.mergeField wt m.sendingCt2 rest d with _ | ⟨_, _⟩ <;>
        simp [hm, Bind.bind, Except.bind] at hok
      rcases hok with ⟨rfl, rfl⟩; have := optEncMax_mergeOptMessage_le hm; dsimp only; omega
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hm : skipField wt tag rest d with _ | _ <;> simp [hm, Bind.bind, Except.bind] at hok
      rcases hok with ⟨rfl, rfl⟩; have := (skipField_suffix hm).1; omega

theorem chunkedC2S_mergeMessage_vec_le {wt : WireType} {m m' : V1State.Chunked.Ct2Sampled}
    {bs rest' : List (BitVec 8)} {d : Nat}
    (hok : mergeMessage V1State.Chunked.Ct2Sampled.mergeField wt m bs d = .ok (m', rest')) :
    optEncMax m'.sendingCt2 + rest'.length ≤ optEncMax m.sendingCt2 + bs.length :=
  mergeMessage_count_le protoPrefixStep_chunked_ct2Sampled_mergeField chunkedC2S_step hok

/-! ## 2. `V1State.mergeField` & `merge_v1_vec_le` -/

private theorem v1Inner_merge_vec_le (cur : Option V1State.InnerState) (tag : BitVec 32)
    (wt : WireType) (rest : List (BitVec 8)) (d : Nat)
    (is' : Option V1State.InnerState) (rest' : List (BitVec 8))
    (hok : V1State.InnerState.merge cur tag wt rest d = .ok (is', rest')) :
    v1MaxVecLen ⟨is'⟩ + rest'.length ≤ v1MaxVecLen ⟨cur⟩ + rest.length := by
  unfold V1State.InnerState.merge at hok
  by_cases h1 : tag == 1#32
  · simp only [h1, ↓reduceIte] at hok
    generalize hm : mergeMessage V1State.Chunked.KeysUnsampled.mergeField wt _ rest d = res at hok
    rcases res with _ | ⟨v', _⟩ <;> simp [Bind.bind, Except.bind] at hok
    rcases hok with ⟨rfl, rfl⟩; have := (mergeMessage_suffix hm).1
    dsimp only [v1MaxVecLen, v1InnerMaxVecLen]; omega
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h2 : tag == 2#32
    · simp only [h2, ↓reduceIte] at hok
      generalize hm : mergeMessage V1State.Chunked.KeysSampled.mergeField wt _ rest d = res at hok
      rcases res with _ | ⟨v', _⟩ <;> simp [Bind.bind, Except.bind] at hok
      rcases hok with ⟨rfl, rfl⟩; have hb := chunkedKS_mergeMessage_vec_le hm
      cases cur with | none => exact hb | some st =>
        cases st <;> first | exact hb | exact Nat.le_trans hb (Nat.add_le_add_right (Nat.zero_le _) _)
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hok
      by_cases h3 : tag == 3#32
      · simp only [h3, ↓reduceIte] at hok
        generalize hm : mergeMessage V1State.Chunked.HeaderSent.mergeField wt _ rest d = res at hok
        rcases res with _ | ⟨v', _⟩ <;> simp [Bind.bind, Except.bind] at hok
        rcases hok with ⟨rfl, rfl⟩; have hb := chunkedHS_mergeMessage_vec_le hm
        cases cur with | none => exact hb | some st =>
          cases st <;> first | exact hb | exact Nat.le_trans hb (Nat.add_le_add_right (Nat.zero_le _) _)
      · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hok
        by_cases h4 : tag == 4#32
        · simp only [h4, ↓reduceIte] at hok
          generalize hm : mergeMessage V1State.Chunked.Ct1Received.mergeField wt _ rest d = res at hok
          rcases res with _ | ⟨v', _⟩ <;> simp [Bind.bind, Except.bind] at hok
          rcases hok with ⟨rfl, rfl⟩; have hb := chunkedCR_mergeMessage_vec_le hm
          cases cur with | none => exact hb | some st =>
            cases st <;> first | exact hb | exact Nat.le_trans hb (Nat.add_le_add_right (Nat.zero_le _) _)
        · simp only [h4, Bool.false_eq_true, ↓reduceIte] at hok
          by_cases h5 : tag == 5#32
          · simp only [h5, ↓reduceIte] at hok
            generalize hm : mergeMessage V1State.Chunked.EkSentCt1Received.mergeField wt _ rest d = res at hok
            rcases res with _ | ⟨v', _⟩ <;> simp [Bind.bind, Except.bind] at hok
            rcases hok with ⟨rfl, rfl⟩; have hb := chunkedESCR_mergeMessage_vec_le hm
            cases cur with | none => exact hb | some st =>
              cases st <;> first | exact hb | exact Nat.le_trans hb (Nat.add_le_add_right (Nat.zero_le _) _)
          · simp only [h5, Bool.false_eq_true, ↓reduceIte] at hok
            by_cases h6 : tag == 6#32
            · simp only [h6, ↓reduceIte] at hok
              generalize hm : mergeMessage V1State.Chunked.NoHeaderReceived.mergeField wt _ rest d = res at hok
              rcases res with _ | ⟨v', _⟩ <;> simp [Bind.bind, Except.bind] at hok
              rcases hok with ⟨rfl, rfl⟩; have hb := chunkedNHR_mergeMessage_vec_le hm
              cases cur with | none => exact hb | some st =>
                cases st <;> first | exact hb | exact Nat.le_trans hb (Nat.add_le_add_right (Nat.zero_le _) _)
            · simp only [h6, Bool.false_eq_true, ↓reduceIte] at hok
              by_cases h7 : tag == 7#32
              · simp only [h7, ↓reduceIte] at hok
                generalize hm : mergeMessage V1State.Chunked.HeaderReceived.mergeField wt _ rest d = res at hok
                rcases res with _ | ⟨v', _⟩ <;> simp [Bind.bind, Except.bind] at hok
                rcases hok with ⟨rfl, rfl⟩; have hb := chunkedHR_mergeMessage_vec_le hm
                cases cur with | none => exact hb | some st =>
                  cases st <;> first | exact hb | exact Nat.le_trans hb (Nat.add_le_add_right (Nat.zero_le _) _)
              · simp only [h7, Bool.false_eq_true, ↓reduceIte] at hok
                by_cases h8 : tag == 8#32
                · simp only [h8, ↓reduceIte] at hok
                  generalize hm : mergeMessage V1State.Chunked.Ct1Sampled.mergeField wt _ rest d = res at hok
                  rcases res with _ | ⟨v', _⟩ <;> simp [Bind.bind, Except.bind] at hok
                  rcases hok with ⟨rfl, rfl⟩; have hb := chunkedCS_mergeMessage_vec_le hm
                  cases cur with | none => exact hb | some st =>
                    cases st <;> first | exact hb | exact Nat.le_trans hb (Nat.add_le_add_right (Nat.zero_le _) _)
                · simp only [h8, Bool.false_eq_true, ↓reduceIte] at hok
                  by_cases h9 : tag == 9#32
                  · simp only [h9, ↓reduceIte] at hok
                    generalize hm : mergeMessage V1State.Chunked.EkReceivedCt1Sampled.mergeField wt _ rest d = res at hok
                    rcases res with _ | ⟨v', _⟩ <;> simp [Bind.bind, Except.bind] at hok
                    rcases hok with ⟨rfl, rfl⟩; have hb := chunkedERCS_mergeMessage_vec_le hm
                    cases cur with | none => exact hb | some st =>
                      cases st <;> first | exact hb | exact Nat.le_trans hb (Nat.add_le_add_right (Nat.zero_le _) _)
                  · simp only [h9, Bool.false_eq_true, ↓reduceIte] at hok
                    by_cases h10 : tag == 10#32
                    · simp only [h10, ↓reduceIte] at hok
                      generalize hm : mergeMessage V1State.Chunked.Ct1Acknowledged.mergeField wt _ rest d = res at hok
                      rcases res with _ | ⟨v', _⟩ <;> simp [Bind.bind, Except.bind] at hok
                      rcases hok with ⟨rfl, rfl⟩; have hb := chunkedCA_mergeMessage_vec_le hm
                      cases cur with | none => exact hb | some st =>
                        cases st <;> first | exact hb | exact Nat.le_trans hb (Nat.add_le_add_right (Nat.zero_le _) _)
                    · simp only [h10, Bool.false_eq_true, ↓reduceIte] at hok
                      by_cases h11 : tag == 11#32
                      · simp only [h11, ↓reduceIte] at hok
                        generalize hm : mergeMessage V1State.Chunked.Ct2Sampled.mergeField wt _ rest d = res at hok
                        rcases res with _ | ⟨v', _⟩ <;> simp [Bind.bind, Except.bind] at hok
                        rcases hok with ⟨rfl, rfl⟩; have hb := chunkedC2S_mergeMessage_vec_le hm
                        cases cur with | none => exact hb | some st =>
                          cases st <;> first | exact hb | exact Nat.le_trans hb (Nat.add_le_add_right (Nat.zero_le _) _)
                      · simp only [h11, Bool.false_eq_true, ↓reduceIte] at hok
                        rcases hm : skipField wt tag rest d with _ | _ <;>
                          simp [hm, Bind.bind, Except.bind] at hok
                        rcases hok with ⟨rfl, rfl⟩; have := (skipField_suffix hm).1; omega

private theorem v1State_mergeField_vec_step (m : V1State) (tag : BitVec 32)
    (wt : WireType) (rest : List (BitVec 8)) (d : Nat) (m' : V1State) (rest' : List (BitVec 8))
    (hok : V1State.mergeField m tag wt rest d = .ok (m', rest')) :
    v1MaxVecLen m' + rest'.length ≤ v1MaxVecLen m + rest.length + 1 := by
  unfold V1State.mergeField at hok
  split_ifs at hok with htag
  · rcases hm : V1State.InnerState.merge m.innerState tag wt rest d with _ | ⟨is', rest''⟩ <;>
      simp [hm, Bind.bind, Except.bind] at hok
    rcases hok with ⟨rfl, rfl⟩
    have hb := v1Inner_merge_vec_le m.innerState tag wt rest d is' rest'' hm
    have hm_eq : (⟨m.innerState⟩ : V1State) = m := by cases m; rfl
    rw [hm_eq] at hb; omega
  · rcases hm : skipField wt tag rest d with _ | _ <;>
      simp [hm, Bind.bind, Except.bind] at hok
    rcases hok with ⟨rfl, rfl⟩; have := (skipField_suffix hm).1; omega

theorem merge_v1_vec_le {wt : WireType} {v v' : V1State} {bs rest' : List (BitVec 8)} {d : Nat}
    (hok : mergeMessage V1State.mergeField wt v bs d = .ok (v', rest')) :
    v1MaxVecLen v' + rest'.length ≤ v1MaxVecLen v + bs.length :=
  mergeMessage_count_le protoPrefixStep_v1State_mergeField v1State_mergeField_vec_step hok

/-! ## 3. LLVM ICF Layout Equalities & `V1StatePBOwn` Word-0 Discrimination -/

theorem chunkedKeysSampled_eq_ct1Received (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (v : V1State.Chunked.KeysSampled) :
    ChunkedKeysSampledPBOwn block ptr dq v =
      ChunkedCt1ReceivedPBOwn block ptr dq
        { uc := v.uc.map (fun u => { dk := u.ek, ct1 := u.dk, auth := u.auth, epoch := u.epoch }),
          sendingEk := v.sendingHdr } := by
  rcases v with ⟨_ | u, sh⟩ <;> rfl

theorem unchunkedCt1Sent_eq_ct1SentEkReceived (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (u : V1State.Unchunked.Ct1Sent) :
    UnchunkedCt1SentPBOwn block ptr dq u =
      UnchunkedCt1SentEkReceivedPBOwn block ptr dq
        { es := u.hdr, ek := u.es, ct1 := u.ct1, auth := u.auth, epoch := u.epoch } :=
  rfl

@[expose] def v1TagWord : V1State.InnerState → Option (BitVec 64)
  | .keysUnsampled _        => some 0x8000000000000000#64
  | .keysSampled _          => some 0x8000000000000001#64
  | .headerSent _           => some 0x8000000000000002#64
  | .ct1Received _          => some 0x8000000000000003#64
  | .ekSentCt1Received _    => some 0x8000000000000004#64
  | .noHeaderReceived _     => some 0x8000000000000005#64
  | .headerReceived _       => some 0x8000000000000006#64
  | .ct1Sampled _           => none
  | .ekReceivedCt1Sampled _ => some 0x8000000000000008#64
  | .ct1Acknowledged _      => some 0x8000000000000009#64
  | .ct2Sampled _           => some 0x800000000000000a#64

@[expose] def V1Word0Spec (cur : Option V1State.InnerState) (w0 : BitVec 64) : Prop :=
  match cur with
  | none => w0 = nicheMinus2Word
  | some st =>
    match v1TagWord st with
    | some tw => w0 = tw
    | none => w0 + 2#64 ≠ 0#64 ∧ w0.sle 0x800000000000000a#64 = false

private theorem cap_lt_pow63_word0_cs {cap : Nat} (hcap : cap < 2 ^ 63) :
    BitVec.ofNat 64 cap + 2#64 ≠ 0#64 ∧
      (BitVec.ofNat 64 cap).sle 0x800000000000000a#64 = false := by
  refine ⟨?_, ?_⟩
  · intro heq
    have h := congrArg BitVec.toNat heq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (2#64 : BitVec 64).toNat = 2 from rfl,
        show (0#64 : BitVec 64).toNat = 0 from rfl,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
    omega
  · dsimp only [BitVec.sle]
    apply decide_eq_false
    dsimp only [BitVec.toInt]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hlt2 : 2 * cap < 2 ^ 64 := by omega
    simp only [hlt2, ↓reduceIte]
    change ¬ ((cap : Int) ≤ -9223372036854775798)
    omega

private theorem peek_spec_u64 {ptr : BitVec 64} {w0 : BitVec 64}
    {cur : Option V1State.InnerState} {R P : SepProp}
    (hb : ptr.toNat + 0xe0 ≤ 2 ^ 64) (hspec : V1Word0Spec cur w0)
    (hre : (ptsToU64 ptr .full w0 ∗ R) ⊢ P) :
    (ptsToU64 ptr .full w0 ∗ R) ⊢
      ∃ₛ w : BitVec 64, ∃ₛ Rest : SepProp,
        ⌜ptr.toNat + 0xe0 ≤ 2 ^ 64 ∧ V1Word0Spec cur w ∧ ((ptsToU64 ptr .full w ∗ Rest) ⊢ P)⌝ ∗
        ptsToU64 ptr .full w ∗ Rest := by
  refine Entails.trans ?_ (sepExists_intro _ w0)
  refine Entails.trans ?_ (sepExists_intro _ R)
  exact pure_sepConj_intro_left ⟨hb, hspec, hre⟩ Entails.rfl

private theorem spqrByteVecOwn_peek_cs (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (cs : V1State.Chunked.Ct1Sampled)
    {Tail P : SepProp} (hb : ptr.toNat + 0xe0 ≤ 2 ^ 64)
    (hre : (SpqrByteVecOwn block ptr .full bs ∗ Tail) ⊢ P) :
    (SpqrByteVecOwn block ptr .full bs ∗ Tail) ⊢
      ∃ₛ w : BitVec 64, ∃ₛ Rest : SepProp,
        ⌜ptr.toNat + 0xe0 ≤ 2 ^ 64 ∧ V1Word0Spec (some (.ct1Sampled cs)) w ∧
          ((ptsToU64 ptr .full w ∗ Rest) ⊢ P)⌝ ∗
        ptsToU64 ptr .full w ∗ Rest := by
  conv_lhs => unfold SpqrByteVecOwn
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro cap
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro bufPtr
  rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hp
  rw [sepConj_assoc]
  refine peek_spec_u64 hb (cap_lt_pow63_word0_cs hp.2.2.1) (Entails.trans ?_ hre)
  rw [← sepConj_assoc]; apply sepConj_mono_left
  unfold SpqrByteVecOwn
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  exact pure_sepConj_intro_left hp Entails.rfl

theorem v1StatePBOwn_peek_word0_spec (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (v : V1State) :
    V1StatePBOwn block ptr .full v ⊢
      ∃ₛ w : BitVec 64, ∃ₛ Rest : SepProp,
        ⌜ptr.toNat + 0xe0 ≤ 2 ^ 64 ∧ V1Word0Spec v.innerState w ∧
          ((ptsToU64 ptr .full w ∗ Rest) ⊢ V1StatePBOwn block ptr .full v)⌝ ∗
        ptsToU64 ptr .full w ∗ Rest := by
  rcases hin : v.innerState with _ | st
  · dsimp only [V1StatePBOwn]; rw [hin]; dsimp only
    apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro hp
    refine peek_spec_u64 hp.1 rfl ?_
    refine Entails.trans ?_ (sepExists_intro _ tail)
    exact pure_sepConj_intro_left hp Entails.rfl
  · rcases st with ku | ks | hs | cr | escr | nhr | hr | cs | ercs | ca | c2s
    · dsimp only [V1StatePBOwn]; rw [hin]; dsimp only
      apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro hp
      refine peek_spec_u64 hp.1 rfl ?_
      refine Entails.trans ?_ (sepExists_intro _ tail)
      exact pure_sepConj_intro_left hp Entails.rfl
    · dsimp only [V1StatePBOwn]; rw [hin]; dsimp only
      apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro hp
      refine peek_spec_u64 hp.1 rfl ?_
      refine Entails.trans ?_ (sepExists_intro _ tail)
      exact pure_sepConj_intro_left hp Entails.rfl
    · dsimp only [V1StatePBOwn]; rw [hin]; dsimp only
      apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro hp
      refine peek_spec_u64 hp.1 rfl ?_
      refine Entails.trans ?_ (sepExists_intro _ tail)
      exact pure_sepConj_intro_left hp Entails.rfl
    · dsimp only [V1StatePBOwn]; rw [hin]; dsimp only
      apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro hp
      refine peek_spec_u64 hp.1 rfl ?_
      refine Entails.trans ?_ (sepExists_intro _ tail)
      exact pure_sepConj_intro_left hp Entails.rfl
    · dsimp only [V1StatePBOwn]; rw [hin]; dsimp only
      apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro hp
      refine peek_spec_u64 hp.1 rfl ?_
      refine Entails.trans ?_ (sepExists_intro _ tail)
      exact pure_sepConj_intro_left hp Entails.rfl
    · dsimp only [V1StatePBOwn]; rw [hin]; dsimp only
      apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro hp
      refine peek_spec_u64 hp.1 rfl ?_
      refine Entails.trans ?_ (sepExists_intro _ tail)
      exact pure_sepConj_intro_left hp Entails.rfl
    · dsimp only [V1StatePBOwn]; rw [hin]; dsimp only
      apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro hp
      refine peek_spec_u64 hp.1 rfl ?_
      refine Entails.trans ?_ (sepExists_intro _ tail)
      exact pure_sepConj_intro_left hp Entails.rfl
    · dsimp only [V1StatePBOwn, ChunkedCt1SampledPBOwn]; rw [hin]; dsimp only
      apply pure_sepConj_elim_left; intro hb_e0
      rcases huc : cs.uc with _ | u
      · dsimp only [OptUnchunkedCt1SentPBOwn]
        rw [sepExists_sepConj_left]; apply sepExists_elim; intro tail
        simp only [sepConj_assoc]; apply pure_sepConj_elim_left; intro hp
        refine peek_spec_u64 hb_e0 (by dsimp only [V1Word0Spec, v1TagWord]; decide) ?_
        refine Entails.trans ?_ (pure_sepConj_intro_left hb_e0 Entails.rfl)
        refine Entails.trans ?_ (sepExists_intro _ tail)
        exact pure_sepConj_intro_left hp Entails.rfl
      · dsimp only [OptUnchunkedCt1SentPBOwn, UnchunkedCt1SentPBOwn]
        rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hb_80
        rw [sepConj_assoc]
        refine spqrByteVecOwn_peek_cs block ptr u.hdr cs hb_e0 ?_
        refine Entails.trans ?_ (pure_sepConj_intro_left hb_e0 Entails.rfl)
        rw [← sepConj_assoc]
        exact pure_sepConj_intro_left hb_80 Entails.rfl
    · dsimp only [V1StatePBOwn]; rw [hin]; dsimp only
      apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro hp
      refine peek_spec_u64 hp.1 rfl ?_
      refine Entails.trans ?_ (sepExists_intro _ tail)
      exact pure_sepConj_intro_left hp Entails.rfl
    · dsimp only [V1StatePBOwn]; rw [hin]; dsimp only
      apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro hp
      refine peek_spec_u64 hp.1 rfl ?_
      refine Entails.trans ?_ (sepExists_intro _ tail)
      exact pure_sepConj_intro_left hp Entails.rfl
    · dsimp only [V1StatePBOwn]; rw [hin]; dsimp only
      apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro hp
      refine peek_spec_u64 hp.1 rfl ?_
      refine Entails.trans ?_ (sepExists_intro _ tail)
      exact pure_sepConj_intro_left hp Entails.rfl

end LibsignalBinary.Proofs.Spqr.ProtoMergeV1Vec
