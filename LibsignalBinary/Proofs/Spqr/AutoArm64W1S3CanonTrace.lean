/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Spqr.PoolAlloc4b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.SpqrV1.Prost.MessageMerge.Append
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a
import LibsignalBinary.Proofs.Protocol.PoolAlloc5b
import LibsignalBinary.Proofs.Spqr.PoolAlloc4b1

/-!
# Pure Canonical Wire Trace & Cost Bridge (`AutoArm64W1S3CanonTrace`)

Proves `pqRatchet_mergeLoopCanon_encodeRaw`: for any `s : PqRatchetState` satisfying
`PqStateCanonicalOk s` and `(PqRatchetState.encodeRaw s).length < 2 ^ 64`, the canonical
loop evaluator `mergeLoopCanon PqRatchetState.mergeField pqRatchetStepCanon` succeeds on
`PqRatchetState.encodeRaw s` with exact pool cost `(pqStatePoolPhys s, pqStatePoolSlots6400 s)`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.AutoArm64W1S3CanonTrace

open CryptoVerification.LibsignalSpqrV1 (
  ChainEpochPB ChainPB ChainParamsPB EpochDirectionPB PolynomialDecoder PolynomialEncoder
  PqRatchetState ProtoAuthenticator V1State VersionNegotiationPB
)
open CryptoVerification.LibsignalSpqrV1.Proto (
  WireType DecodeErr checkWireType decodeKey decodeVarint encodeBoolField encodeBytesField
  encodeInt32Field encodeKey encodeMessage encodeOptMessage encodeRepeatedBytes
  encodeRepeatedMessage encodeUint32Field encodeUint64Field encodeVarint
  mergeBool mergeBytes mergeInt32 mergeMessage mergeOptMessage mergeRepeatedBytes
  mergeRepeatedMessage mergeUint32 mergeUint64 takeExact
)
open CryptoVerification.SpqrV1.Prost.MessageMerge (
  ProtoPrefixStep mergeLoopBin_append_eq
  protoPrefixStep_chainEpochPB_mergeField protoPrefixStep_chainPB_mergeField
  protoPrefixStep_chainParamsPB_mergeField
  protoPrefixStep_chunked_ct1Acknowledged_mergeField
  protoPrefixStep_chunked_ct1Received_mergeField
  protoPrefixStep_chunked_ct1Sampled_mergeField
  protoPrefixStep_chunked_ct2Sampled_mergeField
  protoPrefixStep_chunked_ekReceivedCt1Sampled_mergeField
  protoPrefixStep_chunked_ekSentCt1Received_mergeField
  protoPrefixStep_chunked_headerReceived_mergeField
  protoPrefixStep_chunked_headerSent_mergeField
  protoPrefixStep_chunked_keysSampled_mergeField
  protoPrefixStep_chunked_keysUnsampled_mergeField
  protoPrefixStep_chunked_noHeaderReceived_mergeField
  protoPrefixStep_epochDirectionPB_mergeField
  protoPrefixStep_polynomialDecoder_mergeField
  protoPrefixStep_polynomialEncoder_mergeField
  protoPrefixStep_pqRatchetState_mergeField
  protoPrefixStep_protoAuthenticator_mergeField
  protoPrefixStep_unchunked_ct1SentEkReceived_mergeField
  protoPrefixStep_unchunked_ct1Sent_mergeField
  protoPrefixStep_unchunked_ct2Sent_mergeField
  protoPrefixStep_unchunked_ekSentCt1Received_mergeField
  protoPrefixStep_unchunked_ekSent_mergeField
  protoPrefixStep_unchunked_headerReceived_mergeField
  protoPrefixStep_unchunked_headerSent_mergeField
  protoPrefixStep_unchunked_keysUnsampled_mergeField
  protoPrefixStep_unchunked_noHeaderReceived_mergeField
  protoPrefixStep_v1State_mergeField
  protoPrefixStep_versionNegotiationPB_mergeField
)
open CryptoVerification.SpqrV1.Top.StateSize (optRaw)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5b (poolAllocSlots6400)
open LibsignalBinary.Proofs.Spqr.PoolAlloc4b1 (
  bytesFreshPoolPhys bytesFreshPoolSlots6400 decodeVarint_encodeVarint
  encodeBoolField_append encodeBytesField_append encodeInt32Field_append
  encodeMessage_append encodeOptMessage_append encodeRepeatedBytes_cons_append
  encodeRepeatedMessage_cons_append encodeUint32Field_append encodeUint64Field_append
  mergeBytes_encodeVarint peel_key polyGrowStepPhys polyGrowStepSlots6400
  repeatedBytesPoolPhys repeatedBytesPoolSlots6400
)
open LibsignalBinary.Proofs.Spqr.PoolAlloc4b (
  InnerStateSlicesOk PqStateCanonicalOk authPoolPhys authPoolSlots6400
  chainEpochPoolPhys chainEpochPoolSlots6400 chainLinksPoolPhys chainLinksPoolSlots6400
  chainPoolPhys chainPoolSlots6400 epochDirPoolPhys epochDirPoolSlots6400
  innerStatePoolPhys innerStatePoolSlots6400 polyDecPoolPhys polyDecPoolSlots6400
  polyEncPoolPhys polyEncPoolSlots6400 pqStatePoolPhys pqStatePoolSlots6400
  ucCt1SentPoolPhys ucCt1SentPoolSlots6400 ucEkSentCt1RecvPoolPhys ucEkSentCt1RecvPoolSlots6400
  v1PoolPhys v1PoolSlots6400 vnPoolPhys vnPoolSlots6400
)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (
  bytesMergeCanonPhys bytesMergeCanonSlots mergeLoopCanon mergeLoopCanon_step_some
  mergeLoopCanon_to_bin mergeMsgCanon
)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (
  authStepCanon chainEpochStepCanon chainParamsStepCanon chainStepCanon
  chunkedC2SStepCanon chunkedCAStepCanon chunkedCRStepCanon chunkedCSStepCanon
  chunkedERCSStepCanon chunkedESCRStepCanon chunkedHRStepCanon chunkedHSStepCanon
  chunkedKSStepCanon chunkedKUStepCanon chunkedNHRStepCanon epochDirStepCanon
  polyDecStepCanon polyEncStepCanon pqRatchetStepCanon ucCt1SentEkRecvStepCanon
  ucCt1SentStepCanon ucCt2SentStepCanon ucEkSentCt1RecvStepCanon ucEkSentStepCanon
  ucHeaderRecvStepCanon ucHeaderSentStepCanon ucKeysUnsampledStepCanon
  ucNoHeaderRecvStepCanon v1StateStepCanon vnStepCanon
)

/-! ## 1. Generic Canonical Step & Field Combinators -/

private theorem mergeLoopCanon_base {M F : Type}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {sc : F → M → BitVec 32 → WireType → List (BitVec 8) → Option (F × Nat × Nat)}
    (f : F) (m : M) (tail : List (BitVec 8)) (d : Nat) :
    mergeLoopCanon mf sc (tail.length - tail.length) f m tail tail.length d = some (f, 0, 0) := by
  rw [mergeLoopCanon.eq_def]; simp

private theorem takeExact_append_self :
    ∀ (s a : List (BitVec 8)), takeExact s.length (s ++ a) = .ok (s, a)
  | [], _ => rfl
  | _ :: xs, a => by simp [takeExact, takeExact_append_self xs a, Bind.bind, Except.bind]

private theorem mergeMsgCanon_and_msg_of_loop {M F : Type}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {sc : F → M → BitVec 32 → WireType → List (BitVec 8) → Option (F × Nat × Nat)}
    (hmf : ∀ m tag wt d, ProtoPrefixStep (fun bs => mf m tag wt bs d))
    {f0 finF : F} {m0 : M} {sub tail : List (BitVec 8)} {d cp cs : Nat}
    (hlen : sub.length < 2 ^ 64)
    (hloop : mergeLoopCanon mf sc ((sub ++ tail).length - tail.length) f0 m0 (sub ++ tail) tail.length d =
      some (finF, cp, cs)) :
    let payload := encodeVarint (BitVec.ofNat 64 sub.length) ++ (sub ++ tail)
    mergeMsgCanon mf sc .lengthDelimited f0 m0 payload (d + 1) = some (finF, cp, cs) ∧
    ∃ mFinal, mergeMessage mf .lengthDelimited m0 payload (d + 1) = .ok (mFinal, tail) := by
  have hsub_len : (sub ++ tail).length - tail.length = sub.length := by
    simp only [List.length_append]; omega
  have hbv : (BitVec.ofNat 64 sub.length).toNat = sub.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen]
  have hdv := decodeVarint_encodeVarint (BitVec.ofNat 64 sub.length) (sub ++ tail)
  rw [hsub_len] at hloop
  refine ⟨?_, ?_⟩
  · unfold mergeMsgCanon
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, hdv, Except.toOption, hbv, List.length_append,
      show ¬ (sub.length + tail.length < sub.length) by omega,
      show sub.length + tail.length - sub.length = tail.length by omega,
      Nat.add_sub_cancel]
    exact hloop
  · obtain ⟨mFinal, hbin⟩ := mergeLoopCanon_to_bin sub.length f0 finF m0 (sub ++ tail) tail.length d cp cs hloop
    have hfl_opt := (mergeLoopBin_append_eq hmf sub.length sub tail sub.length m0 d
      (Nat.le_refl _) (Nat.le_refl _)).symm.trans hbin
    rcases hfl : CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop mf sub.length m0 sub d with _ | m'
    · rw [hfl] at hfl_opt; nomatch hfl_opt
    · refine ⟨m', ?_⟩
      unfold mergeMessage checkWireType
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind,
        hdv, hbv, takeExact_append_self, hfl]

private theorem mergeLoopCanon_step_key {M F : Type}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {sc : F → M → BitVec 32 → WireType → List (BitVec 8) → Option (F × Nat × Nat)}
    (hmf : ∀ m tag wt d, ProtoPrefixStep (fun bs => mf m tag wt bs d))
    {curF nextF finF : F} {curM nextM : M} {tag : BitVec 32} {wt : WireType}
    {body rest tail : List (BitVec 8)} {d cp cs rp rs : Nat}
    (ht1 : 1 ≤ tag.toNat) (ht2 : tag.toNat < 2 ^ 29) (hle : tail.length ≤ body.length)
    (hsc : sc curF curM tag wt body = some (nextF, cp, cs))
    (hstep : mf curM tag wt body d = .ok (nextM, rest))
    (hnext : mergeLoopCanon mf sc (rest.length - tail.length) nextF nextM rest tail.length d =
      some (finF, rp, rs)) :
    mergeLoopCanon mf sc ((encodeKey tag wt ++ body).length - tail.length)
      curF curM (encodeKey tag wt ++ body) tail.length d =
      some (finF, cp + rp, cs + rs) := by
  have hdk := (peel_key tag wt body ht1 ht2).2
  have hk_pos : 0 < (encodeKey tag wt).length := by
    have := CryptoVerification.SpqrV1.Prost.MessageMerge.decodeKey_length_lt hdk
    simp only [List.length_append] at this; omega
  exact mergeLoopCanon_step_some hmf
    (by simp only [List.length_append]; omega) hdk hsc hstep hnext

private theorem mergeUint32_encode (v : BitVec 32) (rest : List (BitVec 8)) :
    mergeUint32 .varint (encodeVarint (v.zeroExtend 64) ++ rest) = .ok (v, rest) := by
  unfold mergeUint32 checkWireType
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind,
    decodeVarint_encodeVarint]
  have htr : (v.zeroExtend 64).truncate 32 = v := by
    apply BitVec.eq_of_toNat_eq
    have hv := v.isLt
    change ((v.setWidth 64).setWidth 32).toNat = v.toNat
    simp only [BitVec.toNat_setWidth]; omega
  rw [htr]

private theorem mergeInt32_encode (v : BitVec 32) (rest : List (BitVec 8)) :
    mergeInt32 .varint (encodeVarint (v.signExtend 64) ++ rest) = .ok (v, rest) := by
  unfold mergeInt32 checkWireType
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind,
    decodeVarint_encodeVarint]
  have htr : (v.signExtend 64).truncate 32 = v := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    change ((v.signExtend 64).setWidth 32).getLsbD i = v.getLsbD i
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
    simp [hi, show i < 64 by omega]
  rw [htr]

private theorem mergeUint64_encode (v : BitVec 64) (rest : List (BitVec 8)) :
    mergeUint64 .varint (encodeVarint v ++ rest) = .ok (v, rest) := by
  unfold mergeUint64 checkWireType
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind,
    decodeVarint_encodeVarint]

private theorem mergeBool_encode_true (rest : List (BitVec 8)) :
    mergeBool .varint (encodeVarint 1#64 ++ rest) = .ok (true, rest) := by
  unfold mergeBool checkWireType
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind,
    decodeVarint_encodeVarint]
  rfl

private theorem bytesMergeCanon_encode (v rest : List (BitVec 8)) (hv : v.length < 2 ^ 64) :
    bytesMergeCanonPhys .lengthDelimited (encodeVarint (BitVec.ofNat 64 v.length) ++ (v ++ rest)) =
      bytesFreshPoolPhys v.length ∧
    bytesMergeCanonSlots .lengthDelimited (encodeVarint (BitVec.ofNat 64 v.length) ++ (v ++ rest)) =
      bytesFreshPoolSlots6400 v.length := by
  have hmb := mergeBytes_encodeVarint v rest hv
  simp only [bytesMergeCanonPhys, bytesMergeCanonSlots, hmb, and_self]

private theorem len_le_append {α : Type} (xs tail : List α) : tail.length ≤ (xs ++ tail).length := by
  simp only [List.length_append]; omega

private theorem len_lt_of_encodeOptMessage {N : Type} (enc : N → List (BitVec 8))
    (tag : BitVec 32) {n : N}
    (h : (encodeOptMessage enc tag (some n)).length < 2 ^ 64) :
    (enc n).length < 2 ^ 64 := by
  simp only [encodeOptMessage, encodeMessage, List.length_append] at h; omega

private theorem optRaw_zero {α : Type} (o : Option α) : optRaw (fun _ => 0) o = 0 := by
  cases o <;> rfl

private theorem len_lt_of_encodeBytesField (tag : BitVec 32) {v : List (BitVec 8)}
    (h : (encodeBytesField tag v).length < 2 ^ 64) :
    v.length < 2 ^ 64 := by
  have ha := encodeBytesField_append tag v []
  simp only [List.append_nil] at ha
  rw [ha] at h
  split at h
  · next hnil => rw [hnil]; simp
  · simp only [List.length_append] at h; omega

/-- Generic step combinator for a zero-cost scalar field (`u32`, `i32`, `u64`, `bool`). -/
private theorem step_scalar {M F : Type}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {sc : F → M → BitVec 32 → WireType → List (BitVec 8) → Option (F × Nat × Nat)}
    (hmf : ∀ m tag wt d, ProtoPrefixStep (fun bs => mf m tag wt bs d))
    {tag : BitVec 32} (ht1 : 1 ≤ tag.toNat) (ht2 : tag.toNat < 2 ^ 29)
    {isDef : Prop} [Decidable isDef] {enc val rest tail : List (BitVec 8)}
    {f0 : F} {m0 : M} {d rp rs : Nat}
    (henc : enc ++ rest = if isDef then rest else encodeKey tag .varint ++ (val ++ rest))
    (hle : tail.length ≤ rest.length)
    (hsc : ¬ isDef → sc f0 m0 tag .varint (val ++ rest) = some (f0, 0, 0))
    (hstep : ¬ isDef → ∃ m1, mf m0 tag .varint (val ++ rest) d = .ok (m1, rest) ∧
      ∃ finF, mergeLoopCanon mf sc (rest.length - tail.length) f0 m1 rest tail.length d = some (finF, rp, rs))
    (hdef : isDef → ∃ finF, mergeLoopCanon mf sc (rest.length - tail.length) f0 m0 rest tail.length d = some (finF, rp, rs)) :
    ∃ finF, mergeLoopCanon mf sc ((enc ++ rest).length - tail.length) f0 m0 (enc ++ rest) tail.length d =
      some (finF, rp, rs) := by
  rw [henc]; split
  · next h => exact hdef h
  · next h =>
    obtain ⟨m1, hm1, finF, hnext⟩ := hstep h
    have hkey := mergeLoopCanon_step_key hmf ht1 ht2
      (Nat.le_trans hle (len_le_append val rest)) (hsc h) hm1 hnext
    exact ⟨finF, by simpa [Nat.zero_add] using hkey⟩

/-- Generic step combinator for a fresh `bytes` field. -/
private theorem step_bytes {M F : Type}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {sc : F → M → BitVec 32 → WireType → List (BitVec 8) → Option (F × Nat × Nat)}
    (hmf : ∀ m tag wt d, ProtoPrefixStep (fun bs => mf m tag wt bs d))
    {tag : BitVec 32} (ht1 : 1 ≤ tag.toNat) (ht2 : tag.toNat < 2 ^ 29)
    {f0 f1 : F} {m0 : M} {v rest tail : List (BitVec 8)} {d rp rs : Nat}
    (hv : v.length < 2 ^ 64) (hle : tail.length ≤ rest.length)
    (hsc : let body := encodeVarint (BitVec.ofNat 64 v.length) ++ (v ++ rest)
      mergeBytes .lengthDelimited body = .ok (v, rest) →
      bytesMergeCanonPhys .lengthDelimited body = bytesFreshPoolPhys v.length →
      bytesMergeCanonSlots .lengthDelimited body = bytesFreshPoolSlots6400 v.length →
      sc f0 m0 tag .lengthDelimited body = some (f1, bytesFreshPoolPhys v.length, bytesFreshPoolSlots6400 v.length))
    (hstep : let body := encodeVarint (BitVec.ofNat 64 v.length) ++ (v ++ rest)
      mergeBytes .lengthDelimited body = .ok (v, rest) →
      ∃ m1, mf m0 tag .lengthDelimited body d = .ok (m1, rest) ∧
        ∃ finF, mergeLoopCanon mf sc (rest.length - tail.length) f1 m1 rest tail.length d = some (finF, rp, rs))
    (hnil : v = [] → ∃ finF, mergeLoopCanon mf sc (rest.length - tail.length) f0 m0 rest tail.length d = some (finF, rp, rs)) :
    ∃ finF, mergeLoopCanon mf sc ((encodeBytesField tag v ++ rest).length - tail.length)
      f0 m0 (encodeBytesField tag v ++ rest) tail.length d =
      some (finF, bytesFreshPoolPhys v.length + rp, bytesFreshPoolSlots6400 v.length + rs) := by
  rw [encodeBytesField_append]; split
  · next h =>
    obtain ⟨finF, hnext⟩ := hnil h
    rw [h]; exact ⟨finF, by simpa [bytesFreshPoolPhys, bytesFreshPoolSlots6400] using hnext⟩
  · have hmb := mergeBytes_encodeVarint v rest hv
    have ⟨hp, hs⟩ := bytesMergeCanon_encode v rest hv
    obtain ⟨m1, hm1, finF, hnext⟩ := hstep hmb
    exact ⟨finF, mergeLoopCanon_step_key hmf ht1 ht2
      (Nat.le_trans hle (Nat.le_trans (len_le_append v rest) (len_le_append _ _)))
      (hsc hmb hp hs) hm1 hnext⟩

/-- Generic step combinator for an optional sub-message field. -/
private theorem step_optMsg {M FM N FN : Type} [Inhabited N]
    {mfM : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {scM : FM → M → BitVec 32 → WireType → List (BitVec 8) → Option (FM × Nat × Nat)}
    {mfN : N → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (N × List (BitVec 8))}
    {scN : FN → N → BitVec 32 → WireType → List (BitVec 8) → Option (FN × Nat × Nat)}
    {encN : N → List (BitVec 8)} {costP costS : N → Nat}
    (hmfM : ∀ m tag wt d, ProtoPrefixStep (fun bs => mfM m tag wt bs d))
    (hmfN : ∀ n tag wt d, ProtoPrefixStep (fun bs => mfN n tag wt bs d))
    {tag : BitVec 32} (ht1 : 1 ≤ tag.toNat) (ht2 : tag.toNat < 2 ^ 29)
    {d : Nat} {f0M : FM} {f0N : FN} {curM : M} {opt : Option N} {rest tail : List (BitVec 8)} {rp rs : Nat}
    (hle : tail.length ≤ rest.length)
    (hsub : ∀ n, opt = some n →
      (encN n).length < 2 ^ 64 ∧
      ∃ finN, mergeLoopCanon mfN scN ((encN n ++ rest).length - rest.length)
        f0N default (encN n ++ rest) rest.length d = some (finN, costP n, costS n))
    (hsc : ∀ n payload finN, opt = some n →
      mergeMsgCanon mfN scN .lengthDelimited f0N default payload (d + 1) = some (finN, costP n, costS n) →
      scM f0M curM tag .lengthDelimited payload = some (f0M, costP n, costS n))
    (hstep : ∀ n payload n', opt = some n →
      mergeMessage mfN .lengthDelimited default payload (d + 1) = .ok (n', rest) →
      ∃ nextM, mfM curM tag .lengthDelimited payload (d + 1) = .ok (nextM, rest) ∧
        ∃ finM, mergeLoopCanon mfM scM (rest.length - tail.length) f0M nextM rest tail.length (d + 1) =
          some (finM, rp, rs))
    (hnone : opt = none →
      ∃ finM, mergeLoopCanon mfM scM (rest.length - tail.length) f0M curM rest tail.length (d + 1) =
        some (finM, rp, rs)) :
    ∃ finM, mergeLoopCanon mfM scM ((encodeOptMessage encN tag opt ++ rest).length - tail.length)
      f0M curM (encodeOptMessage encN tag opt ++ rest) tail.length (d + 1) =
      some (finM, optRaw costP opt + rp, optRaw costS opt + rs) := by
  rw [encodeOptMessage_append]
  cases opt with
  | none =>
    obtain ⟨finM, h⟩ := hnone rfl
    exact ⟨finM, by simpa [optRaw] using h⟩
  | some n =>
    obtain ⟨hn_len, finN, hloopN⟩ := hsub n rfl
    obtain ⟨hmsgN, n', hmerN⟩ := mergeMsgCanon_and_msg_of_loop hmfN hn_len hloopN
    obtain ⟨nextM, hmf_step, finM, hnext⟩ := hstep n _ n' rfl hmerN
    dsimp only [optRaw]
    exact ⟨finM, mergeLoopCanon_step_key hmfM ht1 ht2
      (Nat.le_trans hle (Nat.le_trans (len_le_append _ rest) (len_le_append _ _)))
      (hsc n _ finN rfl hmsgN) hmf_step hnext⟩

/-! ## 2. Leaf Messages (`ChainParamsPB`, `ProtoAuthenticator`, `EpochDirectionPB`, `Poly*`) -/

private theorem chainParams_canon (m : ChainParamsPB) (tail : List (BitVec 8)) (d : Nat) :
    ∃ finF, mergeLoopCanon ChainParamsPB.mergeField chainParamsStepCanon
      ((m.encodeRaw ++ tail).length - tail.length) () default (m.encodeRaw ++ tail) tail.length d =
      some (finF, 0, 0) := by
  unfold ChainParamsPB.encodeRaw; rw [List.append_assoc]
  have step2 : ∀ m1 : ChainParamsPB,
      ∃ finF, mergeLoopCanon ChainParamsPB.mergeField chainParamsStepCanon
        ((encodeUint32Field 2#32 m.maxOooKeys ++ tail).length - tail.length)
        () m1 (encodeUint32Field 2#32 m.maxOooKeys ++ tail) tail.length d = some (finF, 0, 0) := fun m1 =>
    step_scalar protoPrefixStep_chainParamsPB_mergeField (by decide) (by decide)
      (encodeUint32Field_append 2#32 m.maxOooKeys tail) (Nat.le_refl _) (fun _ => rfl)
      (fun _ => ⟨{ m1 with maxOooKeys := m.maxOooKeys },
        by simp [ChainParamsPB.mergeField, mergeUint32_encode, Bind.bind, Except.bind],
        (), mergeLoopCanon_base () _ tail d⟩)
      (fun _ => ⟨(), mergeLoopCanon_base () m1 tail d⟩)
  exact step_scalar protoPrefixStep_chainParamsPB_mergeField (by decide) (by decide)
    (encodeUint32Field_append 1#32 m.maxJump _) (len_le_append _ tail) (fun _ => rfl)
    (fun _ => ⟨{ (default : ChainParamsPB) with maxJump := m.maxJump },
      by simp [ChainParamsPB.mergeField, mergeUint32_encode, Bind.bind, Except.bind],
      step2 _⟩)
    (fun _ => step2 default)

private theorem auth_canon (m : ProtoAuthenticator) (tail : List (BitVec 8)) (d : Nat)
    (h1 : m.rootKey.length < 2 ^ 64) (h2 : m.macKey.length < 2 ^ 64) :
    ∃ finF, mergeLoopCanon ProtoAuthenticator.mergeField authStepCanon
      ((m.encodeRaw ++ tail).length - tail.length) (true, true) default
      (m.encodeRaw ++ tail) tail.length d =
      some (finF, authPoolPhys m, authPoolSlots6400 m) := by
  unfold ProtoAuthenticator.encodeRaw authPoolPhys authPoolSlots6400; rw [List.append_assoc]
  have step2 : ∀ (b1 : Bool) (m1 : ProtoAuthenticator),
      ∃ finF, mergeLoopCanon ProtoAuthenticator.mergeField authStepCanon
        ((encodeBytesField 2#32 m.macKey ++ tail).length - tail.length)
        (b1, true) m1 (encodeBytesField 2#32 m.macKey ++ tail) tail.length d =
        some (finF, bytesFreshPoolPhys m.macKey.length, bytesFreshPoolSlots6400 m.macKey.length) := fun b1 m1 => by
    simpa [Nat.add_zero] using step_bytes (f1 := (b1, false)) protoPrefixStep_protoAuthenticator_mergeField
      (by decide) (by decide) h2 (Nat.le_refl _)
      (fun hmb hp hs => by simp [authStepCanon, hmb, hp, hs, Except.toOption])
      (fun hmb => ⟨{ m1 with macKey := m.macKey },
        by simp [ProtoAuthenticator.mergeField, hmb, Bind.bind, Except.bind],
        (b1, false), mergeLoopCanon_base _ _ tail d⟩)
      (fun _ => ⟨(b1, true), mergeLoopCanon_base _ m1 tail d⟩)
  exact step_bytes (f1 := (false, true)) protoPrefixStep_protoAuthenticator_mergeField
    (by decide) (by decide) h1 (len_le_append _ tail)
    (fun hmb hp hs => by simp [authStepCanon, hmb, hp, hs, Except.toOption])
    (fun hmb => ⟨{ (default : ProtoAuthenticator) with rootKey := m.rootKey },
      by simp [ProtoAuthenticator.mergeField, hmb, Bind.bind, Except.bind],
      step2 false _⟩)
    (fun _ => step2 true default)

private theorem epochDir_canon (m : EpochDirectionPB) (tail : List (BitVec 8)) (d : Nat)
    (h1 : m.next.length < 2 ^ 64) (h2 : m.prev.length < 2 ^ 64) :
    ∃ finF, mergeLoopCanon EpochDirectionPB.mergeField epochDirStepCanon
      ((m.encodeRaw ++ tail).length - tail.length) (true, true) default
      (m.encodeRaw ++ tail) tail.length d =
      some (finF, epochDirPoolPhys m, epochDirPoolSlots6400 m) := by
  unfold EpochDirectionPB.encodeRaw epochDirPoolPhys epochDirPoolSlots6400; simp only [List.append_assoc]
  have step3 : ∀ (b1 : Bool) (m2 : EpochDirectionPB),
      ∃ finF, mergeLoopCanon EpochDirectionPB.mergeField epochDirStepCanon
        ((encodeBytesField 3#32 m.prev ++ tail).length - tail.length)
        (b1, true) m2 (encodeBytesField 3#32 m.prev ++ tail) tail.length d =
        some (finF, bytesFreshPoolPhys m.prev.length, bytesFreshPoolSlots6400 m.prev.length) := fun b1 m2 => by
    simpa [Nat.add_zero] using step_bytes (f1 := (b1, false)) protoPrefixStep_epochDirectionPB_mergeField
      (by decide) (by decide) h2 (Nat.le_refl _)
      (fun hmb hp hs => by simp [epochDirStepCanon, hmb, hp, hs, Except.toOption])
      (fun hmb => ⟨{ m2 with prev := m.prev },
        by simp [EpochDirectionPB.mergeField, hmb, Bind.bind, Except.bind],
        (b1, false), mergeLoopCanon_base _ _ tail d⟩)
      (fun _ => ⟨(b1, true), mergeLoopCanon_base _ m2 tail d⟩)
  have step2 : ∀ (m1 : EpochDirectionPB),
      ∃ finF, mergeLoopCanon EpochDirectionPB.mergeField epochDirStepCanon
        ((encodeBytesField 2#32 m.next ++ (encodeBytesField 3#32 m.prev ++ tail)).length - tail.length)
        (true, true) m1 (encodeBytesField 2#32 m.next ++ (encodeBytesField 3#32 m.prev ++ tail)) tail.length d =
        some (finF, bytesFreshPoolPhys m.next.length + bytesFreshPoolPhys m.prev.length,
          bytesFreshPoolSlots6400 m.next.length + bytesFreshPoolSlots6400 m.prev.length) := fun m1 =>
    step_bytes (f1 := (false, true)) protoPrefixStep_epochDirectionPB_mergeField
      (by decide) (by decide) h1 (len_le_append _ tail)
      (fun hmb hp hs => by simp [epochDirStepCanon, hmb, hp, hs, Except.toOption])
      (fun hmb => ⟨{ m1 with next := m.next },
        by simp [EpochDirectionPB.mergeField, hmb, Bind.bind, Except.bind],
        step3 false _⟩)
      (fun _ => step3 true m1)
  exact step_scalar protoPrefixStep_epochDirectionPB_mergeField (by decide) (by decide)
    (encodeUint32Field_append 1#32 m.ctr _) (Nat.le_trans (len_le_append _ tail) (len_le_append _ _))
    (fun _ => rfl)
    (fun _ => ⟨{ (default : EpochDirectionPB) with ctr := m.ctr },
      by simp [EpochDirectionPB.mergeField, mergeUint32_encode, Bind.bind, Except.bind],
      step2 _⟩)
    (fun _ => step2 default)

private theorem repeatedBytes_mem_len_le (tag : BitVec 32) :
    ∀ (vs : List (List (BitVec 8))) (v : List (BitVec 8)),
      v ∈ vs → v.length ≤ (encodeRepeatedBytes tag vs).length
  | [], _, hv => nomatch hv
  | x :: xs, v, hv => by
    rw [show encodeRepeatedBytes tag (x :: xs) =
        encodeKey tag .lengthDelimited ++ (encodeVarint (BitVec.ofNat 64 x.length) ++
          (x ++ encodeRepeatedBytes tag xs)) by
      simpa using encodeRepeatedBytes_cons_append tag x xs []]
    simp only [List.length_append]
    rcases List.mem_cons.mp hv with rfl | htl
    · omega
    · have := repeatedBytes_mem_len_le tag xs v htl; omega

private theorem polyDec_pts_canon (d : Nat) (tail : List (BitVec 8)) :
    ∀ (vs : List (List (BitVec 8))) (m0 : PolynomialDecoder) (rest : List (BitVec 8)) (rp rs : Nat),
      m0.pts.length + vs.length ≤ 16 → (∀ v ∈ vs, v.length < 2 ^ 64) → tail.length ≤ rest.length →
      (∀ m', mergeLoopCanon PolynomialDecoder.mergeField polyDecStepCanon
        (rest.length - tail.length) () m' rest tail.length d = some ((), rp, rs)) →
      mergeLoopCanon PolynomialDecoder.mergeField polyDecStepCanon
        ((encodeRepeatedBytes 3#32 vs ++ rest).length - tail.length)
        () m0 (encodeRepeatedBytes 3#32 vs ++ rest) tail.length d =
        some ((), repeatedBytesPoolPhys m0.pts.length vs + rp,
          repeatedBytesPoolSlots6400 m0.pts.length vs + rs)
  | [], m0, rest, rp, rs, _, _, _, hrest => by
    simpa [repeatedBytesPoolPhys, repeatedBytesPoolSlots6400] using hrest m0
  | v :: vs, m0, rest, rp, rs, hlen, hv_lt, htail, hrest => by
    rw [encodeRepeatedBytes_cons_append]
    have hv := hv_lt v (List.mem_cons_self ..)
    have hmb := mergeBytes_encodeVarint v (encodeRepeatedBytes 3#32 vs ++ rest) hv
    have ⟨hp, hs⟩ := bytesMergeCanon_encode v (encodeRepeatedBytes 3#32 vs ++ rest) hv
    let body := encodeVarint (BitVec.ofNat 64 v.length) ++ (v ++ (encodeRepeatedBytes 3#32 vs ++ rest))
    have ih := polyDec_pts_canon d tail vs { m0 with pts := m0.pts ++ [v] } rest rp rs
      (by simp at hlen ⊢; omega) (fun u hu => hv_lt u (List.mem_cons_of_mem _ hu)) htail hrest
    have hln : ({ m0 with pts := m0.pts ++ [v] } : PolynomialDecoder).pts.length = m0.pts.length + 1 := by simp
    rw [hln] at ih
    have hstep := mergeLoopCanon_step_key protoPrefixStep_polynomialDecoder_mergeField
      (by decide) (by decide)
      (Nat.le_trans htail (Nat.le_trans (len_le_append _ rest) (Nat.le_trans (len_le_append _ _) (len_le_append _ _))))
      (show polyDecStepCanon () m0 3#32 .lengthDelimited body =
          some ((), bytesFreshPoolPhys v.length + polyGrowStepPhys m0.pts.length,
            bytesFreshPoolSlots6400 v.length + polyGrowStepSlots6400 m0.pts.length) by
        simp [polyDecStepCanon, body, show m0.pts.length < 16 by simp at hlen; omega, hmb, Except.toOption, hp, hs])
      (show PolynomialDecoder.mergeField m0 3#32 .lengthDelimited body d =
          .ok ({ m0 with pts := m0.pts ++ [v] }, encodeRepeatedBytes 3#32 vs ++ rest) by
        simp [PolynomialDecoder.mergeField, body, mergeRepeatedBytes, hmb, Bind.bind, Except.bind])
      ih
    rw [hstep]; simp only [repeatedBytesPoolPhys, repeatedBytesPoolSlots6400, Option.some.injEq,
      Prod.mk.injEq, true_and]; constructor <;> omega

private theorem polyDec_canon (m : PolynomialDecoder) (tail : List (BitVec 8)) (d : Nat)
    (hpts : m.pts.length ≤ 16) (hlen : m.encodeRaw.length < 2 ^ 64) :
    ∃ finF, mergeLoopCanon PolynomialDecoder.mergeField polyDecStepCanon
      ((m.encodeRaw ++ tail).length - tail.length) () default (m.encodeRaw ++ tail) tail.length d =
      some (finF, polyDecPoolPhys m, polyDecPoolSlots6400 m) := by
  have hv_lt : ∀ v ∈ m.pts, v.length < 2 ^ 64 := fun v hv => by
    have h1 := repeatedBytes_mem_len_le 3#32 m.pts v hv
    unfold PolynomialDecoder.encodeRaw at hlen; simp only [List.length_append] at hlen; omega
  unfold PolynomialDecoder.encodeRaw polyDecPoolPhys polyDecPoolSlots6400; simp only [List.append_assoc]
  have step4 : ∀ m3 : PolynomialDecoder,
      mergeLoopCanon PolynomialDecoder.mergeField polyDecStepCanon
        ((encodeBoolField 4#32 m.isComplete ++ tail).length - tail.length)
        () m3 (encodeBoolField 4#32 m.isComplete ++ tail) tail.length d = some ((), 0, 0) := fun m3 => by
    rw [encodeBoolField_append]; split
    · have hkey := mergeLoopCanon_step_key protoPrefixStep_polynomialDecoder_mergeField
        (by decide) (by decide) (len_le_append _ tail)
        (show polyDecStepCanon () m3 4#32 .varint (encodeVarint 1#64 ++ tail) = some ((), 0, 0) from rfl)
        (show PolynomialDecoder.mergeField m3 4#32 .varint (encodeVarint 1#64 ++ tail) d =
            .ok ({ m3 with isComplete := true }, tail) by
          simp [PolynomialDecoder.mergeField, mergeBool_encode_true, Bind.bind, Except.bind])
        (mergeLoopCanon_base () { m3 with isComplete := true } tail d)
      simpa [Nat.zero_add] using hkey
    · exact mergeLoopCanon_base () m3 tail d
  have step3 : ∀ m2 : PolynomialDecoder, m2.pts = [] →
      ∃ finF, mergeLoopCanon PolynomialDecoder.mergeField polyDecStepCanon
        ((encodeRepeatedBytes 3#32 m.pts ++ (encodeBoolField 4#32 m.isComplete ++ tail)).length - tail.length)
        () m2 (encodeRepeatedBytes 3#32 m.pts ++ (encodeBoolField 4#32 m.isComplete ++ tail)) tail.length d =
        some (finF, repeatedBytesPoolPhys 0 m.pts, repeatedBytesPoolSlots6400 0 m.pts) := fun m2 hm2 => by
    have h := polyDec_pts_canon d tail m.pts m2 _ 0 0 (by simp [hm2, hpts]) hv_lt (len_le_append _ tail) step4
    exact ⟨(), by simpa [hm2, Nat.add_zero] using h⟩
  have step2 : ∀ m1 : PolynomialDecoder, m1.pts = [] →
      ∃ finF, mergeLoopCanon PolynomialDecoder.mergeField polyDecStepCanon
        ((encodeUint32Field 2#32 m.polys ++ (encodeRepeatedBytes 3#32 m.pts ++
          (encodeBoolField 4#32 m.isComplete ++ tail))).length - tail.length)
        () m1 (encodeUint32Field 2#32 m.polys ++ (encodeRepeatedBytes 3#32 m.pts ++
          (encodeBoolField 4#32 m.isComplete ++ tail))) tail.length d =
        some (finF, repeatedBytesPoolPhys 0 m.pts, repeatedBytesPoolSlots6400 0 m.pts) := fun m1 hm1 =>
    step_scalar protoPrefixStep_polynomialDecoder_mergeField (by decide) (by decide)
      (encodeUint32Field_append 2#32 m.polys _) (Nat.le_trans (len_le_append _ tail) (len_le_append _ _))
      (fun _ => rfl)
      (fun _ => ⟨{ m1 with polys := m.polys },
        by simp [PolynomialDecoder.mergeField, mergeUint32_encode, Bind.bind, Except.bind], step3 _ hm1⟩)
      (fun _ => step3 m1 hm1)
  exact step_scalar protoPrefixStep_polynomialDecoder_mergeField (by decide) (by decide)
    (encodeUint32Field_append 1#32 m.ptsNeeded _)
    (Nat.le_trans (len_le_append _ tail) (Nat.le_trans (len_le_append _ _) (len_le_append _ _)))
    (fun _ => rfl)
    (fun _ => ⟨{ (default : PolynomialDecoder) with ptsNeeded := m.ptsNeeded },
      by simp [PolynomialDecoder.mergeField, mergeUint32_encode, Bind.bind, Except.bind], step2 _ rfl⟩)
    (fun _ => step2 default rfl)

private theorem polyEnc_polys_canon (d : Nat) (tail : List (BitVec 8)) :
    ∀ (vs : List (List (BitVec 8))) (m0 : PolynomialEncoder),
      m0.polys.length + vs.length ≤ 16 → (∀ v ∈ vs, v.length < 2 ^ 64) →
      mergeLoopCanon PolynomialEncoder.mergeField polyEncStepCanon
        ((encodeRepeatedBytes 3#32 vs ++ tail).length - tail.length)
        () m0 (encodeRepeatedBytes 3#32 vs ++ tail) tail.length d =
        some ((), repeatedBytesPoolPhys m0.polys.length vs, repeatedBytesPoolSlots6400 m0.polys.length vs)
  | [], m0, _, _ => by simpa [repeatedBytesPoolPhys, repeatedBytesPoolSlots6400] using mergeLoopCanon_base () m0 tail d
  | v :: vs, m0, hlen, hv_lt => by
    rw [encodeRepeatedBytes_cons_append]
    have hv := hv_lt v (List.mem_cons_self ..)
    have hmb := mergeBytes_encodeVarint v (encodeRepeatedBytes 3#32 vs ++ tail) hv
    have ⟨hp, hs⟩ := bytesMergeCanon_encode v (encodeRepeatedBytes 3#32 vs ++ tail) hv
    let body := encodeVarint (BitVec.ofNat 64 v.length) ++ (v ++ (encodeRepeatedBytes 3#32 vs ++ tail))
    have ih := polyEnc_polys_canon d tail vs { m0 with polys := m0.polys ++ [v] }
      (by simp at hlen ⊢; omega) (fun u hu => hv_lt u (List.mem_cons_of_mem _ hu))
    have hln : ({ m0 with polys := m0.polys ++ [v] } : PolynomialEncoder).polys.length = m0.polys.length + 1 := by simp
    rw [hln] at ih
    have hstep := mergeLoopCanon_step_key protoPrefixStep_polynomialEncoder_mergeField
      (by decide) (by decide)
      (Nat.le_trans (len_le_append _ tail) (Nat.le_trans (len_le_append _ _) (len_le_append _ _)))
      (show polyEncStepCanon () m0 3#32 .lengthDelimited body =
          some ((), bytesFreshPoolPhys v.length + polyGrowStepPhys m0.polys.length,
            bytesFreshPoolSlots6400 v.length + polyGrowStepSlots6400 m0.polys.length) by
        simp [polyEncStepCanon, body, show m0.polys.length < 16 by simp at hlen; omega, hmb, Except.toOption, hp, hs])
      (show PolynomialEncoder.mergeField m0 3#32 .lengthDelimited body d =
          .ok ({ m0 with polys := m0.polys ++ [v] }, encodeRepeatedBytes 3#32 vs ++ tail) by
        simp [PolynomialEncoder.mergeField, body, mergeRepeatedBytes, hmb, Bind.bind, Except.bind])
      ih
    rw [hstep]; simp only [repeatedBytesPoolPhys, repeatedBytesPoolSlots6400, Option.some.injEq,
      Prod.mk.injEq, true_and]; constructor <;> omega

private theorem polyEnc_pts_canon (d : Nat) (tail : List (BitVec 8)) :
    ∀ (vs : List (List (BitVec 8))) (m0 : PolynomialEncoder) (rest : List (BitVec 8)) (rp rs : Nat),
      m0.pts.length + vs.length ≤ 16 → (∀ v ∈ vs, v.length < 2 ^ 64) → tail.length ≤ rest.length →
      (∀ m', m'.polys = m0.polys →
        mergeLoopCanon PolynomialEncoder.mergeField polyEncStepCanon
          (rest.length - tail.length) () m' rest tail.length d = some ((), rp, rs)) →
      mergeLoopCanon PolynomialEncoder.mergeField polyEncStepCanon
        ((encodeRepeatedBytes 2#32 vs ++ rest).length - tail.length)
        () m0 (encodeRepeatedBytes 2#32 vs ++ rest) tail.length d =
        some ((), repeatedBytesPoolPhys m0.pts.length vs + rp, repeatedBytesPoolSlots6400 m0.pts.length vs + rs)
  | [], m0, rest, rp, rs, _, _, _, hrest => by
    simpa [repeatedBytesPoolPhys, repeatedBytesPoolSlots6400] using hrest m0 rfl
  | v :: vs, m0, rest, rp, rs, hlen, hv_lt, htail, hrest => by
    rw [encodeRepeatedBytes_cons_append]
    have hv := hv_lt v (List.mem_cons_self ..)
    have hmb := mergeBytes_encodeVarint v (encodeRepeatedBytes 2#32 vs ++ rest) hv
    have ⟨hp, hs⟩ := bytesMergeCanon_encode v (encodeRepeatedBytes 2#32 vs ++ rest) hv
    let body := encodeVarint (BitVec.ofNat 64 v.length) ++ (v ++ (encodeRepeatedBytes 2#32 vs ++ rest))
    have ih := polyEnc_pts_canon d tail vs { m0 with pts := m0.pts ++ [v] } rest rp rs
      (by simp at hlen ⊢; omega) (fun u hu => hv_lt u (List.mem_cons_of_mem _ hu)) htail (fun m' hp' => hrest m' hp')
    have hln : ({ m0 with pts := m0.pts ++ [v] } : PolynomialEncoder).pts.length = m0.pts.length + 1 := by simp
    rw [hln] at ih
    have hstep := mergeLoopCanon_step_key protoPrefixStep_polynomialEncoder_mergeField
      (by decide) (by decide)
      (Nat.le_trans htail (Nat.le_trans (len_le_append _ rest) (Nat.le_trans (len_le_append _ _) (len_le_append _ _))))
      (show polyEncStepCanon () m0 2#32 .lengthDelimited body =
          some ((), bytesFreshPoolPhys v.length + polyGrowStepPhys m0.pts.length,
            bytesFreshPoolSlots6400 v.length + polyGrowStepSlots6400 m0.pts.length) by
        simp [polyEncStepCanon, body, show m0.pts.length < 16 by simp at hlen; omega, hmb, Except.toOption, hp, hs])
      (show PolynomialEncoder.mergeField m0 2#32 .lengthDelimited body d =
          .ok ({ m0 with pts := m0.pts ++ [v] }, encodeRepeatedBytes 2#32 vs ++ rest) by
        simp [PolynomialEncoder.mergeField, body, mergeRepeatedBytes, hmb, Bind.bind, Except.bind])
      ih
    rw [hstep]; simp only [repeatedBytesPoolPhys, repeatedBytesPoolSlots6400, Option.some.injEq,
      Prod.mk.injEq, true_and]; constructor <;> omega

private theorem polyEnc_canon (m : PolynomialEncoder) (tail : List (BitVec 8)) (d : Nat)
    (hpts : m.pts.length ≤ 16) (hpol : m.polys.length ≤ 16) (hlen : m.encodeRaw.length < 2 ^ 64) :
    ∃ finF, mergeLoopCanon PolynomialEncoder.mergeField polyEncStepCanon
      ((m.encodeRaw ++ tail).length - tail.length) () default (m.encodeRaw ++ tail) tail.length d =
      some (finF, polyEncPoolPhys m, polyEncPoolSlots6400 m) := by
  have hpts_lt : ∀ v ∈ m.pts, v.length < 2 ^ 64 := fun v hv => by
    have h1 := repeatedBytes_mem_len_le 2#32 m.pts v hv
    unfold PolynomialEncoder.encodeRaw at hlen; simp only [List.length_append] at hlen; omega
  have hpol_lt : ∀ v ∈ m.polys, v.length < 2 ^ 64 := fun v hv => by
    have h1 := repeatedBytes_mem_len_le 3#32 m.polys v hv
    unfold PolynomialEncoder.encodeRaw at hlen; simp only [List.length_append] at hlen; omega
  unfold PolynomialEncoder.encodeRaw polyEncPoolPhys polyEncPoolSlots6400; simp only [List.append_assoc]
  have step2 : ∀ m1 : PolynomialEncoder, m1.pts = [] → m1.polys = [] →
      ∃ finF, mergeLoopCanon PolynomialEncoder.mergeField polyEncStepCanon
        ((encodeRepeatedBytes 2#32 m.pts ++ (encodeRepeatedBytes 3#32 m.polys ++ tail)).length - tail.length)
        () m1 (encodeRepeatedBytes 2#32 m.pts ++ (encodeRepeatedBytes 3#32 m.polys ++ tail)) tail.length d =
        some (finF, repeatedBytesPoolPhys 0 m.pts + repeatedBytesPoolPhys 0 m.polys,
          repeatedBytesPoolSlots6400 0 m.pts + repeatedBytesPoolSlots6400 0 m.polys) := fun m1 h1 h2 => by
    have h := polyEnc_pts_canon d tail m.pts m1 _ _ _ (by simp [h1, hpts]) hpts_lt
      (len_le_append _ tail) (fun m' hp' => by
        simpa [hp', h2] using polyEnc_polys_canon d tail m.polys m' (by simp [hp', h2, hpol]) hpol_lt)
    exact ⟨(), by simpa [h1] using h⟩
  exact step_scalar protoPrefixStep_polynomialEncoder_mergeField (by decide) (by decide)
    (encodeUint32Field_append 1#32 m.idx _) (Nat.le_trans (len_le_append _ tail) (len_le_append _ _))
    (fun _ => rfl)
    (fun _ => ⟨{ (default : PolynomialEncoder) with idx := m.idx },
      by simp [PolynomialEncoder.mergeField, mergeUint32_encode, Bind.bind, Except.bind], step2 _ rfl rfl⟩)
    (fun _ => step2 default rfl rfl)

/-! ## 3. All 9 `Unchunked` Messages -/

private theorem auth_sub_canon (a : Option ProtoAuthenticator) (rest : List (BitVec 8))
    (hlen : (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 a).length < 2 ^ 64) :
    ∀ au, a = some au →
      au.encodeRaw.length < 2 ^ 64 ∧
      ∃ finF, mergeLoopCanon ProtoAuthenticator.mergeField authStepCanon
        ((au.encodeRaw ++ rest).length - rest.length) (true, true) default (au.encodeRaw ++ rest) rest.length 96 =
        some (finF, authPoolPhys au, authPoolSlots6400 au) := by
  intro au hau; rw [hau] at hlen
  have h1 := len_lt_of_encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 hlen
  have h2 := h1; unfold ProtoAuthenticator.encodeRaw at h2; simp only [List.length_append] at h2
  exact ⟨h1, auth_canon au rest 96 (len_lt_of_encodeBytesField 1#32 (by omega)) (len_lt_of_encodeBytesField 2#32 (by omega))⟩

/-- Shared prefix (`epoch` + `auth`) combinator for all 9 `V1State.Unchunked.*` structs. -/
private theorem uc_epoch_auth {M FM : Type}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {sc : FM → M → BitVec 32 → WireType → List (BitVec 8) → Option (FM × Nat × Nat)}
    (hmf : ∀ m tag wt d, ProtoPrefixStep (fun bs => mf m tag wt bs d))
    {f0 : FM} {m0 : M} {epoch : BitVec 64} {auth : Option ProtoAuthenticator}
    {rest tail : List (BitVec 8)} {rp rs : Nat}
    (hlen : (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 auth).length < 2 ^ 64)
    (hle : tail.length ≤ rest.length)
    (hsc1 : sc f0 m0 1#32 .varint (encodeVarint epoch ++ (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 auth ++ rest)) =
      some (f0, 0, 0))
    (hstep1 : ∃ m1, mf m0 1#32 .varint
        (encodeVarint epoch ++ (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 auth ++ rest)) 97 =
        .ok (m1, encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 auth ++ rest) ∧
      (∀ au payload finA, auth = some au →
        mergeMsgCanon ProtoAuthenticator.mergeField authStepCanon .lengthDelimited (true, true) default payload 97 =
          some (finA, authPoolPhys au, authPoolSlots6400 au) →
        sc f0 m1 2#32 .lengthDelimited payload = some (f0, authPoolPhys au, authPoolSlots6400 au)) ∧
      (∀ au payload a', auth = some au →
        mergeMessage ProtoAuthenticator.mergeField .lengthDelimited default payload 97 = .ok (a', rest) →
        ∃ m2, mf m1 2#32 .lengthDelimited payload 97 = .ok (m2, rest) ∧
          ∃ finM, mergeLoopCanon mf sc (rest.length - tail.length) f0 m2 rest tail.length 97 = some (finM, rp, rs)) ∧
      (auth = none → ∃ finM, mergeLoopCanon mf sc (rest.length - tail.length) f0 m1 rest tail.length 97 = some (finM, rp, rs)))
    (hdef_sc2 : ∀ au payload finA, auth = some au →
      mergeMsgCanon ProtoAuthenticator.mergeField authStepCanon .lengthDelimited (true, true) default payload 97 =
        some (finA, authPoolPhys au, authPoolSlots6400 au) →
      sc f0 m0 2#32 .lengthDelimited payload = some (f0, authPoolPhys au, authPoolSlots6400 au))
    (hdef_step2 : ∀ au payload a', auth = some au →
      mergeMessage ProtoAuthenticator.mergeField .lengthDelimited default payload 97 = .ok (a', rest) →
      ∃ m2, mf m0 2#32 .lengthDelimited payload 97 = .ok (m2, rest) ∧
        ∃ finM, mergeLoopCanon mf sc (rest.length - tail.length) f0 m2 rest tail.length 97 = some (finM, rp, rs))
    (hdef_none : auth = none →
      ∃ finM, mergeLoopCanon mf sc (rest.length - tail.length) f0 m0 rest tail.length 97 = some (finM, rp, rs)) :
    ∃ finM, mergeLoopCanon mf sc
      ((encodeUint64Field 1#32 epoch ++ (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 auth ++ rest)).length - tail.length)
      f0 m0 (encodeUint64Field 1#32 epoch ++ (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 auth ++ rest)) tail.length 97 =
      some (finM, optRaw authPoolPhys auth + rp, optRaw authPoolSlots6400 auth + rs) :=
  step_scalar hmf (by decide) (by decide) (encodeUint64Field_append 1#32 epoch _)
    (Nat.le_trans hle (len_le_append _ rest)) (fun _ => hsc1)
    (fun _ => by
      obtain ⟨m1, hm1, hsc2, hst2, hn2⟩ := hstep1
      exact ⟨m1, hm1, step_optMsg hmf protoPrefixStep_protoAuthenticator_mergeField
        (by decide) (by decide) (d := 96) hle (auth_sub_canon auth rest hlen) hsc2 hst2 hn2⟩)
    (fun _ => step_optMsg hmf protoPrefixStep_protoAuthenticator_mergeField
      (by decide) (by decide) (d := 96) hle (auth_sub_canon auth rest hlen) hdef_sc2 hdef_step2 hdef_none)

private theorem uc_epoch_auth_simple {M FM : Type}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {sc : FM → M → BitVec 32 → WireType → List (BitVec 8) → Option (FM × Nat × Nat)}
    (hmf : ∀ m tag wt d, ProtoPrefixStep (fun bs => mf m tag wt bs d))
    {f0 : FM} {m0 : M} {epoch : BitVec 64} {auth : Option ProtoAuthenticator}
    {rest tail : List (BitVec 8)} {rp rs : Nat} {P : M → Prop}
    (hlen : (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 auth).length < 2 ^ 64)
    (hle : tail.length ≤ rest.length) (hp0 : P m0)
    (hsc1 : sc f0 m0 1#32 .varint (encodeVarint epoch ++ (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 auth ++ rest)) =
      some (f0, 0, 0))
    (hm1 : ∃ m1, P m1 ∧ mf m0 1#32 .varint
      (encodeVarint epoch ++ (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 auth ++ rest)) 97 =
      .ok (m1, encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 auth ++ rest))
    (hsc2 : ∀ m, P m → ∀ au payload finA, auth = some au →
      mergeMsgCanon ProtoAuthenticator.mergeField authStepCanon .lengthDelimited (true, true) default payload 97 =
        some (finA, authPoolPhys au, authPoolSlots6400 au) →
      sc f0 m 2#32 .lengthDelimited payload = some (f0, authPoolPhys au, authPoolSlots6400 au))
    (hm2 : ∀ m, P m → ∀ au payload a', auth = some au →
      mergeMessage ProtoAuthenticator.mergeField .lengthDelimited default payload 97 = .ok (a', rest) →
      ∃ m2, mf m 2#32 .lengthDelimited payload 97 = .ok (m2, rest) ∧
        ∃ finM, mergeLoopCanon mf sc (rest.length - tail.length) f0 m2 rest tail.length 97 = some (finM, rp, rs))
    (hcont : ∀ m, P m →
      ∃ finM, mergeLoopCanon mf sc (rest.length - tail.length) f0 m rest tail.length 97 = some (finM, rp, rs)) :
    ∃ finM, mergeLoopCanon mf sc
      ((encodeUint64Field 1#32 epoch ++ (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 auth ++ rest)).length - tail.length)
      f0 m0 (encodeUint64Field 1#32 epoch ++ (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 auth ++ rest)) tail.length 97 =
      some (finM, optRaw authPoolPhys auth + rp, optRaw authPoolSlots6400 auth + rs) := by
  obtain ⟨m1, hp1, hmf1⟩ := hm1
  exact uc_epoch_auth hmf hlen hle hsc1
    ⟨m1, hmf1, hsc2 m1 hp1, hm2 m1 hp1, fun _ => hcont m1 hp1⟩
    (hsc2 m0 hp0) (hm2 m0 hp0) (fun _ => hcont m0 hp0)

private theorem ucKeysUnsampled_canon (m : V1State.Unchunked.KeysUnsampled) (tail : List (BitVec 8))
    (hlen : m.encodeRaw.length < 2 ^ 64) :
    ∃ finF, mergeLoopCanon V1State.Unchunked.KeysUnsampled.mergeField ucKeysUnsampledStepCanon
      ((m.encodeRaw ++ tail).length - tail.length) () default (m.encodeRaw ++ tail) tail.length 97 =
      some (finF, optRaw authPoolPhys m.auth, optRaw authPoolSlots6400 m.auth) := by
  unfold V1State.Unchunked.KeysUnsampled.encodeRaw at hlen ⊢; simp only [List.length_append] at hlen; rw [List.append_assoc]
  simpa [Nat.add_zero] using uc_epoch_auth_simple (P := fun x : V1State.Unchunked.KeysUnsampled => x.auth = none)
    protoPrefixStep_unchunked_keysUnsampled_mergeField (by omega) (Nat.le_refl _) rfl rfl
    ⟨{ (default : V1State.Unchunked.KeysUnsampled) with epoch := m.epoch }, rfl,
      by simp [V1State.Unchunked.KeysUnsampled.mergeField, mergeUint64_encode, Bind.bind, Except.bind]⟩
    (fun _ hx _ _ _ _ h => by simp [ucKeysUnsampledStepCanon, hx, h])
    (fun x hx _ _ a' _ h => ⟨{ x with auth := some a' },
      by simp [V1State.Unchunked.KeysUnsampled.mergeField, mergeOptMessage, hx, h, Bind.bind, Except.bind],
      (), mergeLoopCanon_base () _ tail 97⟩)
    (fun x _ => ⟨(), mergeLoopCanon_base () x tail 97⟩)

private theorem ucHeaderSent_canon (m : V1State.Unchunked.HeaderSent) (tail : List (BitVec 8))
    (hlen : m.encodeRaw.length < 2 ^ 64) :
    ∃ finF, mergeLoopCanon V1State.Unchunked.HeaderSent.mergeField ucHeaderSentStepCanon
      ((m.encodeRaw ++ tail).length - tail.length) (true, true) default (m.encodeRaw ++ tail) tail.length 97 =
      some (finF, optRaw authPoolPhys m.auth + bytesFreshPoolPhys m.ek.length + bytesFreshPoolPhys m.dk.length,
        optRaw authPoolSlots6400 m.auth + bytesFreshPoolSlots6400 m.ek.length + bytesFreshPoolSlots6400 m.dk.length) := by
  unfold V1State.Unchunked.HeaderSent.encodeRaw at hlen ⊢; simp only [List.length_append] at hlen; simp only [List.append_assoc]
  have hek : m.ek.length < 2 ^ 64 := len_lt_of_encodeBytesField 3#32 (by omega)
  have hdk : m.dk.length < 2 ^ 64 := len_lt_of_encodeBytesField 4#32 (by omega)
  have step4 : ∀ (b1 : Bool) (x : V1State.Unchunked.HeaderSent),
      ∃ finF, mergeLoopCanon V1State.Unchunked.HeaderSent.mergeField ucHeaderSentStepCanon
        ((encodeBytesField 4#32 m.dk ++ tail).length - tail.length) (b1, true) x
        (encodeBytesField 4#32 m.dk ++ tail) tail.length 97 =
        some (finF, bytesFreshPoolPhys m.dk.length, bytesFreshPoolSlots6400 m.dk.length) := fun b1 x => by
    simpa [Nat.add_zero] using step_bytes (f1 := (b1, false)) protoPrefixStep_unchunked_headerSent_mergeField
      (by decide) (by decide) hdk (Nat.le_refl _)
      (fun hmb hp hs => by simp [ucHeaderSentStepCanon, hmb, hp, hs, Except.toOption])
      (fun hmb => ⟨{ x with dk := m.dk }, by simp [V1State.Unchunked.HeaderSent.mergeField, hmb, Bind.bind, Except.bind],
        (b1, false), mergeLoopCanon_base _ _ tail 97⟩)
      (fun _ => ⟨(b1, true), mergeLoopCanon_base _ x tail 97⟩)
  have step3 : ∀ x : V1State.Unchunked.HeaderSent,
      ∃ finF, mergeLoopCanon V1State.Unchunked.HeaderSent.mergeField ucHeaderSentStepCanon
        ((encodeBytesField 3#32 m.ek ++ (encodeBytesField 4#32 m.dk ++ tail)).length - tail.length) (true, true) x
        (encodeBytesField 3#32 m.ek ++ (encodeBytesField 4#32 m.dk ++ tail)) tail.length 97 =
        some (finF, bytesFreshPoolPhys m.ek.length + bytesFreshPoolPhys m.dk.length,
          bytesFreshPoolSlots6400 m.ek.length + bytesFreshPoolSlots6400 m.dk.length) := fun x =>
    step_bytes (f1 := (false, true)) protoPrefixStep_unchunked_headerSent_mergeField
      (by decide) (by decide) hek (len_le_append _ tail)
      (fun hmb hp hs => by simp [ucHeaderSentStepCanon, hmb, hp, hs, Except.toOption])
      (fun hmb => ⟨{ x with ek := m.ek }, by simp [V1State.Unchunked.HeaderSent.mergeField, hmb, Bind.bind, Except.bind],
        step4 false _⟩)
      (fun _ => step4 true x)
  simpa [Nat.add_assoc] using uc_epoch_auth_simple (P := fun x : V1State.Unchunked.HeaderSent => x.auth = none)
    protoPrefixStep_unchunked_headerSent_mergeField (by omega)
    (Nat.le_trans (len_le_append _ tail) (len_le_append _ _)) rfl rfl
    ⟨{ (default : V1State.Unchunked.HeaderSent) with epoch := m.epoch }, rfl,
      by simp [V1State.Unchunked.HeaderSent.mergeField, mergeUint64_encode, Bind.bind, Except.bind]⟩
    (fun _ hx _ _ _ _ h => by simp [ucHeaderSentStepCanon, hx, h])
    (fun x hx _ _ a' _ h => ⟨{ x with auth := some a' },
      by simp [V1State.Unchunked.HeaderSent.mergeField, mergeOptMessage, hx, h, Bind.bind, Except.bind], step3 _⟩)
    (fun x _ => step3 x)

private theorem ucEkSent_canon (m : V1State.Unchunked.EkSent) (tail : List (BitVec 8))
    (hlen : m.encodeRaw.length < 2 ^ 64) :
    ∃ finF, mergeLoopCanon V1State.Unchunked.EkSent.mergeField ucEkSentStepCanon
      ((m.encodeRaw ++ tail).length - tail.length) true default (m.encodeRaw ++ tail) tail.length 97 =
      some (finF, optRaw authPoolPhys m.auth + bytesFreshPoolPhys m.dk.length,
        optRaw authPoolSlots6400 m.auth + bytesFreshPoolSlots6400 m.dk.length) := by
  unfold V1State.Unchunked.EkSent.encodeRaw at hlen ⊢; simp only [List.length_append] at hlen; simp only [List.append_assoc]
  have hdk : m.dk.length < 2 ^ 64 := len_lt_of_encodeBytesField 3#32 (by omega)
  have step3 : ∀ x : V1State.Unchunked.EkSent,
      ∃ finF, mergeLoopCanon V1State.Unchunked.EkSent.mergeField ucEkSentStepCanon
        ((encodeBytesField 3#32 m.dk ++ tail).length - tail.length) true x
        (encodeBytesField 3#32 m.dk ++ tail) tail.length 97 =
        some (finF, bytesFreshPoolPhys m.dk.length, bytesFreshPoolSlots6400 m.dk.length) := fun x => by
    simpa [Nat.add_zero] using step_bytes (f1 := false) protoPrefixStep_unchunked_ekSent_mergeField
      (by decide) (by decide) hdk (Nat.le_refl _)
      (fun hmb hp hs => by simp [ucEkSentStepCanon, hmb, hp, hs, Except.toOption])
      (fun hmb => ⟨{ x with dk := m.dk }, by simp [V1State.Unchunked.EkSent.mergeField, hmb, Bind.bind, Except.bind],
        false, mergeLoopCanon_base _ _ tail 97⟩)
      (fun _ => ⟨true, mergeLoopCanon_base _ x tail 97⟩)
  exact uc_epoch_auth_simple (P := fun x : V1State.Unchunked.EkSent => x.auth = none)
    protoPrefixStep_unchunked_ekSent_mergeField (by omega) (len_le_append _ tail) rfl rfl
    ⟨{ (default : V1State.Unchunked.EkSent) with epoch := m.epoch }, rfl,
      by simp [V1State.Unchunked.EkSent.mergeField, mergeUint64_encode, Bind.bind, Except.bind]⟩
    (fun _ hx _ _ _ _ h => by simp [ucEkSentStepCanon, hx, h])
    (fun x hx _ _ a' _ h => ⟨{ x with auth := some a' },
      by simp [V1State.Unchunked.EkSent.mergeField, mergeOptMessage, hx, h, Bind.bind, Except.bind], step3 _⟩)
    (fun x _ => step3 x)

private theorem ucEkSentCt1Recv_canon (m : V1State.Unchunked.EkSentCt1Received) (tail : List (BitVec 8))
    (hlen : m.encodeRaw.length < 2 ^ 64) :
    ∃ finF, mergeLoopCanon V1State.Unchunked.EkSentCt1Received.mergeField ucEkSentCt1RecvStepCanon
      ((m.encodeRaw ++ tail).length - tail.length) (true, true) default (m.encodeRaw ++ tail) tail.length 97 =
      some (finF, ucEkSentCt1RecvPoolPhys m, ucEkSentCt1RecvPoolSlots6400 m) := by
  unfold V1State.Unchunked.EkSentCt1Received.encodeRaw at hlen ⊢; unfold ucEkSentCt1RecvPoolPhys ucEkSentCt1RecvPoolSlots6400
  simp only [List.length_append] at hlen; simp only [List.append_assoc]
  have hdk : m.dk.length < 2 ^ 64 := len_lt_of_encodeBytesField 3#32 (by omega)
  have hct1 : m.ct1.length < 2 ^ 64 := len_lt_of_encodeBytesField 4#32 (by omega)
  have step4 : ∀ (b1 : Bool) (x : V1State.Unchunked.EkSentCt1Received),
      ∃ finF, mergeLoopCanon V1State.Unchunked.EkSentCt1Received.mergeField ucEkSentCt1RecvStepCanon
        ((encodeBytesField 4#32 m.ct1 ++ tail).length - tail.length) (b1, true) x
        (encodeBytesField 4#32 m.ct1 ++ tail) tail.length 97 =
        some (finF, bytesFreshPoolPhys m.ct1.length, bytesFreshPoolSlots6400 m.ct1.length) := fun b1 x => by
    simpa [Nat.add_zero] using step_bytes (f1 := (b1, false)) protoPrefixStep_unchunked_ekSentCt1Received_mergeField
      (by decide) (by decide) hct1 (Nat.le_refl _)
      (fun hmb hp hs => by simp [ucEkSentCt1RecvStepCanon, hmb, hp, hs, Except.toOption])
      (fun hmb => ⟨{ x with ct1 := m.ct1 },
        by simp [V1State.Unchunked.EkSentCt1Received.mergeField, hmb, Bind.bind, Except.bind],
        (b1, false), mergeLoopCanon_base _ _ tail 97⟩)
      (fun _ => ⟨(b1, true), mergeLoopCanon_base _ x tail 97⟩)
  have step3 : ∀ x : V1State.Unchunked.EkSentCt1Received,
      ∃ finF, mergeLoopCanon V1State.Unchunked.EkSentCt1Received.mergeField ucEkSentCt1RecvStepCanon
        ((encodeBytesField 3#32 m.dk ++ (encodeBytesField 4#32 m.ct1 ++ tail)).length - tail.length) (true, true) x
        (encodeBytesField 3#32 m.dk ++ (encodeBytesField 4#32 m.ct1 ++ tail)) tail.length 97 =
        some (finF, bytesFreshPoolPhys m.dk.length + bytesFreshPoolPhys m.ct1.length,
          bytesFreshPoolSlots6400 m.dk.length + bytesFreshPoolSlots6400 m.ct1.length) := fun x =>
    step_bytes (f1 := (false, true)) protoPrefixStep_unchunked_ekSentCt1Received_mergeField
      (by decide) (by decide) hdk (len_le_append _ tail)
      (fun hmb hp hs => by simp [ucEkSentCt1RecvStepCanon, hmb, hp, hs, Except.toOption])
      (fun hmb => ⟨{ x with dk := m.dk },
        by simp [V1State.Unchunked.EkSentCt1Received.mergeField, hmb, Bind.bind, Except.bind], step4 false _⟩)
      (fun _ => step4 true x)
  simpa [Nat.add_assoc] using uc_epoch_auth_simple (P := fun x : V1State.Unchunked.EkSentCt1Received => x.auth = none)
    protoPrefixStep_unchunked_ekSentCt1Received_mergeField (by omega)
    (Nat.le_trans (len_le_append _ tail) (len_le_append _ _)) rfl rfl
    ⟨{ (default : V1State.Unchunked.EkSentCt1Received) with epoch := m.epoch }, rfl,
      by simp [V1State.Unchunked.EkSentCt1Received.mergeField, mergeUint64_encode, Bind.bind, Except.bind]⟩
    (fun _ hx _ _ _ _ h => by simp [ucEkSentCt1RecvStepCanon, hx, h])
    (fun x hx _ _ a' _ h => ⟨{ x with auth := some a' },
      by simp [V1State.Unchunked.EkSentCt1Received.mergeField, mergeOptMessage, hx, h, Bind.bind, Except.bind], step3 _⟩)
    (fun x _ => step3 x)

private theorem ucNoHeaderRecv_canon (m : V1State.Unchunked.NoHeaderReceived) (tail : List (BitVec 8))
    (hlen : m.encodeRaw.length < 2 ^ 64) :
    ∃ finF, mergeLoopCanon V1State.Unchunked.NoHeaderReceived.mergeField ucNoHeaderRecvStepCanon
      ((m.encodeRaw ++ tail).length - tail.length) () default (m.encodeRaw ++ tail) tail.length 97 =
      some (finF, optRaw authPoolPhys m.auth, optRaw authPoolSlots6400 m.auth) := by
  unfold V1State.Unchunked.NoHeaderReceived.encodeRaw at hlen ⊢; simp only [List.length_append] at hlen; rw [List.append_assoc]
  simpa [Nat.add_zero] using uc_epoch_auth_simple (P := fun x : V1State.Unchunked.NoHeaderReceived => x.auth = none)
    protoPrefixStep_unchunked_noHeaderReceived_mergeField (by omega) (Nat.le_refl _) rfl rfl
    ⟨{ (default : V1State.Unchunked.NoHeaderReceived) with epoch := m.epoch }, rfl,
      by simp [V1State.Unchunked.NoHeaderReceived.mergeField, mergeUint64_encode, Bind.bind, Except.bind]⟩
    (fun _ hx _ _ _ _ h => by simp [ucNoHeaderRecvStepCanon, hx, h])
    (fun x hx _ _ a' _ h => ⟨{ x with auth := some a' },
      by simp [V1State.Unchunked.NoHeaderReceived.mergeField, mergeOptMessage, hx, h, Bind.bind, Except.bind],
      (), mergeLoopCanon_base () _ tail 97⟩)
    (fun x _ => ⟨(), mergeLoopCanon_base () x tail 97⟩)

private theorem ucHeaderRecv_canon (m : V1State.Unchunked.HeaderReceived) (tail : List (BitVec 8))
    (hlen : m.encodeRaw.length < 2 ^ 64) :
    ∃ finF, mergeLoopCanon V1State.Unchunked.HeaderReceived.mergeField ucHeaderRecvStepCanon
      ((m.encodeRaw ++ tail).length - tail.length) true default (m.encodeRaw ++ tail) tail.length 97 =
      some (finF, optRaw authPoolPhys m.auth + bytesFreshPoolPhys m.hdr.length,
        optRaw authPoolSlots6400 m.auth + bytesFreshPoolSlots6400 m.hdr.length) := by
  unfold V1State.Unchunked.HeaderReceived.encodeRaw at hlen ⊢; simp only [List.length_append] at hlen; simp only [List.append_assoc]
  have hhdr : m.hdr.length < 2 ^ 64 := len_lt_of_encodeBytesField 3#32 (by omega)
  have step3 : ∀ x : V1State.Unchunked.HeaderReceived,
      ∃ finF, mergeLoopCanon V1State.Unchunked.HeaderReceived.mergeField ucHeaderRecvStepCanon
        ((encodeBytesField 3#32 m.hdr ++ tail).length - tail.length) true x
        (encodeBytesField 3#32 m.hdr ++ tail) tail.length 97 =
        some (finF, bytesFreshPoolPhys m.hdr.length, bytesFreshPoolSlots6400 m.hdr.length) := fun x => by
    simpa [Nat.add_zero] using step_bytes (f1 := false) protoPrefixStep_unchunked_headerReceived_mergeField
      (by decide) (by decide) hhdr (Nat.le_refl _)
      (fun hmb hp hs => by simp [ucHeaderRecvStepCanon, hmb, hp, hs, Except.toOption])
      (fun hmb => ⟨{ x with hdr := m.hdr },
        by simp [V1State.Unchunked.HeaderReceived.mergeField, hmb, Bind.bind, Except.bind],
        false, mergeLoopCanon_base _ _ tail 97⟩)
      (fun _ => ⟨true, mergeLoopCanon_base _ x tail 97⟩)
  exact uc_epoch_auth_simple (P := fun x : V1State.Unchunked.HeaderReceived => x.auth = none)
    protoPrefixStep_unchunked_headerReceived_mergeField (by omega) (len_le_append _ tail) rfl rfl
    ⟨{ (default : V1State.Unchunked.HeaderReceived) with epoch := m.epoch }, rfl,
      by simp [V1State.Unchunked.HeaderReceived.mergeField, mergeUint64_encode, Bind.bind, Except.bind]⟩
    (fun _ hx _ _ _ _ h => by simp [ucHeaderRecvStepCanon, hx, h])
    (fun x hx _ _ a' _ h => ⟨{ x with auth := some a' },
      by simp [V1State.Unchunked.HeaderReceived.mergeField, mergeOptMessage, hx, h, Bind.bind, Except.bind], step3 _⟩)
    (fun x _ => step3 x)

private theorem ucCt1Sent_canon (m : V1State.Unchunked.Ct1Sent) (tail : List (BitVec 8))
    (hlen : m.encodeRaw.length < 2 ^ 64) :
    ∃ finF, mergeLoopCanon V1State.Unchunked.Ct1Sent.mergeField ucCt1SentStepCanon
      ((m.encodeRaw ++ tail).length - tail.length) (true, true, true) default (m.encodeRaw ++ tail) tail.length 97 =
      some (finF, ucCt1SentPoolPhys m, ucCt1SentPoolSlots6400 m) := by
  unfold V1State.Unchunked.Ct1Sent.encodeRaw at hlen ⊢; unfold ucCt1SentPoolPhys ucCt1SentPoolSlots6400
  simp only [List.length_append] at hlen; simp only [List.append_assoc]
  have hhdr : m.hdr.length < 2 ^ 64 := len_lt_of_encodeBytesField 3#32 (by omega)
  have hes : m.es.length < 2 ^ 64 := len_lt_of_encodeBytesField 4#32 (by omega)
  have hct1 : m.ct1.length < 2 ^ 64 := len_lt_of_encodeBytesField 5#32 (by omega)
  have step5 : ∀ (b1 b2 : Bool) (x : V1State.Unchunked.Ct1Sent),
      ∃ finF, mergeLoopCanon V1State.Unchunked.Ct1Sent.mergeField ucCt1SentStepCanon
        ((encodeBytesField 5#32 m.ct1 ++ tail).length - tail.length) (b1, b2, true) x
        (encodeBytesField 5#32 m.ct1 ++ tail) tail.length 97 =
        some (finF, bytesFreshPoolPhys m.ct1.length, bytesFreshPoolSlots6400 m.ct1.length) := fun b1 b2 x => by
    simpa [Nat.add_zero] using step_bytes (f1 := (b1, b2, false)) protoPrefixStep_unchunked_ct1Sent_mergeField
      (by decide) (by decide) hct1 (Nat.le_refl _)
      (fun hmb hp hs => by simp [ucCt1SentStepCanon, hmb, hp, hs, Except.toOption])
      (fun hmb => ⟨{ x with ct1 := m.ct1 }, by simp [V1State.Unchunked.Ct1Sent.mergeField, hmb, Bind.bind, Except.bind],
        (b1, b2, false), mergeLoopCanon_base _ _ tail 97⟩)
      (fun _ => ⟨(b1, b2, true), mergeLoopCanon_base _ x tail 97⟩)
  have step4 : ∀ (b1 : Bool) (x : V1State.Unchunked.Ct1Sent),
      ∃ finF, mergeLoopCanon V1State.Unchunked.Ct1Sent.mergeField ucCt1SentStepCanon
        ((encodeBytesField 4#32 m.es ++ (encodeBytesField 5#32 m.ct1 ++ tail)).length - tail.length) (b1, true, true) x
        (encodeBytesField 4#32 m.es ++ (encodeBytesField 5#32 m.ct1 ++ tail)) tail.length 97 =
        some (finF, bytesFreshPoolPhys m.es.length + bytesFreshPoolPhys m.ct1.length,
          bytesFreshPoolSlots6400 m.es.length + bytesFreshPoolSlots6400 m.ct1.length) := fun b1 x =>
    step_bytes (f1 := (b1, false, true)) protoPrefixStep_unchunked_ct1Sent_mergeField
      (by decide) (by decide) hes (len_le_append _ tail)
      (fun hmb hp hs => by simp [ucCt1SentStepCanon, hmb, hp, hs, Except.toOption])
      (fun hmb => ⟨{ x with es := m.es }, by simp [V1State.Unchunked.Ct1Sent.mergeField, hmb, Bind.bind, Except.bind],
        step5 b1 false _⟩)
      (fun _ => step5 b1 true x)
  have step3 : ∀ x : V1State.Unchunked.Ct1Sent,
      ∃ finF, mergeLoopCanon V1State.Unchunked.Ct1Sent.mergeField ucCt1SentStepCanon
        ((encodeBytesField 3#32 m.hdr ++ (encodeBytesField 4#32 m.es ++ (encodeBytesField 5#32 m.ct1 ++ tail))).length - tail.length)
        (true, true, true) x
        (encodeBytesField 3#32 m.hdr ++ (encodeBytesField 4#32 m.es ++ (encodeBytesField 5#32 m.ct1 ++ tail))) tail.length 97 =
        some (finF, bytesFreshPoolPhys m.hdr.length + (bytesFreshPoolPhys m.es.length + bytesFreshPoolPhys m.ct1.length),
          bytesFreshPoolSlots6400 m.hdr.length + (bytesFreshPoolSlots6400 m.es.length + bytesFreshPoolSlots6400 m.ct1.length)) := fun x =>
    step_bytes (f1 := (false, true, true)) protoPrefixStep_unchunked_ct1Sent_mergeField
      (by decide) (by decide) hhdr (Nat.le_trans (len_le_append _ tail) (len_le_append _ _))
      (fun hmb hp hs => by simp [ucCt1SentStepCanon, hmb, hp, hs, Except.toOption])
      (fun hmb => ⟨{ x with hdr := m.hdr }, by simp [V1State.Unchunked.Ct1Sent.mergeField, hmb, Bind.bind, Except.bind],
        step4 false _⟩)
      (fun _ => step4 true x)
  simpa [Nat.add_assoc] using uc_epoch_auth_simple (P := fun x : V1State.Unchunked.Ct1Sent => x.auth = none)
    protoPrefixStep_unchunked_ct1Sent_mergeField (by omega)
    (Nat.le_trans (len_le_append _ tail) (Nat.le_trans (len_le_append _ _) (len_le_append _ _))) rfl rfl
    ⟨{ (default : V1State.Unchunked.Ct1Sent) with epoch := m.epoch }, rfl,
      by simp [V1State.Unchunked.Ct1Sent.mergeField, mergeUint64_encode, Bind.bind, Except.bind]⟩
    (fun _ hx _ _ _ _ h => by simp [ucCt1SentStepCanon, hx, h])
    (fun x hx _ _ a' _ h => ⟨{ x with auth := some a' },
      by simp [V1State.Unchunked.Ct1Sent.mergeField, mergeOptMessage, hx, h, Bind.bind, Except.bind], step3 _⟩)
    (fun x _ => step3 x)

private theorem ucCt1SentEkRecv_canon (m : V1State.Unchunked.Ct1SentEkReceived) (tail : List (BitVec 8))
    (hlen : m.encodeRaw.length < 2 ^ 64) :
    ∃ finF, mergeLoopCanon V1State.Unchunked.Ct1SentEkReceived.mergeField ucCt1SentEkRecvStepCanon
      ((m.encodeRaw ++ tail).length - tail.length) (true, true, true) default (m.encodeRaw ++ tail) tail.length 97 =
      some (finF,
        optRaw authPoolPhys m.auth + bytesFreshPoolPhys m.es.length + bytesFreshPoolPhys m.ek.length + bytesFreshPoolPhys m.ct1.length,
        optRaw authPoolSlots6400 m.auth + bytesFreshPoolSlots6400 m.es.length + bytesFreshPoolSlots6400 m.ek.length + bytesFreshPoolSlots6400 m.ct1.length) := by
  unfold V1State.Unchunked.Ct1SentEkReceived.encodeRaw at hlen ⊢
  simp only [List.length_append] at hlen; simp only [List.append_assoc]
  have hes : m.es.length < 2 ^ 64 := len_lt_of_encodeBytesField 3#32 (by omega)
  have hek : m.ek.length < 2 ^ 64 := len_lt_of_encodeBytesField 4#32 (by omega)
  have hct1 : m.ct1.length < 2 ^ 64 := len_lt_of_encodeBytesField 5#32 (by omega)
  have step5 : ∀ (b1 b2 : Bool) (x : V1State.Unchunked.Ct1SentEkReceived),
      ∃ finF, mergeLoopCanon V1State.Unchunked.Ct1SentEkReceived.mergeField ucCt1SentEkRecvStepCanon
        ((encodeBytesField 5#32 m.ct1 ++ tail).length - tail.length) (b1, b2, true) x
        (encodeBytesField 5#32 m.ct1 ++ tail) tail.length 97 =
        some (finF, bytesFreshPoolPhys m.ct1.length, bytesFreshPoolSlots6400 m.ct1.length) := fun b1 b2 x => by
    simpa [Nat.add_zero] using step_bytes (f1 := (b1, b2, false)) protoPrefixStep_unchunked_ct1SentEkReceived_mergeField
      (by decide) (by decide) hct1 (Nat.le_refl _)
      (fun hmb hp hs => by simp [ucCt1SentEkRecvStepCanon, hmb, hp, hs, Except.toOption])
      (fun hmb => ⟨{ x with ct1 := m.ct1 },
        by simp [V1State.Unchunked.Ct1SentEkReceived.mergeField, hmb, Bind.bind, Except.bind],
        (b1, b2, false), mergeLoopCanon_base _ _ tail 97⟩)
      (fun _ => ⟨(b1, b2, true), mergeLoopCanon_base _ x tail 97⟩)
  have step4 : ∀ (b1 : Bool) (x : V1State.Unchunked.Ct1SentEkReceived),
      ∃ finF, mergeLoopCanon V1State.Unchunked.Ct1SentEkReceived.mergeField ucCt1SentEkRecvStepCanon
        ((encodeBytesField 4#32 m.ek ++ (encodeBytesField 5#32 m.ct1 ++ tail)).length - tail.length) (b1, true, true) x
        (encodeBytesField 4#32 m.ek ++ (encodeBytesField 5#32 m.ct1 ++ tail)) tail.length 97 =
        some (finF, bytesFreshPoolPhys m.ek.length + bytesFreshPoolPhys m.ct1.length,
          bytesFreshPoolSlots6400 m.ek.length + bytesFreshPoolSlots6400 m.ct1.length) := fun b1 x =>
    step_bytes (f1 := (b1, false, true)) protoPrefixStep_unchunked_ct1SentEkReceived_mergeField
      (by decide) (by decide) hek (len_le_append _ tail)
      (fun hmb hp hs => by simp [ucCt1SentEkRecvStepCanon, hmb, hp, hs, Except.toOption])
      (fun hmb => ⟨{ x with ek := m.ek },
        by simp [V1State.Unchunked.Ct1SentEkReceived.mergeField, hmb, Bind.bind, Except.bind], step5 b1 false _⟩)
      (fun _ => step5 b1 true x)
  have step3 : ∀ x : V1State.Unchunked.Ct1SentEkReceived,
      ∃ finF, mergeLoopCanon V1State.Unchunked.Ct1SentEkReceived.mergeField ucCt1SentEkRecvStepCanon
        ((encodeBytesField 3#32 m.es ++ (encodeBytesField 4#32 m.ek ++ (encodeBytesField 5#32 m.ct1 ++ tail))).length - tail.length)
        (true, true, true) x
        (encodeBytesField 3#32 m.es ++ (encodeBytesField 4#32 m.ek ++ (encodeBytesField 5#32 m.ct1 ++ tail))) tail.length 97 =
        some (finF, bytesFreshPoolPhys m.es.length + (bytesFreshPoolPhys m.ek.length + bytesFreshPoolPhys m.ct1.length),
          bytesFreshPoolSlots6400 m.es.length + (bytesFreshPoolSlots6400 m.ek.length + bytesFreshPoolSlots6400 m.ct1.length)) := fun x =>
    step_bytes (f1 := (false, true, true)) protoPrefixStep_unchunked_ct1SentEkReceived_mergeField
      (by decide) (by decide) hes (Nat.le_trans (len_le_append _ tail) (len_le_append _ _))
      (fun hmb hp hs => by simp [ucCt1SentEkRecvStepCanon, hmb, hp, hs, Except.toOption])
      (fun hmb => ⟨{ x with es := m.es },
        by simp [V1State.Unchunked.Ct1SentEkReceived.mergeField, hmb, Bind.bind, Except.bind], step4 false _⟩)
      (fun _ => step4 true x)
  simpa [Nat.add_assoc] using uc_epoch_auth_simple (P := fun x : V1State.Unchunked.Ct1SentEkReceived => x.auth = none)
    protoPrefixStep_unchunked_ct1SentEkReceived_mergeField (by omega)
    (Nat.le_trans (len_le_append _ tail) (Nat.le_trans (len_le_append _ _) (len_le_append _ _))) rfl rfl
    ⟨{ (default : V1State.Unchunked.Ct1SentEkReceived) with epoch := m.epoch }, rfl,
      by simp [V1State.Unchunked.Ct1SentEkReceived.mergeField, mergeUint64_encode, Bind.bind, Except.bind]⟩
    (fun _ hx _ _ _ _ h => by simp [ucCt1SentEkRecvStepCanon, hx, h])
    (fun x hx _ _ a' _ h => ⟨{ x with auth := some a' },
      by simp [V1State.Unchunked.Ct1SentEkReceived.mergeField, mergeOptMessage, hx, h, Bind.bind, Except.bind], step3 _⟩)
    (fun x _ => step3 x)

private theorem ucCt2Sent_canon (m : V1State.Unchunked.Ct2Sent) (tail : List (BitVec 8))
    (hlen : m.encodeRaw.length < 2 ^ 64) :
    ∃ finF, mergeLoopCanon V1State.Unchunked.Ct2Sent.mergeField ucCt2SentStepCanon
      ((m.encodeRaw ++ tail).length - tail.length) () default (m.encodeRaw ++ tail) tail.length 97 =
      some (finF, optRaw authPoolPhys m.auth, optRaw authPoolSlots6400 m.auth) := by
  unfold V1State.Unchunked.Ct2Sent.encodeRaw at hlen ⊢; simp only [List.length_append] at hlen; rw [List.append_assoc]
  simpa [Nat.add_zero] using uc_epoch_auth_simple (P := fun x : V1State.Unchunked.Ct2Sent => x.auth = none)
    protoPrefixStep_unchunked_ct2Sent_mergeField (by omega) (Nat.le_refl _) rfl rfl
    ⟨{ (default : V1State.Unchunked.Ct2Sent) with epoch := m.epoch }, rfl,
      by simp [V1State.Unchunked.Ct2Sent.mergeField, mergeUint64_encode, Bind.bind, Except.bind]⟩
    (fun _ hx _ _ _ _ h => by simp [ucCt2SentStepCanon, hx, h])
    (fun x hx _ _ a' _ h => ⟨{ x with auth := some a' },
      by simp [V1State.Unchunked.Ct2Sent.mergeField, mergeOptMessage, hx, h, Bind.bind, Except.bind],
      (), mergeLoopCanon_base () _ tail 97⟩)
    (fun x _ => ⟨(), mergeLoopCanon_base () x tail 97⟩)

/-! ## 4. All 11 `Chunked` Messages & `V1State` -/

private theorem v1_sub_step {C : Type} [Inhabited C]
    {mfC : C → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (C × List (BitVec 8))}
    (scC : Unit → C → BitVec 32 → WireType → List (BitVec 8) → Option (Unit × Nat × Nat))
    {encC : C → List (BitVec 8)} (tag : BitVec 32) (c : C) (tail : List (BitVec 8)) (p s : Nat)
    (ht1 : 1 ≤ tag.toNat) (ht2 : tag.toNat < 2 ^ 29)
    (hmfC : ∀ m t wt d, ProtoPrefixStep (fun bs => mfC m t wt bs d))
    (hc_len : (encC c).length < 2 ^ 64)
    (hloopC : ∃ finC, mergeLoopCanon mfC scC ((encC c ++ tail).length - tail.length)
      () default (encC c ++ tail) tail.length 98 = some (finC, p, s))
    (hsc_v1 : ∀ payload finC, mergeMsgCanon mfC scC .lengthDelimited () default payload 99 = some (finC, p, s) →
      v1StateStepCanon () default tag .lengthDelimited payload = some ((), p, s))
    (hmf_v1 : ∀ payload c', mergeMessage mfC .lengthDelimited default payload 99 = .ok (c', tail) →
      ∃ m', V1State.mergeField default tag .lengthDelimited payload 99 = .ok (m', tail)) :
    mergeLoopCanon V1State.mergeField v1StateStepCanon
      ((encodeMessage encC tag c ++ tail).length - tail.length)
      () default (encodeMessage encC tag c ++ tail) tail.length 99 = some ((), p, s) := by
  rw [encodeMessage_append]
  obtain ⟨finC, hlC⟩ := hloopC
  obtain ⟨hmsgC, c', hmerC⟩ := mergeMsgCanon_and_msg_of_loop hmfC hc_len hlC
  obtain ⟨m', hm'⟩ := hmf_v1 _ c' hmerC
  simpa [Nat.add_zero] using mergeLoopCanon_step_key protoPrefixStep_v1State_mergeField
    ht1 ht2 (Nat.le_trans (len_le_append _ tail) (len_le_append _ _)) (hsc_v1 _ finC hmsgC) hm'
    (mergeLoopCanon_base () m' tail 99)

private theorem v1_def_inner_none : (default : V1State).innerState = none := rfl

private theorem v1State_inner_canon (is : V1State.InnerState) (tail : List (BitVec 8))
    (hsl : InnerStateSlicesOk is) (hlen : (V1State.InnerState.encode is).length < 2 ^ 64) :
    mergeLoopCanon V1State.mergeField v1StateStepCanon
      ((V1State.InnerState.encode is ++ tail).length - tail.length)
      () default (V1State.InnerState.encode is ++ tail) tail.length 99 =
      some ((), innerStatePoolPhys is, innerStatePoolSlots6400 is) := by
  cases is with
  | keysUnsampled v =>
    have hv : v.encodeRaw.length < 2 ^ 64 := by
      simp only [V1State.InnerState.encode, encodeMessage, List.length_append] at hlen; omega
    refine v1_sub_step chunkedKUStepCanon 1#32 v tail _ _ (by decide) (by decide)
      protoPrefixStep_chunked_keysUnsampled_mergeField hv ?_
      (fun _ _ h => by simp [v1StateStepCanon, v1_def_inner_none, h])
      (fun _ c' h => ⟨{ innerState := some (.keysUnsampled c') },
        by simp [V1State.mergeField, V1State.InnerState.merge, v1_def_inner_none, h, Bind.bind, Except.bind]⟩)
    unfold V1State.Chunked.KeysUnsampled.encodeRaw at hv ⊢
    simpa [innerStatePoolPhys, innerStatePoolSlots6400, Nat.add_zero] using
      step_optMsg (encN := V1State.Unchunked.KeysUnsampled.encodeRaw)
        (costP := fun u => optRaw authPoolPhys u.auth) (costS := fun u => optRaw authPoolSlots6400 u.auth)
        protoPrefixStep_chunked_keysUnsampled_mergeField protoPrefixStep_unchunked_keysUnsampled_mergeField
        (tag := 1#32) (by decide) (by decide) (d := 97) (f0M := ()) (f0N := ()) (curM := default)
        (opt := v.uc) (rest := tail) (tail := tail) (rp := 0) (rs := 0) (Nat.le_refl _)
        (fun u hu => by rw [hu] at hv; have hl := len_lt_of_encodeOptMessage V1State.Unchunked.KeysUnsampled.encodeRaw 1#32 hv; exact ⟨hl, ucKeysUnsampled_canon u tail hl⟩)
        (fun _ _ _ _ h => by simp [chunkedKUStepCanon, show (default : V1State.Chunked.KeysUnsampled).uc = none from rfl, h])
        (fun _ _ u' _ h => ⟨{ uc := some u' },
          by simp [V1State.Chunked.KeysUnsampled.mergeField, mergeOptMessage,
            show (default : V1State.Chunked.KeysUnsampled).uc = none from rfl, h, Bind.bind, Except.bind],
          (), mergeLoopCanon_base () _ tail 98⟩)
        (fun _ => ⟨(), mergeLoopCanon_base () default tail 98⟩)
  | keysSampled v =>
    have hv : v.encodeRaw.length < 2 ^ 64 := by
      simp only [V1State.InnerState.encode, encodeMessage, List.length_append] at hlen; omega
    refine v1_sub_step chunkedKSStepCanon 2#32 v tail _ _ (by decide) (by decide)
      protoPrefixStep_chunked_keysSampled_mergeField hv ?_
      (fun _ _ h => by simp [v1StateStepCanon, v1_def_inner_none, h])
      (fun _ c' h => ⟨{ innerState := some (.keysSampled c') },
        by simp [V1State.mergeField, V1State.InnerState.merge, v1_def_inner_none, h, Bind.bind, Except.bind]⟩)
    unfold V1State.Chunked.KeysSampled.encodeRaw at hv ⊢; simp only [List.length_append] at hv; rw [List.append_assoc]
    have s2 : ∀ m1 : V1State.Chunked.KeysSampled, m1.sendingHdr = none →
        ∃ finF, mergeLoopCanon V1State.Chunked.KeysSampled.mergeField chunkedKSStepCanon
          ((encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingHdr ++ tail).length - tail.length)
          () m1 (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingHdr ++ tail) tail.length 98 =
          some (finF, optRaw polyEncPoolPhys v.sendingHdr, optRaw polyEncPoolSlots6400 v.sendingHdr) := fun m1 hm1 => by
      simpa [Nat.add_zero] using step_optMsg (encN := PolynomialEncoder.encodeRaw)
        (costP := polyEncPoolPhys) (costS := polyEncPoolSlots6400)
        protoPrefixStep_chunked_keysSampled_mergeField protoPrefixStep_polynomialEncoder_mergeField
        (tag := 2#32) (by decide) (by decide) (d := 97) (f0M := ()) (f0N := ()) (curM := m1)
        (opt := v.sendingHdr) (rest := tail) (tail := tail) (rp := 0) (rs := 0) (Nat.le_refl _)
        (fun e he => by have hl := len_lt_of_encodeOptMessage PolynomialEncoder.encodeRaw 2#32 (by rw [← he]; omega); exact ⟨hl, polyEnc_canon e tail 97 (hsl e he).1 (hsl e he).2 hl⟩)
        (fun _ _ _ _ h => by simp [chunkedKSStepCanon, hm1, h])
        (fun _ _ e' _ h => ⟨{ m1 with sendingHdr := some e' },
          by simp [V1State.Chunked.KeysSampled.mergeField, mergeOptMessage, hm1, h, Bind.bind, Except.bind],
          (), mergeLoopCanon_base () _ tail 98⟩)
        (fun _ => ⟨(), mergeLoopCanon_base () m1 tail 98⟩)
    simpa [innerStatePoolPhys, innerStatePoolSlots6400] using
      step_optMsg (encN := V1State.Unchunked.HeaderSent.encodeRaw)
        (costP := fun u => optRaw authPoolPhys u.auth + bytesFreshPoolPhys u.ek.length + bytesFreshPoolPhys u.dk.length)
        (costS := fun u => optRaw authPoolSlots6400 u.auth + bytesFreshPoolSlots6400 u.ek.length + bytesFreshPoolSlots6400 u.dk.length)
        protoPrefixStep_chunked_keysSampled_mergeField protoPrefixStep_unchunked_headerSent_mergeField
        (tag := 1#32) (by decide) (by decide) (d := 97) (f0M := ()) (f0N := (true, true)) (curM := default)
        (opt := v.uc) (rest := encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingHdr ++ tail) (tail := tail)
        (rp := optRaw polyEncPoolPhys v.sendingHdr) (rs := optRaw polyEncPoolSlots6400 v.sendingHdr) (len_le_append _ tail)
        (fun u hu => by have hl := len_lt_of_encodeOptMessage V1State.Unchunked.HeaderSent.encodeRaw 1#32 (by rw [← hu]; omega); exact ⟨hl, ucHeaderSent_canon u _ hl⟩)
        (fun _ _ _ _ h => by simp [chunkedKSStepCanon, show (default : V1State.Chunked.KeysSampled).uc = none from rfl, h])
        (fun _ _ u' _ h => ⟨{ (default : V1State.Chunked.KeysSampled) with uc := some u' },
          by simp [V1State.Chunked.KeysSampled.mergeField, mergeOptMessage,
            show (default : V1State.Chunked.KeysSampled).uc = none from rfl, h, Bind.bind, Except.bind], s2 _ rfl⟩)
        (fun _ => s2 default rfl)
  | headerSent v =>
    have hv : v.encodeRaw.length < 2 ^ 64 := by
      simp only [V1State.InnerState.encode, encodeMessage, List.length_append] at hlen; omega
    refine v1_sub_step chunkedHSStepCanon 3#32 v tail _ _ (by decide) (by decide)
      protoPrefixStep_chunked_headerSent_mergeField hv ?_
      (fun _ _ h => by simp [v1StateStepCanon, v1_def_inner_none, h])
      (fun _ c' h => ⟨{ innerState := some (.headerSent c') },
        by simp [V1State.mergeField, V1State.InnerState.merge, v1_def_inner_none, h, Bind.bind, Except.bind]⟩)
    unfold V1State.Chunked.HeaderSent.encodeRaw at hv ⊢; simp only [List.length_append] at hv; simp only [List.append_assoc]
    have s3 : ∀ m2 : V1State.Chunked.HeaderSent, m2.receivingCt1 = none →
        ∃ finF, mergeLoopCanon V1State.Chunked.HeaderSent.mergeField chunkedHSStepCanon
          ((encodeOptMessage PolynomialDecoder.encodeRaw 3#32 v.receivingCt1 ++ tail).length - tail.length)
          () m2 (encodeOptMessage PolynomialDecoder.encodeRaw 3#32 v.receivingCt1 ++ tail) tail.length 98 =
          some (finF, optRaw polyDecPoolPhys v.receivingCt1, optRaw polyDecPoolSlots6400 v.receivingCt1) := fun m2 hm2 => by
      simpa [Nat.add_zero] using step_optMsg (encN := PolynomialDecoder.encodeRaw)
        (costP := polyDecPoolPhys) (costS := polyDecPoolSlots6400)
        protoPrefixStep_chunked_headerSent_mergeField protoPrefixStep_polynomialDecoder_mergeField
        (tag := 3#32) (by decide) (by decide) (d := 97) (f0M := ()) (f0N := ()) (curM := m2)
        (opt := v.receivingCt1) (rest := tail) (tail := tail) (rp := 0) (rs := 0) (Nat.le_refl _)
        (fun d0 hd => by have hl := len_lt_of_encodeOptMessage PolynomialDecoder.encodeRaw 3#32 (by rw [← hd]; omega); exact ⟨hl, polyDec_canon d0 tail 97 (hsl.2 d0 hd) hl⟩)
        (fun _ _ _ _ h => by simp [chunkedHSStepCanon, hm2, h])
        (fun _ _ d' _ h => ⟨{ m2 with receivingCt1 := some d' },
          by simp [V1State.Chunked.HeaderSent.mergeField, mergeOptMessage, hm2, h, Bind.bind, Except.bind],
          (), mergeLoopCanon_base () _ tail 98⟩)
        (fun _ => ⟨(), mergeLoopCanon_base () m2 tail 98⟩)
    have s2 : ∀ m1 : V1State.Chunked.HeaderSent, m1.sendingEk = none → m1.receivingCt1 = none →
        ∃ finF, mergeLoopCanon V1State.Chunked.HeaderSent.mergeField chunkedHSStepCanon
          ((encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingEk ++
            (encodeOptMessage PolynomialDecoder.encodeRaw 3#32 v.receivingCt1 ++ tail)).length - tail.length)
          () m1 (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingEk ++
            (encodeOptMessage PolynomialDecoder.encodeRaw 3#32 v.receivingCt1 ++ tail)) tail.length 98 =
          some (finF, optRaw polyEncPoolPhys v.sendingEk + optRaw polyDecPoolPhys v.receivingCt1,
            optRaw polyEncPoolSlots6400 v.sendingEk + optRaw polyDecPoolSlots6400 v.receivingCt1) := fun m1 hse hrc =>
      step_optMsg (encN := PolynomialEncoder.encodeRaw) (costP := polyEncPoolPhys) (costS := polyEncPoolSlots6400)
        protoPrefixStep_chunked_headerSent_mergeField protoPrefixStep_polynomialEncoder_mergeField
        (tag := 2#32) (by decide) (by decide) (d := 97) (f0M := ()) (f0N := ()) (curM := m1)
        (opt := v.sendingEk) (rest := encodeOptMessage PolynomialDecoder.encodeRaw 3#32 v.receivingCt1 ++ tail) (tail := tail)
        (rp := optRaw polyDecPoolPhys v.receivingCt1) (rs := optRaw polyDecPoolSlots6400 v.receivingCt1) (len_le_append _ tail)
        (fun e he => by have hl := len_lt_of_encodeOptMessage PolynomialEncoder.encodeRaw 2#32 (by rw [← he]; omega); exact ⟨hl, polyEnc_canon e _ 97 (hsl.1 e he).1 (hsl.1 e he).2 hl⟩)
        (fun _ _ _ _ h => by simp [chunkedHSStepCanon, hse, h])
        (fun _ _ e' _ h => ⟨{ m1 with sendingEk := some e' },
          by simp [V1State.Chunked.HeaderSent.mergeField, mergeOptMessage, hse, h, Bind.bind, Except.bind], s3 _ hrc⟩)
        (fun _ => s3 m1 hrc)
    simpa [innerStatePoolPhys, innerStatePoolSlots6400, Nat.add_assoc] using
      step_optMsg (encN := V1State.Unchunked.EkSent.encodeRaw)
        (costP := fun u => optRaw authPoolPhys u.auth + bytesFreshPoolPhys u.dk.length)
        (costS := fun u => optRaw authPoolSlots6400 u.auth + bytesFreshPoolSlots6400 u.dk.length)
        protoPrefixStep_chunked_headerSent_mergeField protoPrefixStep_unchunked_ekSent_mergeField
        (tag := 1#32) (by decide) (by decide) (d := 97) (f0M := ()) (f0N := true) (curM := default)
        (opt := v.uc)
        (rest := encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingEk ++
          (encodeOptMessage PolynomialDecoder.encodeRaw 3#32 v.receivingCt1 ++ tail)) (tail := tail)
        (rp := optRaw polyEncPoolPhys v.sendingEk + optRaw polyDecPoolPhys v.receivingCt1)
        (rs := optRaw polyEncPoolSlots6400 v.sendingEk + optRaw polyDecPoolSlots6400 v.receivingCt1)
        (Nat.le_trans (len_le_append _ tail) (len_le_append _ _))
        (fun u hu => by have hl := len_lt_of_encodeOptMessage V1State.Unchunked.EkSent.encodeRaw 1#32 (by rw [← hu]; omega); exact ⟨hl, ucEkSent_canon u _ hl⟩)
        (fun _ _ _ _ h => by simp [chunkedHSStepCanon, show (default : V1State.Chunked.HeaderSent).uc = none from rfl, h])
        (fun _ _ u' _ h => ⟨{ (default : V1State.Chunked.HeaderSent) with uc := some u' },
          by simp [V1State.Chunked.HeaderSent.mergeField, mergeOptMessage,
            show (default : V1State.Chunked.HeaderSent).uc = none from rfl, h, Bind.bind, Except.bind], s2 _ rfl rfl⟩)
        (fun _ => s2 default rfl rfl)
  | ct1Received v =>
    have hv : v.encodeRaw.length < 2 ^ 64 := by
      simp only [V1State.InnerState.encode, encodeMessage, List.length_append] at hlen; omega
    refine v1_sub_step chunkedCRStepCanon 4#32 v tail _ _ (by decide) (by decide)
      protoPrefixStep_chunked_ct1Received_mergeField hv ?_
      (fun _ _ h => by simp [v1StateStepCanon, v1_def_inner_none, h])
      (fun _ c' h => ⟨{ innerState := some (.ct1Received c') },
        by simp [V1State.mergeField, V1State.InnerState.merge, v1_def_inner_none, h, Bind.bind, Except.bind]⟩)
    unfold V1State.Chunked.Ct1Received.encodeRaw at hv ⊢; simp only [List.length_append] at hv; rw [List.append_assoc]
    have s2 : ∀ m1 : V1State.Chunked.Ct1Received, m1.sendingEk = none →
        ∃ finF, mergeLoopCanon V1State.Chunked.Ct1Received.mergeField chunkedCRStepCanon
          ((encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingEk ++ tail).length - tail.length)
          () m1 (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingEk ++ tail) tail.length 98 =
          some (finF, optRaw polyEncPoolPhys v.sendingEk, optRaw polyEncPoolSlots6400 v.sendingEk) := fun m1 hm1 => by
      simpa [Nat.add_zero] using step_optMsg (encN := PolynomialEncoder.encodeRaw)
        (costP := polyEncPoolPhys) (costS := polyEncPoolSlots6400)
        protoPrefixStep_chunked_ct1Received_mergeField protoPrefixStep_polynomialEncoder_mergeField
        (tag := 2#32) (by decide) (by decide) (d := 97) (f0M := ()) (f0N := ()) (curM := m1)
        (opt := v.sendingEk) (rest := tail) (tail := tail) (rp := 0) (rs := 0) (Nat.le_refl _)
        (fun e he => by have hl := len_lt_of_encodeOptMessage PolynomialEncoder.encodeRaw 2#32 (by rw [← he]; omega); exact ⟨hl, polyEnc_canon e tail 97 (hsl e he).1 (hsl e he).2 hl⟩)
        (fun _ _ _ _ h => by simp [chunkedCRStepCanon, hm1, h])
        (fun _ _ e' _ h => ⟨{ m1 with sendingEk := some e' },
          by simp [V1State.Chunked.Ct1Received.mergeField, mergeOptMessage, hm1, h, Bind.bind, Except.bind],
          (), mergeLoopCanon_base () _ tail 98⟩)
        (fun _ => ⟨(), mergeLoopCanon_base () m1 tail 98⟩)
    simpa [innerStatePoolPhys, innerStatePoolSlots6400] using
      step_optMsg (encN := V1State.Unchunked.EkSentCt1Received.encodeRaw)
        (costP := ucEkSentCt1RecvPoolPhys) (costS := ucEkSentCt1RecvPoolSlots6400)
        protoPrefixStep_chunked_ct1Received_mergeField protoPrefixStep_unchunked_ekSentCt1Received_mergeField
        (tag := 1#32) (by decide) (by decide) (d := 97) (f0M := ()) (f0N := (true, true)) (curM := default)
        (opt := v.uc) (rest := encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingEk ++ tail) (tail := tail)
        (rp := optRaw polyEncPoolPhys v.sendingEk) (rs := optRaw polyEncPoolSlots6400 v.sendingEk) (len_le_append _ tail)
        (fun u hu => by have hl := len_lt_of_encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 (by rw [← hu]; omega); exact ⟨hl, ucEkSentCt1Recv_canon u _ hl⟩)
        (fun _ _ _ _ h => by simp [chunkedCRStepCanon, show (default : V1State.Chunked.Ct1Received).uc = none from rfl, h])
        (fun _ _ u' _ h => ⟨{ (default : V1State.Chunked.Ct1Received) with uc := some u' },
          by simp [V1State.Chunked.Ct1Received.mergeField, mergeOptMessage,
            show (default : V1State.Chunked.Ct1Received).uc = none from rfl, h, Bind.bind, Except.bind], s2 _ rfl⟩)
        (fun _ => s2 default rfl)
  | ekSentCt1Received v =>
    have hv : v.encodeRaw.length < 2 ^ 64 := by
      simp only [V1State.InnerState.encode, encodeMessage, List.length_append] at hlen; omega
    refine v1_sub_step chunkedESCRStepCanon 5#32 v tail _ _ (by decide) (by decide)
      protoPrefixStep_chunked_ekSentCt1Received_mergeField hv ?_
      (fun _ _ h => by simp [v1StateStepCanon, v1_def_inner_none, h])
      (fun _ c' h => ⟨{ innerState := some (.ekSentCt1Received c') },
        by simp [V1State.mergeField, V1State.InnerState.merge, v1_def_inner_none, h, Bind.bind, Except.bind]⟩)
    unfold V1State.Chunked.EkSentCt1Received.encodeRaw at hv ⊢; simp only [List.length_append] at hv; rw [List.append_assoc]
    have s2 : ∀ m1 : V1State.Chunked.EkSentCt1Received, m1.receivingCt2 = none →
        ∃ finF, mergeLoopCanon V1State.Chunked.EkSentCt1Received.mergeField chunkedESCRStepCanon
          ((encodeOptMessage PolynomialDecoder.encodeRaw 3#32 v.receivingCt2 ++ tail).length - tail.length)
          () m1 (encodeOptMessage PolynomialDecoder.encodeRaw 3#32 v.receivingCt2 ++ tail) tail.length 98 =
          some (finF, optRaw polyDecPoolPhys v.receivingCt2, optRaw polyDecPoolSlots6400 v.receivingCt2) := fun m1 hm1 => by
      simpa [Nat.add_zero] using step_optMsg (encN := PolynomialDecoder.encodeRaw)
        (costP := polyDecPoolPhys) (costS := polyDecPoolSlots6400)
        protoPrefixStep_chunked_ekSentCt1Received_mergeField protoPrefixStep_polynomialDecoder_mergeField
        (tag := 3#32) (by decide) (by decide) (d := 97) (f0M := ()) (f0N := ()) (curM := m1)
        (opt := v.receivingCt2) (rest := tail) (tail := tail) (rp := 0) (rs := 0) (Nat.le_refl _)
        (fun d0 hd => by have hl := len_lt_of_encodeOptMessage PolynomialDecoder.encodeRaw 3#32 (by rw [← hd]; omega); exact ⟨hl, polyDec_canon d0 tail 97 (hsl d0 hd) hl⟩)
        (fun _ _ _ _ h => by simp [chunkedESCRStepCanon, hm1, h])
        (fun _ _ d' _ h => ⟨{ m1 with receivingCt2 := some d' },
          by simp [V1State.Chunked.EkSentCt1Received.mergeField, mergeOptMessage, hm1, h, Bind.bind, Except.bind],
          (), mergeLoopCanon_base () _ tail 98⟩)
        (fun _ => ⟨(), mergeLoopCanon_base () m1 tail 98⟩)
    simpa [innerStatePoolPhys, innerStatePoolSlots6400] using
      step_optMsg (encN := V1State.Unchunked.EkSentCt1Received.encodeRaw)
        (costP := ucEkSentCt1RecvPoolPhys) (costS := ucEkSentCt1RecvPoolSlots6400)
        protoPrefixStep_chunked_ekSentCt1Received_mergeField protoPrefixStep_unchunked_ekSentCt1Received_mergeField
        (tag := 1#32) (by decide) (by decide) (d := 97) (f0M := ()) (f0N := (true, true)) (curM := default)
        (opt := v.uc) (rest := encodeOptMessage PolynomialDecoder.encodeRaw 3#32 v.receivingCt2 ++ tail) (tail := tail)
        (rp := optRaw polyDecPoolPhys v.receivingCt2) (rs := optRaw polyDecPoolSlots6400 v.receivingCt2) (len_le_append _ tail)
        (fun u hu => by have hl := len_lt_of_encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 (by rw [← hu]; omega); exact ⟨hl, ucEkSentCt1Recv_canon u _ hl⟩)
        (fun _ _ _ _ h => by simp [chunkedESCRStepCanon, show (default : V1State.Chunked.EkSentCt1Received).uc = none from rfl, h])
        (fun _ _ u' _ h => ⟨{ (default : V1State.Chunked.EkSentCt1Received) with uc := some u' },
          by simp [V1State.Chunked.EkSentCt1Received.mergeField, mergeOptMessage,
            show (default : V1State.Chunked.EkSentCt1Received).uc = none from rfl, h, Bind.bind, Except.bind], s2 _ rfl⟩)
        (fun _ => s2 default rfl)
  | noHeaderReceived v =>
    have hv : v.encodeRaw.length < 2 ^ 64 := by
      simp only [V1State.InnerState.encode, encodeMessage, List.length_append] at hlen; omega
    refine v1_sub_step chunkedNHRStepCanon 6#32 v tail _ _ (by decide) (by decide)
      protoPrefixStep_chunked_noHeaderReceived_mergeField hv ?_
      (fun _ _ h => by simp [v1StateStepCanon, v1_def_inner_none, h])
      (fun _ c' h => ⟨{ innerState := some (.noHeaderReceived c') },
        by simp [V1State.mergeField, V1State.InnerState.merge, v1_def_inner_none, h, Bind.bind, Except.bind]⟩)
    unfold V1State.Chunked.NoHeaderReceived.encodeRaw at hv ⊢; simp only [List.length_append] at hv; rw [List.append_assoc]
    have s2 : ∀ m1 : V1State.Chunked.NoHeaderReceived, m1.receivingHdr = none →
        ∃ finF, mergeLoopCanon V1State.Chunked.NoHeaderReceived.mergeField chunkedNHRStepCanon
          ((encodeOptMessage PolynomialDecoder.encodeRaw 2#32 v.receivingHdr ++ tail).length - tail.length)
          () m1 (encodeOptMessage PolynomialDecoder.encodeRaw 2#32 v.receivingHdr ++ tail) tail.length 98 =
          some (finF, optRaw polyDecPoolPhys v.receivingHdr, optRaw polyDecPoolSlots6400 v.receivingHdr) := fun m1 hm1 => by
      simpa [Nat.add_zero] using step_optMsg (encN := PolynomialDecoder.encodeRaw)
        (costP := polyDecPoolPhys) (costS := polyDecPoolSlots6400)
        protoPrefixStep_chunked_noHeaderReceived_mergeField protoPrefixStep_polynomialDecoder_mergeField
        (tag := 2#32) (by decide) (by decide) (d := 97) (f0M := ()) (f0N := ()) (curM := m1)
        (opt := v.receivingHdr) (rest := tail) (tail := tail) (rp := 0) (rs := 0) (Nat.le_refl _)
        (fun d0 hd => by have hl := len_lt_of_encodeOptMessage PolynomialDecoder.encodeRaw 2#32 (by rw [← hd]; omega); exact ⟨hl, polyDec_canon d0 tail 97 (hsl d0 hd) hl⟩)
        (fun _ _ _ _ h => by simp [chunkedNHRStepCanon, hm1, h])
        (fun _ _ d' _ h => ⟨{ m1 with receivingHdr := some d' },
          by simp [V1State.Chunked.NoHeaderReceived.mergeField, mergeOptMessage, hm1, h, Bind.bind, Except.bind],
          (), mergeLoopCanon_base () _ tail 98⟩)
        (fun _ => ⟨(), mergeLoopCanon_base () m1 tail 98⟩)
    simpa [innerStatePoolPhys, innerStatePoolSlots6400] using
      step_optMsg (encN := V1State.Unchunked.NoHeaderReceived.encodeRaw)
        (costP := fun u => optRaw authPoolPhys u.auth) (costS := fun u => optRaw authPoolSlots6400 u.auth)
        protoPrefixStep_chunked_noHeaderReceived_mergeField protoPrefixStep_unchunked_noHeaderReceived_mergeField
        (tag := 1#32) (by decide) (by decide) (d := 97) (f0M := ()) (f0N := ()) (curM := default)
        (opt := v.uc) (rest := encodeOptMessage PolynomialDecoder.encodeRaw 2#32 v.receivingHdr ++ tail) (tail := tail)
        (rp := optRaw polyDecPoolPhys v.receivingHdr) (rs := optRaw polyDecPoolSlots6400 v.receivingHdr) (len_le_append _ tail)
        (fun u hu => by have hl := len_lt_of_encodeOptMessage V1State.Unchunked.NoHeaderReceived.encodeRaw 1#32 (by rw [← hu]; omega); exact ⟨hl, ucNoHeaderRecv_canon u _ hl⟩)
        (fun _ _ _ _ h => by simp [chunkedNHRStepCanon, show (default : V1State.Chunked.NoHeaderReceived).uc = none from rfl, h])
        (fun _ _ u' _ h => ⟨{ (default : V1State.Chunked.NoHeaderReceived) with uc := some u' },
          by simp [V1State.Chunked.NoHeaderReceived.mergeField, mergeOptMessage,
            show (default : V1State.Chunked.NoHeaderReceived).uc = none from rfl, h, Bind.bind, Except.bind], s2 _ rfl⟩)
        (fun _ => s2 default rfl)
  | headerReceived v =>
    have hv : v.encodeRaw.length < 2 ^ 64 := by
      simp only [V1State.InnerState.encode, encodeMessage, List.length_append] at hlen; omega
    refine v1_sub_step chunkedHRStepCanon 7#32 v tail _ _ (by decide) (by decide)
      protoPrefixStep_chunked_headerReceived_mergeField hv ?_
      (fun _ _ h => by simp [v1StateStepCanon, v1_def_inner_none, h])
      (fun _ c' h => ⟨{ innerState := some (.headerReceived c') },
        by simp [V1State.mergeField, V1State.InnerState.merge, v1_def_inner_none, h, Bind.bind, Except.bind]⟩)
    unfold V1State.Chunked.HeaderReceived.encodeRaw at hv ⊢; simp only [List.length_append] at hv; rw [List.append_assoc]
    have s2 : ∀ m1 : V1State.Chunked.HeaderReceived, m1.receivingEk = none →
        ∃ finF, mergeLoopCanon V1State.Chunked.HeaderReceived.mergeField chunkedHRStepCanon
          ((encodeOptMessage PolynomialDecoder.encodeRaw 2#32 v.receivingEk ++ tail).length - tail.length)
          () m1 (encodeOptMessage PolynomialDecoder.encodeRaw 2#32 v.receivingEk ++ tail) tail.length 98 =
          some (finF, optRaw polyDecPoolPhys v.receivingEk, optRaw polyDecPoolSlots6400 v.receivingEk) := fun m1 hm1 => by
      simpa [Nat.add_zero] using step_optMsg (encN := PolynomialDecoder.encodeRaw)
        (costP := polyDecPoolPhys) (costS := polyDecPoolSlots6400)
        protoPrefixStep_chunked_headerReceived_mergeField protoPrefixStep_polynomialDecoder_mergeField
        (tag := 2#32) (by decide) (by decide) (d := 97) (f0M := ()) (f0N := ()) (curM := m1)
        (opt := v.receivingEk) (rest := tail) (tail := tail) (rp := 0) (rs := 0) (Nat.le_refl _)
        (fun d0 hd => by have hl := len_lt_of_encodeOptMessage PolynomialDecoder.encodeRaw 2#32 (by rw [← hd]; omega); exact ⟨hl, polyDec_canon d0 tail 97 (hsl d0 hd) hl⟩)
        (fun _ _ _ _ h => by simp [chunkedHRStepCanon, hm1, h])
        (fun _ _ d' _ h => ⟨{ m1 with receivingEk := some d' },
          by simp [V1State.Chunked.HeaderReceived.mergeField, mergeOptMessage, hm1, h, Bind.bind, Except.bind],
          (), mergeLoopCanon_base () _ tail 98⟩)
        (fun _ => ⟨(), mergeLoopCanon_base () m1 tail 98⟩)
    simpa [innerStatePoolPhys, innerStatePoolSlots6400] using
      step_optMsg (encN := V1State.Unchunked.HeaderReceived.encodeRaw)
        (costP := fun u => optRaw authPoolPhys u.auth + bytesFreshPoolPhys u.hdr.length)
        (costS := fun u => optRaw authPoolSlots6400 u.auth + bytesFreshPoolSlots6400 u.hdr.length)
        protoPrefixStep_chunked_headerReceived_mergeField protoPrefixStep_unchunked_headerReceived_mergeField
        (tag := 1#32) (by decide) (by decide) (d := 97) (f0M := ()) (f0N := true) (curM := default)
        (opt := v.uc) (rest := encodeOptMessage PolynomialDecoder.encodeRaw 2#32 v.receivingEk ++ tail) (tail := tail)
        (rp := optRaw polyDecPoolPhys v.receivingEk) (rs := optRaw polyDecPoolSlots6400 v.receivingEk) (len_le_append _ tail)
        (fun u hu => by have hl := len_lt_of_encodeOptMessage V1State.Unchunked.HeaderReceived.encodeRaw 1#32 (by rw [← hu]; omega); exact ⟨hl, ucHeaderRecv_canon u _ hl⟩)
        (fun _ _ _ _ h => by simp [chunkedHRStepCanon, show (default : V1State.Chunked.HeaderReceived).uc = none from rfl, h])
        (fun _ _ u' _ h => ⟨{ (default : V1State.Chunked.HeaderReceived) with uc := some u' },
          by simp [V1State.Chunked.HeaderReceived.mergeField, mergeOptMessage,
            show (default : V1State.Chunked.HeaderReceived).uc = none from rfl, h, Bind.bind, Except.bind], s2 _ rfl⟩)
        (fun _ => s2 default rfl)
  | ct1Sampled v =>
    have hv : v.encodeRaw.length < 2 ^ 64 := by
      simp only [V1State.InnerState.encode, encodeMessage, List.length_append] at hlen; omega
    refine v1_sub_step chunkedCSStepCanon 8#32 v tail _ _ (by decide) (by decide)
      protoPrefixStep_chunked_ct1Sampled_mergeField hv ?_
      (fun _ _ h => by simp [v1StateStepCanon, v1_def_inner_none, h])
      (fun _ c' h => ⟨{ innerState := some (.ct1Sampled c') },
        by simp [V1State.mergeField, V1State.InnerState.merge, v1_def_inner_none, h, Bind.bind, Except.bind]⟩)
    unfold V1State.Chunked.Ct1Sampled.encodeRaw at hv ⊢; simp only [List.length_append] at hv; simp only [List.append_assoc]
    have s3 : ∀ m2 : V1State.Chunked.Ct1Sampled, m2.receivingEk = none →
        ∃ finF, mergeLoopCanon V1State.Chunked.Ct1Sampled.mergeField chunkedCSStepCanon
          ((encodeOptMessage PolynomialDecoder.encodeRaw 3#32 v.receivingEk ++ tail).length - tail.length)
          () m2 (encodeOptMessage PolynomialDecoder.encodeRaw 3#32 v.receivingEk ++ tail) tail.length 98 =
          some (finF, optRaw polyDecPoolPhys v.receivingEk, optRaw polyDecPoolSlots6400 v.receivingEk) := fun m2 hm2 => by
      simpa [Nat.add_zero] using step_optMsg (encN := PolynomialDecoder.encodeRaw)
        (costP := polyDecPoolPhys) (costS := polyDecPoolSlots6400)
        protoPrefixStep_chunked_ct1Sampled_mergeField protoPrefixStep_polynomialDecoder_mergeField
        (tag := 3#32) (by decide) (by decide) (d := 97) (f0M := ()) (f0N := ()) (curM := m2)
        (opt := v.receivingEk) (rest := tail) (tail := tail) (rp := 0) (rs := 0) (Nat.le_refl _)
        (fun d0 hd => by have hl := len_lt_of_encodeOptMessage PolynomialDecoder.encodeRaw 3#32 (by rw [← hd]; omega); exact ⟨hl, polyDec_canon d0 tail 97 (hsl.2 d0 hd) hl⟩)
        (fun _ _ _ _ h => by simp [chunkedCSStepCanon, hm2, h])
        (fun _ _ d' _ h => ⟨{ m2 with receivingEk := some d' },
          by simp [V1State.Chunked.Ct1Sampled.mergeField, mergeOptMessage, hm2, h, Bind.bind, Except.bind],
          (), mergeLoopCanon_base () _ tail 98⟩)
        (fun _ => ⟨(), mergeLoopCanon_base () m2 tail 98⟩)
    have s2 : ∀ m1 : V1State.Chunked.Ct1Sampled, m1.sendingCt1 = none → m1.receivingEk = none →
        ∃ finF, mergeLoopCanon V1State.Chunked.Ct1Sampled.mergeField chunkedCSStepCanon
          ((encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingCt1 ++
            (encodeOptMessage PolynomialDecoder.encodeRaw 3#32 v.receivingEk ++ tail)).length - tail.length)
          () m1 (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingCt1 ++
            (encodeOptMessage PolynomialDecoder.encodeRaw 3#32 v.receivingEk ++ tail)) tail.length 98 =
          some (finF, optRaw polyEncPoolPhys v.sendingCt1 + optRaw polyDecPoolPhys v.receivingEk,
            optRaw polyEncPoolSlots6400 v.sendingCt1 + optRaw polyDecPoolSlots6400 v.receivingEk) := fun m1 hsc1 hre =>
      step_optMsg (encN := PolynomialEncoder.encodeRaw) (costP := polyEncPoolPhys) (costS := polyEncPoolSlots6400)
        protoPrefixStep_chunked_ct1Sampled_mergeField protoPrefixStep_polynomialEncoder_mergeField
        (tag := 2#32) (by decide) (by decide) (d := 97) (f0M := ()) (f0N := ()) (curM := m1)
        (opt := v.sendingCt1) (rest := encodeOptMessage PolynomialDecoder.encodeRaw 3#32 v.receivingEk ++ tail) (tail := tail)
        (rp := optRaw polyDecPoolPhys v.receivingEk) (rs := optRaw polyDecPoolSlots6400 v.receivingEk) (len_le_append _ tail)
        (fun e he => by have hl := len_lt_of_encodeOptMessage PolynomialEncoder.encodeRaw 2#32 (by rw [← he]; omega); exact ⟨hl, polyEnc_canon e _ 97 (hsl.1 e he).1 (hsl.1 e he).2 hl⟩)
        (fun _ _ _ _ h => by simp [chunkedCSStepCanon, hsc1, h])
        (fun _ _ e' _ h => ⟨{ m1 with sendingCt1 := some e' },
          by simp [V1State.Chunked.Ct1Sampled.mergeField, mergeOptMessage, hsc1, h, Bind.bind, Except.bind], s3 _ hre⟩)
        (fun _ => s3 m1 hre)
    simpa [innerStatePoolPhys, innerStatePoolSlots6400, Nat.add_assoc] using
      step_optMsg (encN := V1State.Unchunked.Ct1Sent.encodeRaw)
        (costP := ucCt1SentPoolPhys) (costS := ucCt1SentPoolSlots6400)
        protoPrefixStep_chunked_ct1Sampled_mergeField protoPrefixStep_unchunked_ct1Sent_mergeField
        (tag := 1#32) (by decide) (by decide) (d := 97) (f0M := ()) (f0N := (true, true, true)) (curM := default)
        (opt := v.uc)
        (rest := encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingCt1 ++
          (encodeOptMessage PolynomialDecoder.encodeRaw 3#32 v.receivingEk ++ tail)) (tail := tail)
        (rp := optRaw polyEncPoolPhys v.sendingCt1 + optRaw polyDecPoolPhys v.receivingEk)
        (rs := optRaw polyEncPoolSlots6400 v.sendingCt1 + optRaw polyDecPoolSlots6400 v.receivingEk)
        (Nat.le_trans (len_le_append _ tail) (len_le_append _ _))
        (fun u hu => by have hl := len_lt_of_encodeOptMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 (by rw [← hu]; omega); exact ⟨hl, ucCt1Sent_canon u _ hl⟩)
        (fun _ _ _ _ h => by simp [chunkedCSStepCanon, show (default : V1State.Chunked.Ct1Sampled).uc = none from rfl, h])
        (fun _ _ u' _ h => ⟨{ (default : V1State.Chunked.Ct1Sampled) with uc := some u' },
          by simp [V1State.Chunked.Ct1Sampled.mergeField, mergeOptMessage,
            show (default : V1State.Chunked.Ct1Sampled).uc = none from rfl, h, Bind.bind, Except.bind], s2 _ rfl rfl⟩)
        (fun _ => s2 default rfl rfl)
  | ekReceivedCt1Sampled v =>
    have hv : v.encodeRaw.length < 2 ^ 64 := by
      simp only [V1State.InnerState.encode, encodeMessage, List.length_append] at hlen; omega
    refine v1_sub_step chunkedERCSStepCanon 9#32 v tail _ _ (by decide) (by decide)
      protoPrefixStep_chunked_ekReceivedCt1Sampled_mergeField hv ?_
      (fun _ _ h => by simp [v1StateStepCanon, v1_def_inner_none, h])
      (fun _ c' h => ⟨{ innerState := some (.ekReceivedCt1Sampled c') },
        by simp [V1State.mergeField, V1State.InnerState.merge, v1_def_inner_none, h, Bind.bind, Except.bind]⟩)
    unfold V1State.Chunked.EkReceivedCt1Sampled.encodeRaw at hv ⊢; simp only [List.length_append] at hv; rw [List.append_assoc]
    have s2 : ∀ m1 : V1State.Chunked.EkReceivedCt1Sampled, m1.sendingCt1 = none →
        ∃ finF, mergeLoopCanon V1State.Chunked.EkReceivedCt1Sampled.mergeField chunkedERCSStepCanon
          ((encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingCt1 ++ tail).length - tail.length)
          () m1 (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingCt1 ++ tail) tail.length 98 =
          some (finF, optRaw polyEncPoolPhys v.sendingCt1, optRaw polyEncPoolSlots6400 v.sendingCt1) := fun m1 hm1 => by
      simpa [Nat.add_zero] using step_optMsg (encN := PolynomialEncoder.encodeRaw)
        (costP := polyEncPoolPhys) (costS := polyEncPoolSlots6400)
        protoPrefixStep_chunked_ekReceivedCt1Sampled_mergeField protoPrefixStep_polynomialEncoder_mergeField
        (tag := 2#32) (by decide) (by decide) (d := 97) (f0M := ()) (f0N := ()) (curM := m1)
        (opt := v.sendingCt1) (rest := tail) (tail := tail) (rp := 0) (rs := 0) (Nat.le_refl _)
        (fun e he => by have hl := len_lt_of_encodeOptMessage PolynomialEncoder.encodeRaw 2#32 (by rw [← he]; omega); exact ⟨hl, polyEnc_canon e tail 97 (hsl e he).1 (hsl e he).2 hl⟩)
        (fun _ _ _ _ h => by simp [chunkedERCSStepCanon, hm1, h])
        (fun _ _ e' _ h => ⟨{ m1 with sendingCt1 := some e' },
          by simp [V1State.Chunked.EkReceivedCt1Sampled.mergeField, mergeOptMessage, hm1, h, Bind.bind, Except.bind],
          (), mergeLoopCanon_base () _ tail 98⟩)
        (fun _ => ⟨(), mergeLoopCanon_base () m1 tail 98⟩)
    simpa [innerStatePoolPhys, innerStatePoolSlots6400] using
      step_optMsg (encN := V1State.Unchunked.Ct1SentEkReceived.encodeRaw)
        (costP := fun u => optRaw authPoolPhys u.auth + bytesFreshPoolPhys u.es.length +
          bytesFreshPoolPhys u.ek.length + bytesFreshPoolPhys u.ct1.length)
        (costS := fun u => optRaw authPoolSlots6400 u.auth + bytesFreshPoolSlots6400 u.es.length +
          bytesFreshPoolSlots6400 u.ek.length + bytesFreshPoolSlots6400 u.ct1.length)
        protoPrefixStep_chunked_ekReceivedCt1Sampled_mergeField protoPrefixStep_unchunked_ct1SentEkReceived_mergeField
        (tag := 1#32) (by decide) (by decide) (d := 97) (f0M := ()) (f0N := (true, true, true)) (curM := default)
        (opt := v.uc) (rest := encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingCt1 ++ tail) (tail := tail)
        (rp := optRaw polyEncPoolPhys v.sendingCt1) (rs := optRaw polyEncPoolSlots6400 v.sendingCt1) (len_le_append _ tail)
        (fun u hu => by have hl := len_lt_of_encodeOptMessage V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 (by rw [← hu]; omega); exact ⟨hl, ucCt1SentEkRecv_canon u _ hl⟩)
        (fun _ _ _ _ h => by simp [chunkedERCSStepCanon, show (default : V1State.Chunked.EkReceivedCt1Sampled).uc = none from rfl, h])
        (fun _ _ u' _ h => ⟨{ (default : V1State.Chunked.EkReceivedCt1Sampled) with uc := some u' },
          by simp [V1State.Chunked.EkReceivedCt1Sampled.mergeField, mergeOptMessage,
            show (default : V1State.Chunked.EkReceivedCt1Sampled).uc = none from rfl, h, Bind.bind, Except.bind], s2 _ rfl⟩)
        (fun _ => s2 default rfl)
  | ct1Acknowledged v =>
    have hv : v.encodeRaw.length < 2 ^ 64 := by
      simp only [V1State.InnerState.encode, encodeMessage, List.length_append] at hlen; omega
    refine v1_sub_step chunkedCAStepCanon 10#32 v tail _ _ (by decide) (by decide)
      protoPrefixStep_chunked_ct1Acknowledged_mergeField hv ?_
      (fun _ _ h => by simp [v1StateStepCanon, v1_def_inner_none, h])
      (fun _ c' h => ⟨{ innerState := some (.ct1Acknowledged c') },
        by simp [V1State.mergeField, V1State.InnerState.merge, v1_def_inner_none, h, Bind.bind, Except.bind]⟩)
    unfold V1State.Chunked.Ct1Acknowledged.encodeRaw at hv ⊢; simp only [List.length_append] at hv; rw [List.append_assoc]
    have s2 : ∀ m1 : V1State.Chunked.Ct1Acknowledged, m1.receivingEk = none →
        ∃ finF, mergeLoopCanon V1State.Chunked.Ct1Acknowledged.mergeField chunkedCAStepCanon
          ((encodeOptMessage PolynomialDecoder.encodeRaw 2#32 v.receivingEk ++ tail).length - tail.length)
          () m1 (encodeOptMessage PolynomialDecoder.encodeRaw 2#32 v.receivingEk ++ tail) tail.length 98 =
          some (finF, optRaw polyDecPoolPhys v.receivingEk, optRaw polyDecPoolSlots6400 v.receivingEk) := fun m1 hm1 => by
      simpa [Nat.add_zero] using step_optMsg (encN := PolynomialDecoder.encodeRaw)
        (costP := polyDecPoolPhys) (costS := polyDecPoolSlots6400)
        protoPrefixStep_chunked_ct1Acknowledged_mergeField protoPrefixStep_polynomialDecoder_mergeField
        (tag := 2#32) (by decide) (by decide) (d := 97) (f0M := ()) (f0N := ()) (curM := m1)
        (opt := v.receivingEk) (rest := tail) (tail := tail) (rp := 0) (rs := 0) (Nat.le_refl _)
        (fun d0 hd => by have hl := len_lt_of_encodeOptMessage PolynomialDecoder.encodeRaw 2#32 (by rw [← hd]; omega); exact ⟨hl, polyDec_canon d0 tail 97 (hsl d0 hd) hl⟩)
        (fun _ _ _ _ h => by simp [chunkedCAStepCanon, hm1, h])
        (fun _ _ d' _ h => ⟨{ m1 with receivingEk := some d' },
          by simp [V1State.Chunked.Ct1Acknowledged.mergeField, mergeOptMessage, hm1, h, Bind.bind, Except.bind],
          (), mergeLoopCanon_base () _ tail 98⟩)
        (fun _ => ⟨(), mergeLoopCanon_base () m1 tail 98⟩)
    simpa [innerStatePoolPhys, innerStatePoolSlots6400] using
      step_optMsg (encN := V1State.Unchunked.Ct1Sent.encodeRaw)
        (costP := ucCt1SentPoolPhys) (costS := ucCt1SentPoolSlots6400)
        protoPrefixStep_chunked_ct1Acknowledged_mergeField protoPrefixStep_unchunked_ct1Sent_mergeField
        (tag := 1#32) (by decide) (by decide) (d := 97) (f0M := ()) (f0N := (true, true, true)) (curM := default)
        (opt := v.uc) (rest := encodeOptMessage PolynomialDecoder.encodeRaw 2#32 v.receivingEk ++ tail) (tail := tail)
        (rp := optRaw polyDecPoolPhys v.receivingEk) (rs := optRaw polyDecPoolSlots6400 v.receivingEk) (len_le_append _ tail)
        (fun u hu => by have hl := len_lt_of_encodeOptMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 (by rw [← hu]; omega); exact ⟨hl, ucCt1Sent_canon u _ hl⟩)
        (fun _ _ _ _ h => by simp [chunkedCAStepCanon, show (default : V1State.Chunked.Ct1Acknowledged).uc = none from rfl, h])
        (fun _ _ u' _ h => ⟨{ (default : V1State.Chunked.Ct1Acknowledged) with uc := some u' },
          by simp [V1State.Chunked.Ct1Acknowledged.mergeField, mergeOptMessage,
            show (default : V1State.Chunked.Ct1Acknowledged).uc = none from rfl, h, Bind.bind, Except.bind], s2 _ rfl⟩)
        (fun _ => s2 default rfl)
  | ct2Sampled v =>
    have hv : v.encodeRaw.length < 2 ^ 64 := by
      simp only [V1State.InnerState.encode, encodeMessage, List.length_append] at hlen; omega
    refine v1_sub_step chunkedC2SStepCanon 11#32 v tail _ _ (by decide) (by decide)
      protoPrefixStep_chunked_ct2Sampled_mergeField hv ?_
      (fun _ _ h => by simp [v1StateStepCanon, v1_def_inner_none, h])
      (fun _ c' h => ⟨{ innerState := some (.ct2Sampled c') },
        by simp [V1State.mergeField, V1State.InnerState.merge, v1_def_inner_none, h, Bind.bind, Except.bind]⟩)
    unfold V1State.Chunked.Ct2Sampled.encodeRaw at hv ⊢; simp only [List.length_append] at hv; rw [List.append_assoc]
    have s2 : ∀ m1 : V1State.Chunked.Ct2Sampled, m1.sendingCt2 = none →
        ∃ finF, mergeLoopCanon V1State.Chunked.Ct2Sampled.mergeField chunkedC2SStepCanon
          ((encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingCt2 ++ tail).length - tail.length)
          () m1 (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingCt2 ++ tail) tail.length 98 =
          some (finF, optRaw polyEncPoolPhys v.sendingCt2, optRaw polyEncPoolSlots6400 v.sendingCt2) := fun m1 hm1 => by
      simpa [Nat.add_zero] using step_optMsg (encN := PolynomialEncoder.encodeRaw)
        (costP := polyEncPoolPhys) (costS := polyEncPoolSlots6400)
        protoPrefixStep_chunked_ct2Sampled_mergeField protoPrefixStep_polynomialEncoder_mergeField
        (tag := 2#32) (by decide) (by decide) (d := 97) (f0M := ()) (f0N := ()) (curM := m1)
        (opt := v.sendingCt2) (rest := tail) (tail := tail) (rp := 0) (rs := 0) (Nat.le_refl _)
        (fun e he => by have hl := len_lt_of_encodeOptMessage PolynomialEncoder.encodeRaw 2#32 (by rw [← he]; omega); exact ⟨hl, polyEnc_canon e tail 97 (hsl e he).1 (hsl e he).2 hl⟩)
        (fun _ _ _ _ h => by simp [chunkedC2SStepCanon, hm1, h])
        (fun _ _ e' _ h => ⟨{ m1 with sendingCt2 := some e' },
          by simp [V1State.Chunked.Ct2Sampled.mergeField, mergeOptMessage, hm1, h, Bind.bind, Except.bind],
          (), mergeLoopCanon_base () _ tail 98⟩)
        (fun _ => ⟨(), mergeLoopCanon_base () m1 tail 98⟩)
    simpa [innerStatePoolPhys, innerStatePoolSlots6400] using
      step_optMsg (encN := V1State.Unchunked.Ct2Sent.encodeRaw)
        (costP := fun u => optRaw authPoolPhys u.auth) (costS := fun u => optRaw authPoolSlots6400 u.auth)
        protoPrefixStep_chunked_ct2Sampled_mergeField protoPrefixStep_unchunked_ct2Sent_mergeField
        (tag := 1#32) (by decide) (by decide) (d := 97) (f0M := ()) (f0N := ()) (curM := default)
        (opt := v.uc) (rest := encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingCt2 ++ tail) (tail := tail)
        (rp := optRaw polyEncPoolPhys v.sendingCt2) (rs := optRaw polyEncPoolSlots6400 v.sendingCt2) (len_le_append _ tail)
        (fun u hu => by have hl := len_lt_of_encodeOptMessage V1State.Unchunked.Ct2Sent.encodeRaw 1#32 (by rw [← hu]; omega); exact ⟨hl, ucCt2Sent_canon u _ hl⟩)
        (fun _ _ _ _ h => by simp [chunkedC2SStepCanon, show (default : V1State.Chunked.Ct2Sampled).uc = none from rfl, h])
        (fun _ _ u' _ h => ⟨{ (default : V1State.Chunked.Ct2Sampled) with uc := some u' },
          by simp [V1State.Chunked.Ct2Sampled.mergeField, mergeOptMessage,
            show (default : V1State.Chunked.Ct2Sampled).uc = none from rfl, h, Bind.bind, Except.bind], s2 _ rfl⟩)
        (fun _ => s2 default rfl)

/-! ## 5. `VersionNegotiationPB`, `ChainEpochPB`, `ChainPB`, & Top-Level `PqRatchetState` -/

private theorem vn_canon (m : VersionNegotiationPB) (tail : List (BitVec 8))
    (hlen : m.encodeRaw.length < 2 ^ 64) :
    ∃ finF, mergeLoopCanon VersionNegotiationPB.mergeField vnStepCanon
      ((m.encodeRaw ++ tail).length - tail.length) true default (m.encodeRaw ++ tail) tail.length 99 =
      some (finF, vnPoolPhys m, vnPoolSlots6400 m) := by
  unfold VersionNegotiationPB.encodeRaw at hlen ⊢; unfold vnPoolPhys vnPoolSlots6400
  simp only [List.length_append] at hlen; simp only [List.append_assoc]
  have hak : m.authKey.length < 2 ^ 64 := len_lt_of_encodeBytesField 1#32 (by omega)
  have step4 : ∀ (fr : Bool) (m3 : VersionNegotiationPB), m3.chainParams = none →
      ∃ finF, mergeLoopCanon VersionNegotiationPB.mergeField vnStepCanon
        ((encodeOptMessage ChainParamsPB.encodeRaw 4#32 m.chainParams ++ tail).length - tail.length)
        fr m3 (encodeOptMessage ChainParamsPB.encodeRaw 4#32 m.chainParams ++ tail) tail.length 99 =
        some (finF, 0, 0) := fun fr m3 hm3 => by
    have hres : ∃ finF, mergeLoopCanon VersionNegotiationPB.mergeField vnStepCanon
        ((encodeOptMessage ChainParamsPB.encodeRaw 4#32 m.chainParams ++ tail).length - tail.length)
        fr m3 (encodeOptMessage ChainParamsPB.encodeRaw 4#32 m.chainParams ++ tail) tail.length 99 =
        some (finF, optRaw (fun _ => 0) m.chainParams + 0, optRaw (fun _ => 0) m.chainParams + 0) :=
      step_optMsg (encN := ChainParamsPB.encodeRaw)
        (costP := fun _ => 0) (costS := fun _ => 0)
        protoPrefixStep_versionNegotiationPB_mergeField protoPrefixStep_chainParamsPB_mergeField
        (tag := 4#32) (by decide) (by decide) (d := 98) (f0M := fr) (f0N := ()) (curM := m3)
        (opt := m.chainParams) (rest := tail) (tail := tail) (rp := 0) (rs := 0) (Nat.le_refl _)
        (fun cp hcp => ⟨len_lt_of_encodeOptMessage ChainParamsPB.encodeRaw 4#32 (by rw [← hcp]; omega), chainParams_canon cp tail 98⟩)
        (fun _ _ _ _ h => by simp [vnStepCanon, hm3, h])
        (fun _ _ cp' _ h => ⟨{ m3 with chainParams := some cp' },
          by simp [VersionNegotiationPB.mergeField, mergeOptMessage, hm3, h, Bind.bind, Except.bind],
          fr, mergeLoopCanon_base fr _ tail 99⟩)
        (fun _ => ⟨fr, mergeLoopCanon_base fr m3 tail 99⟩)
    simpa [optRaw_zero] using hres
  have step3 : ∀ (fr : Bool) (m2 : VersionNegotiationPB), m2.chainParams = none →
      ∃ finF, mergeLoopCanon VersionNegotiationPB.mergeField vnStepCanon
        ((encodeInt32Field 3#32 m.minVersion ++
          (encodeOptMessage ChainParamsPB.encodeRaw 4#32 m.chainParams ++ tail)).length - tail.length)
        fr m2 (encodeInt32Field 3#32 m.minVersion ++
          (encodeOptMessage ChainParamsPB.encodeRaw 4#32 m.chainParams ++ tail)) tail.length 99 =
        some (finF, 0, 0) := fun fr m2 hm2 =>
    step_scalar protoPrefixStep_versionNegotiationPB_mergeField (by decide) (by decide)
      (encodeInt32Field_append 3#32 m.minVersion _) (len_le_append _ tail) (fun _ => rfl)
      (fun _ => ⟨{ m2 with minVersion := m.minVersion },
        by simp [VersionNegotiationPB.mergeField, mergeInt32_encode, Bind.bind, Except.bind], step4 fr _ hm2⟩)
      (fun _ => step4 fr m2 hm2)
  have step2 : ∀ (fr : Bool) (m1 : VersionNegotiationPB), m1.chainParams = none →
      ∃ finF, mergeLoopCanon VersionNegotiationPB.mergeField vnStepCanon
        ((encodeInt32Field 2#32 m.direction ++ (encodeInt32Field 3#32 m.minVersion ++
          (encodeOptMessage ChainParamsPB.encodeRaw 4#32 m.chainParams ++ tail))).length - tail.length)
        fr m1 (encodeInt32Field 2#32 m.direction ++ (encodeInt32Field 3#32 m.minVersion ++
          (encodeOptMessage ChainParamsPB.encodeRaw 4#32 m.chainParams ++ tail))) tail.length 99 =
        some (finF, 0, 0) := fun fr m1 hm1 =>
    step_scalar protoPrefixStep_versionNegotiationPB_mergeField (by decide) (by decide)
      (encodeInt32Field_append 2#32 m.direction _) (Nat.le_trans (len_le_append _ tail) (len_le_append _ _))
      (fun _ => rfl)
      (fun _ => ⟨{ m1 with direction := m.direction },
        by simp [VersionNegotiationPB.mergeField, mergeInt32_encode, Bind.bind, Except.bind], step3 fr _ hm1⟩)
      (fun _ => step3 fr m1 hm1)
  simpa [Nat.add_zero] using step_bytes (f1 := false) protoPrefixStep_versionNegotiationPB_mergeField
    (by decide) (by decide) hak
    (Nat.le_trans (len_le_append _ tail) (Nat.le_trans (len_le_append _ _) (len_le_append _ _)))
    (fun hmb hp hs => by simp [vnStepCanon, hmb, hp, hs, Except.toOption])
    (fun hmb => ⟨{ (default : VersionNegotiationPB) with authKey := m.authKey },
      by simp [VersionNegotiationPB.mergeField, hmb, Bind.bind, Except.bind], step2 false _ rfl⟩)
    (fun _ => step2 true default rfl)

private theorem chainEpoch_canon (m : ChainEpochPB) (tail : List (BitVec 8))
    (hlen : m.encodeRaw.length < 2 ^ 64) :
    ∃ finF, mergeLoopCanon ChainEpochPB.mergeField chainEpochStepCanon
      ((m.encodeRaw ++ tail).length - tail.length) () default (m.encodeRaw ++ tail) tail.length 98 =
      some (finF, chainEpochPoolPhys m, chainEpochPoolSlots6400 m) := by
  unfold ChainEpochPB.encodeRaw at hlen ⊢; unfold chainEpochPoolPhys chainEpochPoolSlots6400
  simp only [List.length_append] at hlen; rw [List.append_assoc]
  have ed_lens : ∀ ed : EpochDirectionPB, ed.encodeRaw.length < 2 ^ 64 →
      ed.next.length < 2 ^ 64 ∧ ed.prev.length < 2 ^ 64 := fun ed hed => by
    unfold EpochDirectionPB.encodeRaw at hed; simp only [List.length_append] at hed
    exact ⟨len_lt_of_encodeBytesField 2#32 (by omega), len_lt_of_encodeBytesField 3#32 (by omega)⟩
  have s2 : ∀ m1 : ChainEpochPB, m1.recv = none →
      ∃ finF, mergeLoopCanon ChainEpochPB.mergeField chainEpochStepCanon
        ((encodeOptMessage EpochDirectionPB.encodeRaw 2#32 m.recv ++ tail).length - tail.length)
        () m1 (encodeOptMessage EpochDirectionPB.encodeRaw 2#32 m.recv ++ tail) tail.length 98 =
        some (finF, optRaw epochDirPoolPhys m.recv, optRaw epochDirPoolSlots6400 m.recv) := fun m1 hm1 => by
    simpa [Nat.add_zero] using step_optMsg (encN := EpochDirectionPB.encodeRaw)
      (costP := epochDirPoolPhys) (costS := epochDirPoolSlots6400)
      protoPrefixStep_chainEpochPB_mergeField protoPrefixStep_epochDirectionPB_mergeField
      (tag := 2#32) (by decide) (by decide) (d := 97) (f0M := ()) (f0N := (true, true)) (curM := m1)
      (opt := m.recv) (rest := tail) (tail := tail) (rp := 0) (rs := 0) (Nat.le_refl _)
      (fun ed hed => by
        have hl := len_lt_of_encodeOptMessage EpochDirectionPB.encodeRaw 2#32 (by rw [← hed]; omega)
        exact ⟨hl, epochDir_canon ed tail 97 (ed_lens ed hl).1 (ed_lens ed hl).2⟩)
      (fun _ _ _ _ h => by simp [chainEpochStepCanon, hm1, h])
      (fun _ _ ed' _ h => ⟨{ m1 with recv := some ed' },
        by simp [ChainEpochPB.mergeField, mergeOptMessage, hm1, h, Bind.bind, Except.bind],
        (), mergeLoopCanon_base () _ tail 98⟩)
      (fun _ => ⟨(), mergeLoopCanon_base () m1 tail 98⟩)
  exact step_optMsg (encN := EpochDirectionPB.encodeRaw)
    (costP := epochDirPoolPhys) (costS := epochDirPoolSlots6400)
    protoPrefixStep_chainEpochPB_mergeField protoPrefixStep_epochDirectionPB_mergeField
    (tag := 1#32) (by decide) (by decide) (d := 97) (f0M := ()) (f0N := (true, true)) (curM := default)
    (opt := m.send) (rest := encodeOptMessage EpochDirectionPB.encodeRaw 2#32 m.recv ++ tail) (tail := tail)
    (rp := optRaw epochDirPoolPhys m.recv) (rs := optRaw epochDirPoolSlots6400 m.recv) (len_le_append _ tail)
    (fun ed hed => by
      have hl := len_lt_of_encodeOptMessage EpochDirectionPB.encodeRaw 1#32 (by rw [← hed]; omega)
      exact ⟨hl, epochDir_canon ed _ 97 (ed_lens ed hl).1 (ed_lens ed hl).2⟩)
    (fun _ _ _ _ h => by simp [chainEpochStepCanon, show (default : ChainEpochPB).send = none from rfl, h])
    (fun _ _ ed' _ h => ⟨{ (default : ChainEpochPB) with send := some ed' },
      by simp [ChainEpochPB.mergeField, mergeOptMessage, show (default : ChainEpochPB).send = none from rfl, h,
        Bind.bind, Except.bind], s2 _ rfl⟩)
    (fun _ => s2 default rfl)

private theorem chain_links_canon (tail : List (BitVec 8)) :
    ∀ (eps : List ChainEpochPB) (m0 : ChainPB) (rest : List (BitVec 8)) (rp rs : Nat),
      m0.links.length + eps.length ≤ 4 → (∀ ep ∈ eps, ep.encodeRaw.length < 2 ^ 64) → tail.length ≤ rest.length →
      (∀ m', m'.params = m0.params →
        ∃ finF, mergeLoopCanon ChainPB.mergeField chainStepCanon (rest.length - tail.length)
          true m' rest tail.length 99 = some (finF, rp, rs)) →
      ∃ finF, mergeLoopCanon ChainPB.mergeField chainStepCanon
        ((encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 eps ++ rest).length - tail.length)
        true m0 (encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 eps ++ rest) tail.length 99 =
        some (finF,
          (if m0.links.length = 0 ∧ eps ≠ [] then poolAllocPhys 448 else 0) + (eps.map chainEpochPoolPhys).sum + rp,
          (if m0.links.length = 0 ∧ eps ≠ [] then poolAllocSlots6400 448 else 0) + (eps.map chainEpochPoolSlots6400).sum + rs)
  | [], m0, rest, rp, rs, _, _, _, hrest => by
    obtain ⟨finF, h⟩ := hrest m0 rfl; exact ⟨finF, by simpa using h⟩
  | ep :: eps, m0, rest, rp, rs, hlen, hep_lt, htail, hrest => by
    rw [encodeRepeatedMessage_cons_append]
    have hep := hep_lt ep (List.mem_cons_self ..)
    obtain ⟨_, hloop_ep⟩ := chainEpoch_canon ep (encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 eps ++ rest) hep
    obtain ⟨hmsg, ep', hmer⟩ := mergeMsgCanon_and_msg_of_loop protoPrefixStep_chainEpochPB_mergeField hep hloop_ep
    obtain ⟨finF, ih⟩ := chain_links_canon tail eps { m0 with links := m0.links ++ [ep'] } rest rp rs
      (by simp at hlen ⊢; omega) (fun e he => hep_lt e (List.mem_cons_of_mem _ he)) htail (fun m' hp' => hrest m' hp')
    have hne0 : ({ m0 with links := m0.links ++ [ep'] } : ChainPB).links.length ≠ 0 := by simp
    simp only [hne0, false_and, ↓reduceIte, Nat.zero_add] at ih
    let body := encodeVarint (BitVec.ofNat 64 ep.encodeRaw.length) ++
      (ep.encodeRaw ++ (encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 eps ++ rest))
    have hstep := mergeLoopCanon_step_key protoPrefixStep_chainPB_mergeField
      (by decide) (by decide)
      (Nat.le_trans htail (Nat.le_trans (len_le_append _ rest) (Nat.le_trans (len_le_append _ _) (len_le_append _ _))))
      (show chainStepCanon true m0 3#32 .lengthDelimited body =
          some (true, (if m0.links.length = 0 then poolAllocPhys 448 else 0) + chainEpochPoolPhys ep,
            (if m0.links.length = 0 then poolAllocSlots6400 448 else 0) + chainEpochPoolSlots6400 ep) by
        simp [chainStepCanon, body, show m0.links.length < 4 by simp at hlen; omega, hmsg])
      (show ChainPB.mergeField m0 3#32 .lengthDelimited body 99 =
          .ok ({ m0 with links := m0.links ++ [ep'] }, encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 eps ++ rest) by
        simp [ChainPB.mergeField, body, mergeRepeatedMessage, hmer, Bind.bind, Except.bind])
      ih
    refine ⟨finF, ?_⟩
    by_cases hm0 : m0.links.length = 0
    · simp only [hm0, ne_eq, reduceCtorEq, not_false_eq_true, and_true, ↓reduceIte, List.map_cons,
        List.sum_cons] at hstep ⊢
      simpa [Nat.add_assoc] using hstep
    · simp only [hm0, false_and, ↓reduceIte, List.map_cons, List.sum_cons] at hstep ⊢
      simpa [Nat.add_assoc] using hstep

private theorem chain_canon (m : ChainPB) (tail : List (BitVec 8))
    (hlinks : m.links.length ≤ 4) (hlen : m.encodeRaw.length < 2 ^ 64) :
    ∃ finF, mergeLoopCanon ChainPB.mergeField chainStepCanon
      ((m.encodeRaw ++ tail).length - tail.length) true default (m.encodeRaw ++ tail) tail.length 99 =
      some (finF, chainPoolPhys m, chainPoolSlots6400 m) := by
  have hep_lt : ∀ ep ∈ m.links, ep.encodeRaw.length < 2 ^ 64 := by
    have hrec : ∀ (eps : List ChainEpochPB) (ep : ChainEpochPB),
        ep ∈ eps → ep.encodeRaw.length ≤ (encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 eps).length := by
      intro eps ep hmem; induction eps with
      | nil => nomatch hmem
      | cons x xs ih =>
        rw [show encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 (x :: xs) =
            encodeKey 3#32 .lengthDelimited ++ (encodeVarint (BitVec.ofNat 64 x.encodeRaw.length) ++
              (x.encodeRaw ++ encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 xs)) by
          simpa using encodeRepeatedMessage_cons_append ChainEpochPB.encodeRaw 3#32 x xs []]
        simp only [List.length_append]
        rcases List.mem_cons.mp hmem with rfl | htl
        · omega
        · have := ih htl; omega
    intro ep hep; have h1 := hrec m.links ep hep
    unfold ChainPB.encodeRaw at hlen; simp only [List.length_append] at hlen; omega
  unfold ChainPB.encodeRaw at hlen ⊢; unfold chainPoolPhys chainPoolSlots6400 chainLinksPoolPhys chainLinksPoolSlots6400
  simp only [List.length_append] at hlen; simp only [List.append_assoc]
  have hnr : m.nextRoot.length < 2 ^ 64 := len_lt_of_encodeBytesField 4#32 (by omega)
  have step6 : ∀ (fr : Bool) (m5 : ChainPB), m5.params = none →
      ∃ finF, mergeLoopCanon ChainPB.mergeField chainStepCanon
        ((encodeOptMessage ChainParamsPB.encodeRaw 6#32 m.params ++ tail).length - tail.length)
        fr m5 (encodeOptMessage ChainParamsPB.encodeRaw 6#32 m.params ++ tail) tail.length 99 = some (finF, 0, 0) := fun fr m5 hm5 => by
    have hres : ∃ finF, mergeLoopCanon ChainPB.mergeField chainStepCanon
        ((encodeOptMessage ChainParamsPB.encodeRaw 6#32 m.params ++ tail).length - tail.length)
        fr m5 (encodeOptMessage ChainParamsPB.encodeRaw 6#32 m.params ++ tail) tail.length 99 =
        some (finF, optRaw (fun _ => 0) m.params + 0, optRaw (fun _ => 0) m.params + 0) :=
      step_optMsg (encN := ChainParamsPB.encodeRaw) (costP := fun _ => 0) (costS := fun _ => 0)
        protoPrefixStep_chainPB_mergeField protoPrefixStep_chainParamsPB_mergeField
        (tag := 6#32) (by decide) (by decide) (d := 98) (f0M := fr) (f0N := ()) (curM := m5)
        (opt := m.params) (rest := tail) (tail := tail) (rp := 0) (rs := 0) (Nat.le_refl _)
        (fun cp hcp => ⟨len_lt_of_encodeOptMessage ChainParamsPB.encodeRaw 6#32 (by rw [← hcp]; omega), chainParams_canon cp tail 98⟩)
        (fun _ _ _ _ h => by simp [chainStepCanon, hm5, h])
        (fun _ _ cp' _ h => ⟨{ m5 with params := some cp' },
          by simp [ChainPB.mergeField, mergeOptMessage, hm5, h, Bind.bind, Except.bind],
          fr, mergeLoopCanon_base fr _ tail 99⟩)
        (fun _ => ⟨fr, mergeLoopCanon_base fr m5 tail 99⟩)
    simpa [optRaw_zero] using hres
  have step5 : ∀ (fr : Bool) (m4 : ChainPB), m4.params = none →
      ∃ finF, mergeLoopCanon ChainPB.mergeField chainStepCanon
        ((encodeUint64Field 5#32 m.sendEpoch ++
          (encodeOptMessage ChainParamsPB.encodeRaw 6#32 m.params ++ tail)).length - tail.length)
        fr m4 (encodeUint64Field 5#32 m.sendEpoch ++
          (encodeOptMessage ChainParamsPB.encodeRaw 6#32 m.params ++ tail)) tail.length 99 = some (finF, 0, 0) := fun fr m4 hm4 =>
    step_scalar protoPrefixStep_chainPB_mergeField (by decide) (by decide)
      (encodeUint64Field_append 5#32 m.sendEpoch _) (len_le_append _ tail) (fun _ => rfl)
      (fun _ => ⟨{ m4 with sendEpoch := m.sendEpoch },
        by simp [ChainPB.mergeField, mergeUint64_encode, Bind.bind, Except.bind], step6 fr _ hm4⟩)
      (fun _ => step6 fr m4 hm4)
  have step4 : ∀ m3 : ChainPB, m3.params = none →
      ∃ finF, mergeLoopCanon ChainPB.mergeField chainStepCanon
        ((encodeBytesField 4#32 m.nextRoot ++ (encodeUint64Field 5#32 m.sendEpoch ++
          (encodeOptMessage ChainParamsPB.encodeRaw 6#32 m.params ++ tail))).length - tail.length)
        true m3 (encodeBytesField 4#32 m.nextRoot ++ (encodeUint64Field 5#32 m.sendEpoch ++
          (encodeOptMessage ChainParamsPB.encodeRaw 6#32 m.params ++ tail))) tail.length 99 =
        some (finF, bytesFreshPoolPhys m.nextRoot.length, bytesFreshPoolSlots6400 m.nextRoot.length) := fun m3 hm3 => by
    simpa [Nat.add_zero] using step_bytes (f1 := false) protoPrefixStep_chainPB_mergeField
      (by decide) (by decide) hnr (Nat.le_trans (len_le_append _ tail) (len_le_append _ _))
      (fun hmb hp hs => by simp [chainStepCanon, hmb, hp, hs, Except.toOption])
      (fun hmb => ⟨{ m3 with nextRoot := m.nextRoot },
        by simp [ChainPB.mergeField, hmb, Bind.bind, Except.bind], step5 false _ hm3⟩)
      (fun _ => step5 true m3 hm3)
  have step3 : ∀ m2 : ChainPB, m2.links = [] → m2.params = none →
      ∃ finF, mergeLoopCanon ChainPB.mergeField chainStepCanon
        ((encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 m.links ++
          (encodeBytesField 4#32 m.nextRoot ++ (encodeUint64Field 5#32 m.sendEpoch ++
            (encodeOptMessage ChainParamsPB.encodeRaw 6#32 m.params ++ tail)))).length - tail.length)
        true m2 (encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 m.links ++
          (encodeBytesField 4#32 m.nextRoot ++ (encodeUint64Field 5#32 m.sendEpoch ++
            (encodeOptMessage ChainParamsPB.encodeRaw 6#32 m.params ++ tail)))) tail.length 99 =
        some (finF,
          (if m.links = [] then 0 else poolAllocPhys 448) + (m.links.map chainEpochPoolPhys).sum + bytesFreshPoolPhys m.nextRoot.length,
          (if m.links = [] then 0 else poolAllocSlots6400 448) + (m.links.map chainEpochPoolSlots6400).sum + bytesFreshPoolSlots6400 m.nextRoot.length) := fun m2 hlk hpr => by
    obtain ⟨finF, h⟩ := chain_links_canon tail m.links m2 _ _ _ (by simp [hlk, hlinks]) hep_lt
      (Nat.le_trans (len_le_append _ tail) (Nat.le_trans (len_le_append _ _) (len_le_append _ _)))
      (fun m' hp' => step4 m' (hp'.trans hpr))
    exact ⟨finF, by by_cases he : m.links = [] <;> simpa [hlk, he] using h⟩
  have step2 : ∀ m1 : ChainPB, m1.links = [] → m1.params = none →
      ∃ finF, mergeLoopCanon ChainPB.mergeField chainStepCanon
        ((encodeUint64Field 2#32 m.currentEpoch ++
          (encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 m.links ++
            (encodeBytesField 4#32 m.nextRoot ++ (encodeUint64Field 5#32 m.sendEpoch ++
              (encodeOptMessage ChainParamsPB.encodeRaw 6#32 m.params ++ tail))))).length - tail.length)
        true m1 (encodeUint64Field 2#32 m.currentEpoch ++
          (encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 m.links ++
            (encodeBytesField 4#32 m.nextRoot ++ (encodeUint64Field 5#32 m.sendEpoch ++
              (encodeOptMessage ChainParamsPB.encodeRaw 6#32 m.params ++ tail))))) tail.length 99 =
        some (finF,
          (if m.links = [] then 0 else poolAllocPhys 448) + (m.links.map chainEpochPoolPhys).sum + bytesFreshPoolPhys m.nextRoot.length,
          (if m.links = [] then 0 else poolAllocSlots6400 448) + (m.links.map chainEpochPoolSlots6400).sum + bytesFreshPoolSlots6400 m.nextRoot.length) := fun m1 hlk hpr =>
    step_scalar protoPrefixStep_chainPB_mergeField (by decide) (by decide)
      (encodeUint64Field_append 2#32 m.currentEpoch _)
      (Nat.le_trans (len_le_append _ tail) (Nat.le_trans (len_le_append _ _) (Nat.le_trans (len_le_append _ _) (len_le_append _ _))))
      (fun _ => rfl)
      (fun _ => ⟨{ m1 with currentEpoch := m.currentEpoch },
        by simp [ChainPB.mergeField, mergeUint64_encode, Bind.bind, Except.bind], step3 _ hlk hpr⟩)
      (fun _ => step3 m1 hlk hpr)
  exact step_scalar protoPrefixStep_chainPB_mergeField (by decide) (by decide)
    (encodeInt32Field_append 1#32 m.direction _)
    (by simp only [List.length_append]; omega) (fun _ => rfl)
    (fun _ => ⟨{ (default : ChainPB) with direction := m.direction },
      by simp [ChainPB.mergeField, mergeInt32_encode, Bind.bind, Except.bind], step2 _ rfl rfl⟩)
    (fun _ => step2 default rfl rfl)

/-- Top-level pure canonical trace & exact pool-cost bridge: for any `s : PqRatchetState`
satisfying `PqStateCanonicalOk s` and `(PqRatchetState.encodeRaw s).length < 2 ^ 64`,
`mergeLoopCanon PqRatchetState.mergeField pqRatchetStepCanon` succeeds on `PqRatchetState.encodeRaw s`
with exact cost `(pqStatePoolPhys s, pqStatePoolSlots6400 s)`. -/
theorem pqRatchet_mergeLoopCanon_encodeRaw (s : PqRatchetState)
    (hcan : PqStateCanonicalOk s) (hlen : (PqRatchetState.encodeRaw s).length < 2 ^ 64) :
    mergeLoopCanon PqRatchetState.mergeField pqRatchetStepCanon
      (PqRatchetState.encodeRaw s).length () default (PqRatchetState.encodeRaw s) 0 100 =
      some ((), pqStatePoolPhys s, pqStatePoolSlots6400 s) := by
  obtain ⟨v, is, hs_in, hv_is, hsl⟩ := hcan.v1_some
  have hraw : PqRatchetState.encodeRaw s =
      encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 s.versionNegotiation ++
        (encodeOptMessage ChainPB.encodeRaw 2#32 s.chain ++
          (PqRatchetState.Inner.encode (.v1 v) ++ [])) := by
    rw [PqRatchetState.encodeRaw, hs_in, List.append_nil, List.append_assoc]
  rw [hraw] at hlen ⊢
  simp only [List.length_append, List.length_nil, Nat.add_zero] at hlen
  have hzero : ∀ xs : List (BitVec 8), xs.length = xs.length - ([] : List (BitVec 8)).length := fun _ => by simp
  rw [hzero]
  have hv_len : v.encodeRaw.length < 2 ^ 64 := by
    simp only [PqRatchetState.Inner.encode, encodeMessage, List.length_append] at hlen; omega
  have hv_loop : mergeLoopCanon V1State.mergeField v1StateStepCanon
      ((v.encodeRaw ++ []).length - ([] : List (BitVec 8)).length)
      () default (v.encodeRaw ++ []) ([] : List (BitVec 8)).length 99 =
      some ((), v1PoolPhys v, v1PoolSlots6400 v) := by
    unfold V1State.encodeRaw at hv_len ⊢; unfold v1PoolPhys v1PoolSlots6400
    rw [hv_is] at hv_len ⊢; exact v1State_inner_canon is [] hsl hv_len
  obtain ⟨hv_msg, v', hv_mer⟩ := mergeMsgCanon_and_msg_of_loop protoPrefixStep_v1State_mergeField hv_len hv_loop
  simp only [List.append_nil] at hv_msg hv_mer
  have step3 : ∀ m2 : PqRatchetState, m2.inner = none →
      ∃ finF, mergeLoopCanon PqRatchetState.mergeField pqRatchetStepCanon
        ((PqRatchetState.Inner.encode (.v1 v) ++ []).length - ([] : List (BitVec 8)).length)
        () m2 (PqRatchetState.Inner.encode (.v1 v) ++ []) ([] : List (BitVec 8)).length 100 =
        some (finF, v1PoolPhys v, v1PoolSlots6400 v) := fun m2 hm2 => by
    unfold PqRatchetState.Inner.encode; rw [encodeMessage_append, List.append_nil]
    let body := encodeVarint (BitVec.ofNat 64 v.encodeRaw.length) ++ v.encodeRaw
    have hkey := mergeLoopCanon_step_key protoPrefixStep_pqRatchetState_mergeField
      (by decide) (by decide) (Nat.zero_le _)
      (show pqRatchetStepCanon () m2 3#32 .lengthDelimited body = some ((), v1PoolPhys v, v1PoolSlots6400 v) by
        simp [pqRatchetStepCanon, body, hm2, hv_msg])
      (show PqRatchetState.mergeField m2 3#32 .lengthDelimited body 100 =
          .ok ({ m2 with inner := some (.v1 v') }, []) by
        simp [PqRatchetState.mergeField, PqRatchetState.Inner.merge, body, hm2, hv_mer, Bind.bind, Except.bind])
      (mergeLoopCanon_base () { m2 with inner := some (.v1 v') } [] 100)
    exact ⟨(), by simpa [body, Nat.add_zero] using hkey⟩
  have step2 : ∀ m1 : PqRatchetState, m1.chain = none → m1.inner = none →
      ∃ finF, mergeLoopCanon PqRatchetState.mergeField pqRatchetStepCanon
        ((encodeOptMessage ChainPB.encodeRaw 2#32 s.chain ++
          (PqRatchetState.Inner.encode (.v1 v) ++ [])).length - ([] : List (BitVec 8)).length)
        () m1 (encodeOptMessage ChainPB.encodeRaw 2#32 s.chain ++
          (PqRatchetState.Inner.encode (.v1 v) ++ [])) ([] : List (BitVec 8)).length 100 =
        some (finF, optRaw chainPoolPhys s.chain + v1PoolPhys v, optRaw chainPoolSlots6400 s.chain + v1PoolSlots6400 v) :=
    fun m1 hch hin => step_optMsg (encN := ChainPB.encodeRaw)
      (costP := chainPoolPhys) (costS := chainPoolSlots6400)
      protoPrefixStep_pqRatchetState_mergeField protoPrefixStep_chainPB_mergeField
      (tag := 2#32) (by decide) (by decide) (d := 99) (f0M := ()) (f0N := true) (curM := m1)
      (opt := s.chain) (rest := PqRatchetState.Inner.encode (.v1 v) ++ []) (tail := [])
      (rp := v1PoolPhys v) (rs := v1PoolSlots6400 v) (Nat.zero_le _)
      (fun ch hch_eq => by
        have hl := len_lt_of_encodeOptMessage ChainPB.encodeRaw 2#32 (by rw [← hch_eq]; omega)
        exact ⟨hl, chain_canon ch _ (hcan.chain_links_le ch hch_eq) hl⟩)
      (fun _ _ _ _ h => by simp [pqRatchetStepCanon, hch, h])
      (fun _ _ ch' _ h => ⟨{ m1 with chain := some ch' },
        by simp [PqRatchetState.mergeField, mergeOptMessage, hch, h, Bind.bind, Except.bind], step3 _ hin⟩)
      (fun _ => step3 m1 hin)
  obtain ⟨⟨⟩, htop⟩ := step_optMsg (encN := VersionNegotiationPB.encodeRaw)
    (costP := vnPoolPhys) (costS := vnPoolSlots6400)
    protoPrefixStep_pqRatchetState_mergeField protoPrefixStep_versionNegotiationPB_mergeField
    (tag := 1#32) (by decide) (by decide) (d := 99) (f0M := ()) (f0N := true) (curM := default)
    (opt := s.versionNegotiation)
    (rest := encodeOptMessage ChainPB.encodeRaw 2#32 s.chain ++ (PqRatchetState.Inner.encode (.v1 v) ++ []))
    (tail := []) (rp := optRaw chainPoolPhys s.chain + v1PoolPhys v)
    (rs := optRaw chainPoolSlots6400 s.chain + v1PoolSlots6400 v) (Nat.zero_le _)
    (fun vn hvn_eq => by
      have hl := len_lt_of_encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 (by rw [← hvn_eq]; omega)
      exact ⟨hl, vn_canon vn _ hl⟩)
    (fun _ _ _ _ h => by simp [pqRatchetStepCanon, show (default : PqRatchetState).versionNegotiation = none from rfl, h])
    (fun _ _ vn' _ h => ⟨{ (default : PqRatchetState) with versionNegotiation := some vn' },
      by simp [PqRatchetState.mergeField, mergeOptMessage,
        show (default : PqRatchetState).versionNegotiation = none from rfl, h, Bind.bind, Except.bind],
      step2 _ rfl rfl⟩)
    (fun _ => step2 default rfl rfl)
  simpa [pqStatePoolPhys, pqStatePoolSlots6400, hs_in, Nat.add_assoc] using htop

end LibsignalBinary.Proofs.Spqr.AutoArm64W1S3CanonTrace
