/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.TripleRatchet.LibsignalTripleRatchetProst -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge1a -- proof-setup: allow-public-import

/-!
# `Chain::merge` & `SessionStructure::merge_field` Invariant, Varint & Slice Lemmas (`Protocol.SessionMerge1`)

Proves per-message suffix & vector-length bounds (`mergeChain_some_drop`,
`mergeSessionStructureField_some_drop`), `varintSlow` ↔ `decodeVarint` & `decodeVarint_fast1`
bridges, `ProstDecodeErrLeOwn` stack-bounded error envelopes, and `ProtoMessageKeySliceOwn` /
`ProtoChainSliceOwn` relocation & append lemmas for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionMerge1

open Arm64
open AtomSep (
  SepProp Dfrac Entails emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  sepConj_assoc sepConj_comm sepConj_emp emp_sepConj
  sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_mono
  pure_sepConj_intro_left pure_sepConj_elim_left
)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost
)
open CryptoVerification.LibsignalProtoCodec (
  WireType decodeVarintAux decodeVarint mergeBytes
)
open CryptoVerification.LibsignalTripleRatchet (varintSlowAux varintSlow)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ProstStackEntry ProstKindNonOwning ProstDecodeErrorInnerOwn ProstDecodeErrorBoxOwn
  ProtoMessageKeyData ProtoMessageKeyOwn ProtoMessageKeySliceOwn
  ProtoChainKeyData ProtoChainData ProtoChainOwn ProtoChainSliceOwn
  ProtoPendingPreKeyData ProtoPendingKyberData ProtoSessionData
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  ProstPushBudgetOk prostPushCapAfter prostPushPhysAfter prostPushSlotsAfter prostRawVecGrowOneCap
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  ProstDecodeErr0Own
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  pure_eq_emp RelocAt reloc_ptsTo reloc_pair reloc_congr reloc_vecU8 reloc_protoChain
)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (
  emptyMessageKey emptyChainKey emptyChain emptyPendingPreKey emptyPendingKyber
  mergeInt32 mergeUint64 skipUnknownAt decodeSubmessageLoop mergeLengthDelimited
  mergeMessageKeyField mergeChainKeyField mergeChainField mergeChain
  mergePendingPreKeyField mergePendingKyberField mergeSessionStructureField
  decodeVarintAux_suffix decodeVarint_some_drop decodeKey_some_drop
  mergeVarintField_some_drop mergeInt32_some_drop mergeBytes_some_drop
  skipField_some_drop mergeLengthDelimited_some_drop
)

/-! ## 1. Per-Message Suffix & Vector-Length Invariant Lemmas -/

private theorem skipUnknownAt_map_drop {S : Type} {depth tag : Nat} {wt : WireType}
    {bs : List (BitVec 8)} {st st' : S} {r : List (BitVec 8)}
    (h : (skipUnknownAt depth tag wt bs).map (fun r' => (st, r')) = some (st', r)) :
    st = st' ∧ ∃ k, k ≤ bs.length ∧ r = bs.drop k := by
  cases hm : skipUnknownAt depth tag wt bs with
  | none => rw [hm] at h; cases h
  | some r' =>
    rw [hm, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨k, hkl, hr⟩ := skipField_some_drop _ depth tag wt bs r' hm
    exact ⟨h.1, k, hkl, h.2 ▸ hr⟩

private theorem opt_map_some_int32 {S : Type} {wt : WireType} {bs : List (BitVec 8)}
    {f : BitVec 32 × List (BitVec 8) → S × List (BitVec 8)} {st' : S} {r : List (BitVec 8)}
    (h : (mergeInt32 wt bs).map f = some (st', r))
    (hf2 : ∀ p, (f p).2 = p.2 := by intro; rfl) :
    (∃ v, (f (v, r)).1 = st') ∧ ∃ k, k ≤ bs.length ∧ r = bs.drop k := by
  obtain ⟨⟨v, r'⟩, hm, heq⟩ := Option.map_eq_some_iff.mp h
  have hr' : r' = r := by have h2 := congrArg Prod.snd heq; rwa [hf2] at h2
  subst hr'
  obtain ⟨k, _, hkl, hr⟩ := mergeInt32_some_drop hm
  exact ⟨⟨v, congrArg Prod.fst heq⟩, k, hkl, hr⟩

private theorem opt_map_some_bytes {S : Type} {wt : WireType} {bs : List (BitVec 8)}
    {f : List (BitVec 8) × List (BitVec 8) → S × List (BitVec 8)} {st' : S} {r : List (BitVec 8)}
    (h : (mergeBytes wt bs).map f = some (st', r))
    (hf2 : ∀ p, (f p).2 = p.2 := by intro; rfl) :
    (∃ v, (f (v, r)).1 = st') ∧ ∃ k, k ≤ bs.length ∧ r = bs.drop k := by
  obtain ⟨⟨v, r'⟩, hm, heq⟩ := Option.map_eq_some_iff.mp h
  have hr' : r' = r := by have h2 := congrArg Prod.snd heq; rwa [hf2] at h2
  subst hr'
  obtain ⟨k, _, hkl, hr⟩ := mergeBytes_some_drop hm
  exact ⟨⟨v, congrArg Prod.fst heq⟩, k, hkl, hr⟩

theorem mergeMessageKeyField_some_drop {depth : Nat} {mk : ProtoMessageKeyData}
    {tag : Nat} {wt : WireType} {bs : List (BitVec 8)} {mk' : ProtoMessageKeyData}
    {r : List (BitVec 8)} (h : mergeMessageKeyField depth mk tag wt bs = some (mk', r)) :
    ∃ k, k ≤ bs.length ∧ r = bs.drop k := by
  match tag with
  | 1 => simp only [mergeMessageKeyField] at h; exact (opt_map_some_int32 h).2
  | 2 => simp only [mergeMessageKeyField] at h; exact (opt_map_some_bytes h).2
  | 3 => simp only [mergeMessageKeyField] at h; exact (opt_map_some_bytes h).2
  | 4 => simp only [mergeMessageKeyField] at h; exact (opt_map_some_bytes h).2
  | 5 => simp only [mergeMessageKeyField] at h; exact (opt_map_some_bytes h).2
  | 0 => simp only [mergeMessageKeyField] at h; exact (skipUnknownAt_map_drop h).2
  | n + 6 => simp only [mergeMessageKeyField] at h; exact (skipUnknownAt_map_drop h).2

theorem mergeChainKeyField_some_drop {depth : Nat} {ck : ProtoChainKeyData}
    {tag : Nat} {wt : WireType} {bs : List (BitVec 8)} {ck' : ProtoChainKeyData}
    {r : List (BitVec 8)} (h : mergeChainKeyField depth ck tag wt bs = some (ck', r)) :
    ∃ k, k ≤ bs.length ∧ r = bs.drop k := by
  match tag with
  | 1 => simp only [mergeChainKeyField] at h; exact (opt_map_some_int32 h).2
  | 2 => simp only [mergeChainKeyField] at h; exact (opt_map_some_bytes h).2
  | 0 => simp only [mergeChainKeyField] at h; exact (skipUnknownAt_map_drop h).2
  | n + 3 => simp only [mergeChainKeyField] at h; exact (skipUnknownAt_map_drop h).2

theorem mergeChainField_some_drop {depth : Nat} {ch : ProtoChainData}
    {tag : Nat} {wt : WireType} {bs : List (BitVec 8)} {ch' : ProtoChainData}
    {r : List (BitVec 8)} (h : mergeChainField depth ch tag wt bs = some (ch', r)) :
    (∃ k, k ≤ bs.length ∧ r = bs.drop k) ∧
      ch'.messageKeys.length + r.length ≤ ch.messageKeys.length + bs.length := by
  match tag with
  | 1 =>
    simp only [mergeChainField] at h
    obtain ⟨⟨v, hv⟩, k, hkl, hr⟩ := opt_map_some_bytes h
    exact ⟨⟨k, hkl, hr⟩, by rw [← hv, hr, List.length_drop]; dsimp; omega⟩
  | 2 =>
    simp only [mergeChainField] at h
    obtain ⟨⟨v, hv⟩, k, hkl, hr⟩ := opt_map_some_bytes h
    exact ⟨⟨k, hkl, hr⟩, by rw [← hv, hr, List.length_drop]; dsimp; omega⟩
  | 3 =>
    simp only [mergeChainField] at h
    cases hm : mergeLengthDelimited (mergeChainKeyField (depth - 2)) wt
        (ch.chainKey.getD emptyChainKey) bs with
    | none => rw [hm] at h; cases h
    | some p =>
      rw [hm, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨k, _, hkl, hr⟩ := mergeLengthDelimited_some_drop
        (fun _ _ _ _ _ _ => mergeChainKeyField_some_drop) hm
      refine ⟨⟨k, hkl, h.2 ▸ hr⟩, ?_⟩
      rw [← h.1, ← h.2, hr, List.length_drop]; dsimp; omega
  | 4 =>
    simp only [mergeChainField] at h
    cases hm : mergeLengthDelimited (mergeMessageKeyField (depth - 2)) wt emptyMessageKey bs with
    | none => rw [hm] at h; cases h
    | some p =>
      rw [hm, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨k, hk1, hkl, hr⟩ := mergeLengthDelimited_some_drop
        (fun _ _ _ _ _ _ => mergeMessageKeyField_some_drop) hm
      refine ⟨⟨k, hkl, h.2 ▸ hr⟩, ?_⟩
      rw [← h.1, ← h.2, hr, List.length_drop]; simp; omega
  | 0 =>
    simp only [mergeChainField] at h
    obtain ⟨heq, k, hkl, hr⟩ := skipUnknownAt_map_drop h
    exact ⟨⟨k, hkl, hr⟩, by rw [← heq, hr, List.length_drop]; omega⟩
  | n + 5 =>
    simp only [mergeChainField] at h
    obtain ⟨heq, k, hkl, hr⟩ := skipUnknownAt_map_drop h
    exact ⟨⟨k, hkl, hr⟩, by rw [← heq, hr, List.length_drop]; omega⟩

theorem mergeChainLoop_mk_bound {depth targetRem : Nat} :
    ∀ (fuel : Nat) (ch : ProtoChainData) (bs : List (BitVec 8))
      (ch' : ProtoChainData) (r : List (BitVec 8)),
      decodeSubmessageLoop (mergeChainField depth) targetRem fuel ch bs = some (ch', r) →
      ch'.messageKeys.length + r.length ≤ ch.messageKeys.length + bs.length
  | 0, _, _, _, _, h => by simp [decodeSubmessageLoop] at h
  | fuel + 1, ch, bs, ch', r, h => by
    simp only [decodeSubmessageLoop] at h
    by_cases hle : bs.length ≤ targetRem
    · simp only [hle, ite_true] at h
      by_cases heq : bs.length = targetRem
      · simp only [heq, ite_true, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1, ← h.2]
      · simp [heq] at h
    · simp only [hle, ite_false] at h
      cases hdk : CryptoVerification.LibsignalProtoCodec.decodeKey bs with
      | none => simp [hdk] at h
      | some p =>
        rcases p with ⟨⟨tag, wt⟩, bs1⟩
        simp only [hdk] at h
        obtain ⟨k1, hk1, _, hbs1, _, _⟩ := decodeKey_some_drop hdk
        have hbs1_le : bs1.length < bs.length := by rw [hbs1, List.length_drop]; omega
        cases hm : mergeChainField depth ch tag wt bs1 with
        | none => simp [hm] at h
        | some q =>
          rcases q with ⟨ch1, bs2⟩
          simp only [hm] at h
          have hb1 := (mergeChainField_some_drop hm).2
          have hb2 := mergeChainLoop_mk_bound fuel ch1 bs2 ch' r h
          omega

theorem mergeChain_some_drop {depth : Nat} {wt : WireType} {ch : ProtoChainData}
    {bs : List (BitVec 8)} {ch' : ProtoChainData} {r : List (BitVec 8)}
    (h : mergeChain depth wt ch bs = some (ch', r)) :
    (∃ k, 1 ≤ k ∧ k ≤ bs.length ∧ r = bs.drop k) ∧
      ch'.messageKeys.length + r.length + 1 ≤ ch.messageKeys.length + bs.length := by
  have hdrop := mergeLengthDelimited_some_drop
    (fun _ _ _ _ _ _ hm => (mergeChainField_some_drop hm).1) h
  refine ⟨hdrop, ?_⟩
  unfold mergeChain mergeLengthDelimited at h
  by_cases hwt : (wt == .lengthDelimited) = true
  · simp only [hwt, ite_true] at h
    cases hd : decodeVarint bs with
    | none => simp [hd] at h
    | some p =>
      rcases p with ⟨subLen, bs1⟩
      simp only [hd] at h
      by_cases hlt : bs1.length < subLen.toNat
      · simp [hlt] at h
      · simp only [hlt, ite_false] at h
        obtain ⟨k1, hk1, _, hbs1⟩ := decodeVarint_some_drop hd
        have hbs1_lt : bs1.length + 1 ≤ bs.length := by rw [hbs1, List.length_drop]; omega
        have hloop := mergeChainLoop_mk_bound (bs1.length + 1) ch bs1 ch' r h
        omega
  · simp [hwt] at h

theorem mergePendingPreKeyField_some_drop {depth : Nat} {p : ProtoPendingPreKeyData}
    {tag : Nat} {wt : WireType} {bs : List (BitVec 8)} {p' : ProtoPendingPreKeyData}
    {r : List (BitVec 8)} (h : mergePendingPreKeyField depth p tag wt bs = some (p', r)) :
    ∃ k, k ≤ bs.length ∧ r = bs.drop k := by
  match tag with
  | 1 => simp only [mergePendingPreKeyField] at h; exact (opt_map_some_int32 h).2
  | 2 => simp only [mergePendingPreKeyField] at h; exact (opt_map_some_bytes h).2
  | 3 => simp only [mergePendingPreKeyField] at h; exact (opt_map_some_int32 h).2
  | 4 =>
    simp only [mergePendingPreKeyField] at h
    cases hm : mergeUint64 wt bs with
    | none => rw [hm] at h; cases h
    | some q =>
      rw [hm, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨k, _, hkl, hr⟩ := mergeVarintField_some_drop hm
      exact ⟨k, hkl, h.2 ▸ hr⟩
  | 0 => simp only [mergePendingPreKeyField] at h; exact (skipUnknownAt_map_drop h).2
  | n + 5 => simp only [mergePendingPreKeyField] at h; exact (skipUnknownAt_map_drop h).2

theorem mergePendingKyberField_some_drop {depth : Nat} {p : ProtoPendingKyberData}
    {tag : Nat} {wt : WireType} {bs : List (BitVec 8)} {p' : ProtoPendingKyberData}
    {r : List (BitVec 8)} (h : mergePendingKyberField depth p tag wt bs = some (p', r)) :
    ∃ k, k ≤ bs.length ∧ r = bs.drop k := by
  match tag with
  | 1 => simp only [mergePendingKyberField] at h; exact (opt_map_some_int32 h).2
  | 2 => simp only [mergePendingKyberField] at h; exact (opt_map_some_bytes h).2
  | 0 => simp only [mergePendingKyberField] at h; exact (skipUnknownAt_map_drop h).2
  | n + 3 => simp only [mergePendingKyberField] at h; exact (skipUnknownAt_map_drop h).2

@[expose] def optChainMkLen : Option ProtoChainData → Nat
  | none => 0
  | some ch => ch.messageKeys.length

@[expose] def ssMaxVecLen (sd : ProtoSessionData) : Nat :=
  Nat.max sd.receiverChains.length (optChainMkLen sd.senderChain)

theorem mergeSessionStructureField_some_drop {depth : Nat} {sd : ProtoSessionData}
    {tag : Nat} {wt : WireType} {bs : List (BitVec 8)} {sd' : ProtoSessionData}
    {r : List (BitVec 8)} (h : mergeSessionStructureField depth sd tag wt bs = some (sd', r)) :
    (∃ k, k ≤ bs.length ∧ r = bs.drop k) ∧
      ssMaxVecLen sd' + r.length ≤ ssMaxVecLen sd + bs.length := by
  have hscalar : ∀ {sd1 : ProtoSessionData}, ssMaxVecLen sd1 = ssMaxVecLen sd →
      (∃ k, k ≤ bs.length ∧ r = bs.drop k) →
      (∃ k, k ≤ bs.length ∧ r = bs.drop k) ∧
        ssMaxVecLen sd1 + r.length ≤ ssMaxVecLen sd + bs.length := by
    intro sd1 heq ⟨k, hkl, hr⟩
    exact ⟨⟨k, hkl, hr⟩, by rw [heq, hr, List.length_drop]; omega⟩
  match tag with
  | 1 =>
    simp only [mergeSessionStructureField] at h
    obtain ⟨⟨_, hv⟩, hd⟩ := opt_map_some_int32 h
    exact hscalar (by rw [← hv]; rfl) hd
  | 2 =>
    simp only [mergeSessionStructureField] at h
    obtain ⟨⟨_, hv⟩, hd⟩ := opt_map_some_bytes h
    exact hscalar (by rw [← hv]; rfl) hd
  | 3 =>
    simp only [mergeSessionStructureField] at h
    obtain ⟨⟨_, hv⟩, hd⟩ := opt_map_some_bytes h
    exact hscalar (by rw [← hv]; rfl) hd
  | 4 =>
    simp only [mergeSessionStructureField] at h
    obtain ⟨⟨_, hv⟩, hd⟩ := opt_map_some_bytes h
    exact hscalar (by rw [← hv]; rfl) hd
  | 5 =>
    simp only [mergeSessionStructureField] at h
    obtain ⟨⟨_, hv⟩, hd⟩ := opt_map_some_int32 h
    exact hscalar (by rw [← hv]; rfl) hd
  | 6 =>
    simp only [mergeSessionStructureField] at h
    cases hm : mergeChain depth wt (sd.senderChain.getD emptyChain) bs with
    | none => rw [hm] at h; cases h
    | some q =>
      rw [hm, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨k, _, hkl, hr⟩, hmk⟩ := mergeChain_some_drop hm
      refine ⟨⟨k, hkl, h.2 ▸ hr⟩, ?_⟩
      have hinit : (sd.senderChain.getD emptyChain).messageKeys.length = optChainMkLen sd.senderChain := by
        cases sd.senderChain <;> rfl
      rw [← h.1, ← h.2]; unfold ssMaxVecLen
      have hopt : optChainMkLen (some q.1) = q.1.messageKeys.length := rfl
      dsimp only; rw [hopt]
      rw [hinit] at hmk
      have hrle : q.2.length ≤ bs.length := by rw [hr, List.length_drop]; omega
      simp only [Nat.max_def]; split <;> split <;> omega
  | 7 =>
    simp only [mergeSessionStructureField] at h
    cases hm : mergeChain depth wt emptyChain bs with
    | none => rw [hm] at h; cases h
    | some q =>
      rw [hm, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨k, hk1, hkl, hr⟩, _⟩ := mergeChain_some_drop hm
      refine ⟨⟨k, hkl, h.2 ▸ hr⟩, ?_⟩
      rw [← h.1, ← h.2, hr, List.length_drop]
      unfold ssMaxVecLen; simp only [List.length_append, List.length_singleton, Nat.max_def]
      split <;> split <;> omega
  | 9 =>
    simp only [mergeSessionStructureField] at h
    cases hm : mergeLengthDelimited (mergePendingPreKeyField (depth - 1)) wt
        (sd.pendingPreKey.getD emptyPendingPreKey) bs with
    | none => rw [hm] at h; cases h
    | some q =>
      rw [hm, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨k, _, hkl, hr⟩ := mergeLengthDelimited_some_drop
        (fun _ _ _ _ _ _ => mergePendingPreKeyField_some_drop) hm
      exact hscalar (by rw [← h.1]; rfl) ⟨k, hkl, h.2 ▸ hr⟩
  | 10 =>
    simp only [mergeSessionStructureField] at h
    obtain ⟨⟨_, hv⟩, hd⟩ := opt_map_some_int32 h
    exact hscalar (by rw [← hv]; rfl) hd
  | 11 =>
    simp only [mergeSessionStructureField] at h
    obtain ⟨⟨_, hv⟩, hd⟩ := opt_map_some_int32 h
    exact hscalar (by rw [← hv]; rfl) hd
  | 13 =>
    simp only [mergeSessionStructureField] at h
    obtain ⟨⟨_, hv⟩, hd⟩ := opt_map_some_bytes h
    exact hscalar (by rw [← hv]; rfl) hd
  | 14 =>
    simp only [mergeSessionStructureField] at h
    cases hm : mergeLengthDelimited (mergePendingKyberField (depth - 1)) wt
        (sd.pendingKyberPreKey.getD emptyPendingKyber) bs with
    | none => rw [hm] at h; cases h
    | some q =>
      rw [hm, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨k, _, hkl, hr⟩ := mergeLengthDelimited_some_drop
        (fun _ _ _ _ _ _ => mergePendingKyberField_some_drop) hm
      exact hscalar (by rw [← h.1]; rfl) ⟨k, hkl, h.2 ▸ hr⟩
  | 15 =>
    simp only [mergeSessionStructureField] at h
    obtain ⟨⟨_, hv⟩, hd⟩ := opt_map_some_bytes h
    exact hscalar (by rw [← hv]; rfl) hd
  | 0 =>
    simp only [mergeSessionStructureField] at h
    obtain ⟨heq, hd⟩ := skipUnknownAt_map_drop h
    exact hscalar (by rw [← heq]) hd
  | 8 =>
    simp only [mergeSessionStructureField] at h
    obtain ⟨heq, hd⟩ := skipUnknownAt_map_drop h
    exact hscalar (by rw [← heq]) hd
  | 12 =>
    simp only [mergeSessionStructureField] at h
    obtain ⟨heq, hd⟩ := skipUnknownAt_map_drop h
    exact hscalar (by rw [← heq]) hd
  | n + 16 =>
    simp only [mergeSessionStructureField] at h
    obtain ⟨heq, hd⟩ := skipUnknownAt_map_drop h
    exact hscalar (by rw [← heq]) hd

/-! ## 2. `varintSlow` ↔ `decodeVarint` & `decodeVarint_fast1` Bridges -/

private theorem mask7f_eq : (0x7f#8 : BitVec 8) = 0x7F := rfl

private theorem varintSlowAux_eq :
    ∀ (l : List (BitVec 8)) (i : Nat) (acc : BitVec 64), i ≤ 9 →
      varintSlowAux i acc (l.take (10 - i)) =
        (decodeVarintAux i acc l).map (fun p => (p.1, i + (l.length - p.2.length)))
  | [], i, acc, _ => by simp [varintSlowAux, decodeVarintAux]
  | b :: rest, i, acc, hi9 => by
    have h10 : 10 - i = (9 - i) + 1 := by omega
    rw [h10, List.take_succ_cons]
    simp only [varintSlowAux, decodeVarintAux, mask7f_eq]
    by_cases hb : b.toNat ≤ 0x7F
    · simp only [hb, ite_true]
      by_cases hi : i = 9 ∧ 0x02 ≤ b.toNat
      · simp [hi]
      · simp only [hi, ite_false, Option.map_some, List.length_cons]; congr 2; omega
    · simp only [hb, ite_false]
      by_cases hi : i = 9
      · subst hi; simp [varintSlowAux]
      · simp only [hi, ite_false]
        have hrec := varintSlowAux_eq rest (i + 1)
          (acc ||| ((b &&& 0x7F).zeroExtend 64 <<< (7 * i))) (by omega)
        have h9 : 9 - i = 10 - (i + 1) := by omega
        rw [h9, hrec]
        cases hd : decodeVarintAux (i + 1) (acc ||| ((b &&& 0x7F).zeroExtend 64 <<< (7 * i))) rest with
        | none => rfl
        | some p =>
          obtain ⟨k, _, hkl, hr⟩ := decodeVarintAux_suffix rest (i + 1) _ p.1 p.2 hd
          simp only [Option.map_some, List.length_cons, hr, List.length_drop]; congr 2; omega

theorem varintSlow_some_iff (l : List (BitVec 8)) (v : BitVec 64) (k : Nat) :
    varintSlow l = some (v, k) ↔ 1 ≤ k ∧ k ≤ l.length ∧ decodeVarint l = some (v, l.drop k) := by
  have heq : varintSlow l = (decodeVarint l).map (fun p => (p.1, l.length - p.2.length)) := by
    unfold varintSlow decodeVarint
    have h := varintSlowAux_eq l 0 0#64 (by omega)
    simp only [Nat.sub_zero, Nat.zero_add] at h
    exact h
  rw [heq]
  constructor
  · intro h
    cases hd : decodeVarint l with
    | none => simp [hd] at h
    | some p =>
      simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨j, hj1, hjl, hr⟩ := decodeVarintAux_suffix l 0 0 p.1 p.2 hd
      have hk : k = j := by rw [← h.2, hr, List.length_drop]; omega
      subst hk; exact ⟨hj1, hjl, by rw [← h.1, ← hr]⟩
  · rintro ⟨hk1, hkl, hd⟩
    simp only [hd, Option.map_some, List.length_drop]; congr 2; omega

theorem decodeVarint_none_of_varintSlow_none {bs : List (BitVec 8)}
    (hnone : varintSlow bs = none) : decodeVarint bs = none := by
  cases hd : decodeVarint bs with
  | none => rfl
  | some p =>
    obtain ⟨val, rest⟩ := p
    obtain ⟨k, hk1, hkle, rfl⟩ := decodeVarintAux_suffix bs 0 0 val rest hd
    have hsome := (varintSlow_some_iff bs val k).mpr ⟨hk1, hkle, hd⟩
    rw [hnone] at hsome; cases hsome

theorem decodeVarint_fast1 {b : BitVec 8} {rest : List (BitVec 8)}
    (hb : (b.signExtend 64).getLsbD 63 = false) :
    decodeVarint (b :: rest) = some (b.signExtend 64, rest) := by
  have hbit7 : b.getLsbD 7 = false := by
    rw [BitVec.getLsbD_signExtend] at hb
    simpa [BitVec.msb_eq_getLsbD_last] using hb
  have hlt256 := b.isLt
  have htb : b.toNat.testBit 7 = false := hbit7
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at htb
  have hle7f : b.toNat ≤ 0x7F := by omega
  have hmask : b &&& 0x7F = b := by
    apply BitVec.eq_of_toNat_eq
    change (b.toNat &&& 127) = b.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod _ 7, Nat.mod_eq_of_lt (by omega)]
  have hse_eq_ze : b.signExtend 64 = b.zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_signExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    have hmsb : b.msb = false := by rw [BitVec.msb_eq_getLsbD_last]; exact hbit7
    simp [hmsb]
  unfold decodeVarint decodeVarintAux
  simp only [hle7f, ↓reduceIte, Nat.reduceEqDiff, false_and, hmask, Nat.mul_zero,
    BitVec.shiftLeft_zero]
  rw [hse_eq_ze]
  congr 2
  apply BitVec.eq_of_toNat_eq; simp

/-! ## 3. `ProstDecodeErrLeOwn` & `ProtoMessageKeySliceOwn` / `ProtoChainSliceOwn` Helpers -/

/-- `DecodeError` box with `≤ maxEntries` stack entries (`cap = 0` when empty, `cap = 4` once any
entry has been pushed, since `prost` nesting depth here never exceeds `4`). -/
@[expose] def ProstDecodeErrLeOwn (block : BitVec 64 → Nat → SepProp)
    (maxEntries : Nat) (boxPtr : BitVec 64) : SepProp :=
  ∃ₛ kindBytes : List (BitVec 8), ∃ₛ cap : Nat, ∃ₛ es : List ProstStackEntry,
    ⌜ProstKindNonOwning kindBytes ∧ es.length ≤ maxEntries ∧
      (es = [] → cap = 0) ∧ (es ≠ [] → cap = 4)⌝ ∗
    ProstDecodeErrorInnerOwn block boxPtr kindBytes cap es

theorem prostDecodeErrLe_of_err0 (block : BitVec 64 → Nat → SepProp)
    (maxEntries : Nat) (boxPtr : BitVec 64) :
    ProstDecodeErr0Own block boxPtr ⊢ ProstDecodeErrLeOwn block maxEntries boxPtr := by
  unfold ProstDecodeErr0Own ProstDecodeErrLeOwn
  refine sepExists_elim fun kindBytes => pure_sepConj_elim_left fun hno => ?_
  refine Entails.trans ?_ (sepExists_intro _ kindBytes)
  refine Entails.trans ?_ (sepExists_intro _ 0)
  refine Entails.trans ?_ (sepExists_intro _ [])
  exact pure_sepConj_intro_left ⟨hno, Nat.zero_le _, fun _ => rfl, fun h => absurd rfl h⟩ Entails.rfl

theorem prostDecodeErrLe_mono {block : BitVec 64 → Nat → SepProp} {m n : Nat}
    (hle : m ≤ n) (boxPtr : BitVec 64) :
    ProstDecodeErrLeOwn block m boxPtr ⊢ ProstDecodeErrLeOwn block n boxPtr := by
  unfold ProstDecodeErrLeOwn
  refine sepExists_mono fun kindBytes => sepExists_mono fun cap => sepExists_mono fun es => ?_
  refine pure_sepConj_elim_left fun ⟨hno, hlen, hc0, hc4⟩ => ?_
  exact pure_sepConj_intro_left ⟨hno, Nat.le_trans hlen hle, hc0, hc4⟩ Entails.rfl

theorem prostDecodeErrorInner_peek_nz (block : BitVec 64 → Nat → SepProp)
    (boxPtr : BitVec 64) (kindBytes : List (BitVec 8)) (cap : Nat) (es : List ProstStackEntry) :
    ProstDecodeErrorInnerOwn block boxPtr kindBytes cap es ⊢
      ⌜boxPtr ≠ 0#64⌝ ∗ ProstDecodeErrorInnerOwn block boxPtr kindBytes cap es := by
  unfold ProstDecodeErrorInnerOwn
  refine sepExists_elim fun sp => pure_sepConj_elim_left fun hbnd => ?_
  let inner : BitVec 64 → SepProp := fun stackPtr =>
    ⌜boxPtr ≠ 0#64 ∧ boxPtr.toNat % 16 = 0 ∧ boxPtr.toNat + 72 ≤ USER_VA_LIMIT ∧
      boxPtr.toNat + 72 ≤ 2 ^ 64 ∧ kindBytes.length = 48⌝ ∗
    ptsToU64 boxPtr .full (BitVec.ofNat 64 cap) ∗
    ptsToU64 (boxPtr + 8#64) .full stackPtr ∗
    ptsToU64 (boxPtr + 16#64) .full (BitVec.ofNat 64 es.length) ∗
    ptsTo (boxPtr + 24#64) .full kindBytes ∗
    block boxPtr 72 ∗
    DefsLayout.ProstStackBufOwn block cap stackPtr es
  exact pure_sepConj_intro_left hbnd.1
    (Entails.trans (pure_sepConj_intro_left hbnd Entails.rfl) (sepExists_intro inner sp))

theorem prostDecodeErrLe_peek_nz (block : BitVec 64 → Nat → SepProp)
    (maxEntries : Nat) (boxPtr : BitVec 64) :
    ProstDecodeErrLeOwn block maxEntries boxPtr ⊢
      ⌜boxPtr ≠ 0#64⌝ ∗ ProstDecodeErrLeOwn block maxEntries boxPtr := by
  unfold ProstDecodeErrLeOwn
  refine sepExists_elim fun kindBytes => sepExists_elim fun cap => sepExists_elim fun es => ?_
  refine pure_sepConj_elim_left fun hp => ?_
  refine Entails.trans (prostDecodeErrorInner_peek_nz block boxPtr kindBytes cap es) ?_
  refine pure_sepConj_elim_left fun hnz => pure_sepConj_intro_left hnz ?_
  let qEs : List ProstStackEntry → SepProp := fun es' =>
    ⌜ProstKindNonOwning kindBytes ∧ es'.length ≤ maxEntries ∧
      (es' = [] → cap = 0) ∧ (es' ≠ [] → cap = 4)⌝ ∗
    ProstDecodeErrorInnerOwn block boxPtr kindBytes cap es'
  let qCap : Nat → SepProp := fun cap' => ∃ₛ es',
    ⌜ProstKindNonOwning kindBytes ∧ es'.length ≤ maxEntries ∧
      (es' = [] → cap' = 0) ∧ (es' ≠ [] → cap' = 4)⌝ ∗
    ProstDecodeErrorInnerOwn block boxPtr kindBytes cap' es'
  let qKb : List (BitVec 8) → SepProp := fun kb' => ∃ₛ cap', ∃ₛ es',
    ⌜ProstKindNonOwning kb' ∧ es'.length ≤ maxEntries ∧
      (es' = [] → cap' = 0) ∧ (es' ≠ [] → cap' = 4)⌝ ∗
    ProstDecodeErrorInnerOwn block boxPtr kb' cap' es'
  exact Entails.trans
    (Entails.trans (pure_sepConj_intro_left hp Entails.rfl) (sepExists_intro qEs es))
    (Entails.trans (sepExists_intro qCap cap) (sepExists_intro qKb kindBytes))

theorem prostDecodeErrLe_to_box4 (block : BitVec 64 → Nat → SepProp)
    (maxEntries : Nat) (boxPtr : BitVec 64) :
    ProstDecodeErrLeOwn block maxEntries boxPtr ⊢ ProstDecodeErrorBoxOwn block 4 boxPtr := by
  unfold ProstDecodeErrLeOwn ProstDecodeErrorBoxOwn
  refine sepExists_mono fun kindBytes => sepExists_mono fun cap => sepExists_mono fun es => ?_
  refine pure_sepConj_elim_left fun ⟨hno, _, hc0, hc4⟩ => ?_
  have hcap4 : cap ≤ 4 := by
    by_cases he : es = []
    · rw [hc0 he]; omega
    · rw [hc4 he]
  exact pure_sepConj_intro_left ⟨hno, hcap4⟩ Entails.rfl

theorem prostPushBudget_of_errLe {cap len physAvail slotsAvail : Nat}
    (hlen : len ≤ 3) (hc0 : len = 0 → cap = 0) (hc4 : len ≠ 0 → cap = 4)
    (hpa : (if len = 0 then mallocPhysCost 128 else 0) ≤ physAvail)
    (hsa : (if len = 0 then mallocSlotsCost 128 else 0) ≤ slotsAvail) :
    ProstPushBudgetOk cap len physAvail slotsAvail ∧
      prostPushCapAfter cap len = 4 ∧
      physAvail - (if len = 0 then mallocPhysCost 128 else 0) ≤ prostPushPhysAfter cap len physAvail ∧
      slotsAvail - (if len = 0 then mallocSlotsCost 128 else 0) ≤ prostPushSlotsAfter cap len slotsAvail := by
  by_cases hl0 : len = 0
  · have hcap := hc0 hl0; subst hl0 hcap
    have h4 : prostRawVecGrowOneCap 0 = 4 := rfl
    have hmax : 32 * prostRawVecGrowOneCap 0 ≤ MAX_MALLOC_REQ := by
      rw [h4]; unfold MAX_MALLOC_REQ; omega
    simp only [↓reduceIte] at hpa hsa ⊢
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold ProstPushBudgetOk LibsignalBinary.Proofs.Protocol.DefsSpecsWire.ProstGrowBudgetOk
      simp only [Nat.lt_irrefl, ↓reduceIte]
      rw [h4]; exact ⟨hmax, hpa, hsa⟩
    · unfold prostPushCapAfter; simp only [Nat.lt_irrefl, ↓reduceIte]; exact h4
    · unfold prostPushPhysAfter LibsignalBinary.Proofs.Protocol.DefsSpecsWire.prostGrowPhysAfter
      simp only [Nat.lt_irrefl, ↓reduceIte]; rw [h4]
    · unfold prostPushSlotsAfter LibsignalBinary.Proofs.Protocol.DefsSpecsWire.prostGrowSlotsAfter
      simp only [Nat.lt_irrefl, ↓reduceIte]; rw [h4]
  · have hcap := hc4 hl0; subst hcap
    have hlt : len < 4 := by omega
    simp only [hl0, ↓reduceIte]
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold ProstPushBudgetOk; simp only [hlt, ↓reduceIte]
    · unfold prostPushCapAfter; simp only [hlt, ↓reduceIte]
    · unfold prostPushPhysAfter; simp only [hlt, ↓reduceIte]; exact Nat.le_refl _
    · unfold prostPushSlotsAfter; simp only [hlt, ↓reduceIte]; exact Nat.le_refl _

theorem reloc_protoMessageKey (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (mk : ProtoMessageKeyData) : RelocAt (fun p => ProtoMessageKeyOwn block p dq mk) dq 104 := by
  dsimp only [ProtoMessageKeyOwn]
  refine SessionClone0.reloc_exists fun pad => ?_
  intro src dst hdst; dsimp only
  refine pure_sepConj_elim_left fun ⟨_, hpad⟩ => ?_
  have hl32 : (leBytes32 mk.index).length = 4 := by simp
  have h4vecs := reloc_pair (reloc_pair (reloc_pair (reloc_vecU8 block dq mk.cipherKey)
    (reloc_vecU8 block dq mk.macKey)) (reloc_vecU8 block dq mk.iv)) (reloc_vecU8 block dq mk.seed)
  have h104 := (reloc_pair (reloc_pair h4vecs (reloc_ptsTo dq (leBytes32 mk.index)))
    (hpad ▸ reloc_ptsTo dq pad : RelocAt (fun q => ptsTo q dq pad) dq 4)) src dst hdst
  dsimp only at h104
  simp only [hl32, Nat.reduceAdd, sepConj_assoc] at h104 ⊢
  refine Entails.trans h104 (sepExists_mono fun raw =>
    sepConj_mono_right _ (sepConj_mono_right _ (AtomSep.sepImp_intro ?_)))
  rw [pure_eq_emp ⟨hdst, hpad⟩, emp_sepConj]
  exact AtomSep.sepImp_mp _ _

theorem protoMessageKeySliceOwn_nil (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (dq : Dfrac) :
    ProtoMessageKeySliceOwn block p dq [] = emp := rfl

theorem protoMessageKeySliceOwn_cons (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (dq : Dfrac)
    (mk : ProtoMessageKeyData) (mks : List ProtoMessageKeyData) :
    ProtoMessageKeySliceOwn block p dq (mk :: mks) =
      (ProtoMessageKeyOwn block p dq mk ∗ ProtoMessageKeySliceOwn block (p + 104#64) dq mks) := rfl

theorem protoChainSliceOwn_nil (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (dq : Dfrac) :
    ProtoChainSliceOwn block p dq [] = emp := rfl

theorem protoChainSliceOwn_cons (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (dq : Dfrac)
    (ch : ProtoChainData) (chs : List ProtoChainData) :
    ProtoChainSliceOwn block p dq (ch :: chs) =
      (ProtoChainOwn block p dq ch ∗ ProtoChainSliceOwn block (p + 104#64) dq chs) := rfl

theorem reloc_mkSlice (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) :
    ∀ (mks : List ProtoMessageKeyData),
      RelocAt (fun p => ProtoMessageKeySliceOwn block p dq mks) dq (104 * mks.length)
  | [] => by
    intro src dst _; simp only [protoMessageKeySliceOwn_nil, List.length_nil, Nat.mul_zero]
    have hnil : ([] : List (BitVec 8)).length = 0 := rfl
    refine Entails.trans ?_ (sepExists_intro
      (fun bs => ⌜bs.length = 0⌝ ∗ ptsTo src dq bs ∗ (ptsTo dst dq bs -∗ emp)) [])
    rw [pure_eq_emp hnil, emp_sepConj, AtomSep.ptsTo_nil, emp_sepConj]
    exact AtomSep.sepImp_intro (by rw [AtomSep.ptsTo_nil, emp_sepConj]; exact Entails.rfl)
  | mk :: mks => by
    have h := reloc_pair (reloc_protoMessageKey block dq mk) (reloc_mkSlice block dq mks)
    refine reloc_congr (fun p => ?_) (by simpa [List.length_cons, Nat.mul_succ, Nat.add_comm] using h)
    rfl

theorem reloc_chainSlice (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) :
    ∀ (chs : List ProtoChainData),
      RelocAt (fun p => ProtoChainSliceOwn block p dq chs) dq (104 * chs.length)
  | [] => by
    intro src dst _; simp only [protoChainSliceOwn_nil, List.length_nil, Nat.mul_zero]
    have hnil : ([] : List (BitVec 8)).length = 0 := rfl
    refine Entails.trans ?_ (sepExists_intro
      (fun bs => ⌜bs.length = 0⌝ ∗ ptsTo src dq bs ∗ (ptsTo dst dq bs -∗ emp)) [])
    rw [pure_eq_emp hnil, emp_sepConj, AtomSep.ptsTo_nil, emp_sepConj]
    exact AtomSep.sepImp_intro (by rw [AtomSep.ptsTo_nil, emp_sepConj]; exact Entails.rfl)
  | ch :: chs => by
    have h := reloc_pair (reloc_protoChain block dq ch) (reloc_chainSlice block dq chs)
    refine reloc_congr (fun p => ?_) (by simpa [List.length_cons, Nat.mul_succ, Nat.add_comm] using h)
    rfl

private theorem bv_add_104_mul (p : BitVec 64) (n : Nat) (_hlen : 104 * (n + 1) < 2 ^ 64) :
    p + (104#64 + BitVec.ofNat 64 (104 * n)) = p + BitVec.ofNat 64 (104 * (n + 1)) := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem protoMessageKeySliceOwn_append (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) :
    ∀ (mks : List ProtoMessageKeyData) (mk : ProtoMessageKeyData) (p : BitVec 64),
      104 * mks.length < 2 ^ 64 →
      ProtoMessageKeySliceOwn block p dq (mks ++ [mk]) =
        (ProtoMessageKeySliceOwn block p dq mks ∗
          ProtoMessageKeyOwn block (p + BitVec.ofNat 64 (104 * mks.length)) dq mk)
  | [], mk, p, _ => by
    simp [protoMessageKeySliceOwn_nil, protoMessageKeySliceOwn_cons]
  | hd :: tl, mk, p, hlen => by
    simp only [List.cons_append, protoMessageKeySliceOwn_cons, List.length_cons] at hlen ⊢
    rw [protoMessageKeySliceOwn_append block dq tl mk (p + 104#64) (by omega), sepConj_assoc,
      BitVec.add_assoc, bv_add_104_mul p tl.length hlen]

theorem protoChainSliceOwn_append (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) :
    ∀ (chs : List ProtoChainData) (ch : ProtoChainData) (p : BitVec 64),
      104 * chs.length < 2 ^ 64 →
      ProtoChainSliceOwn block p dq (chs ++ [ch]) =
        (ProtoChainSliceOwn block p dq chs ∗
          ProtoChainOwn block (p + BitVec.ofNat 64 (104 * chs.length)) dq ch)
  | [], ch, p, _ => by
    simp [protoChainSliceOwn_nil, protoChainSliceOwn_cons]
  | hd :: tl, ch, p, hlen => by
    simp only [List.cons_append, protoChainSliceOwn_cons, List.length_cons] at hlen ⊢
    rw [protoChainSliceOwn_append block dq tl ch (p + 104#64) (by omega), sepConj_assoc,
      BitVec.add_assoc, bv_add_104_mul p tl.length hlen]

/-! ## 4. BitVector, Cursor-Chaining, & `WireType` Decode Helpers -/

theorem suffix_of_drop_k {s rest : List (BitVec 8)} {k : Nat}
    (hle : k ≤ s.length) (hd : rest = s.drop k) :
    rest.length ≤ s.length ∧ rest = s.drop (s.length - rest.length) := by
  have hlen : rest.length = s.length - k := by rw [hd, List.length_drop]
  exact ⟨by omega, hd.trans (by congr 1; omega)⟩

theorem drop_chain {bs cur next : List (BitVec 8)} (h1 : cur.length ≤ bs.length)
    (hd1 : cur = bs.drop (bs.length - cur.length)) (h2 : next.length ≤ cur.length)
    (hd2 : next = cur.drop (cur.length - next.length)) :
    next.length ≤ bs.length ∧ next = bs.drop (bs.length - next.length) := by
  refine ⟨by omega, ?_⟩
  calc next = cur.drop (cur.length - next.length) := hd2
    _ = (bs.drop (bs.length - cur.length)).drop (cur.length - next.length) :=
      congrArg (List.drop (cur.length - next.length)) hd1
    _ = bs.drop (bs.length - cur.length + (cur.length - next.length)) := by rw [List.drop_drop]
    _ = bs.drop (bs.length - next.length) := by congr 1; omega

theorem cursor_chain_ptr (dataPtr : BitVec 64) {bsLen curLen nextLen : Nat}
    (hbs_lt : bsLen < 2 ^ 64) (hcur : curLen ≤ bsLen) (hnext : nextLen ≤ curLen) :
    dataPtr + BitVec.ofNat 64 (bsLen - curLen) + BitVec.ofNat 64 (curLen - nextLen) =
      dataPtr + BitVec.ofNat 64 (bsLen - nextLen) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : bsLen - curLen < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : curLen - nextLen < 2 ^ 64),
    show (bsLen - curLen) + (curLen - nextLen) = bsLen - nextLen by omega]

theorem ptsTo_split_at_drop {dataPtr : BitVec 64} {dq : Dfrac} {bs curBs : List (BitVec 8)}
    (hbnd : dataPtr.toNat + bs.length ≤ 2 ^ 64) (hle : curBs.length ≤ bs.length)
    (hdrop : curBs = bs.drop (bs.length - curBs.length)) :
    ptsTo dataPtr dq bs = (ptsTo dataPtr dq (bs.take (bs.length - curBs.length)) ∗
      ptsTo (dataPtr + BitVec.ofNat 64 (bs.length - curBs.length)) dq curBs) := by
  have htd := (List.take_append_drop (bs.length - curBs.length) bs).symm; rw [← hdrop] at htd
  have hlen_t : (bs.take (bs.length - curBs.length)).length = bs.length - curBs.length :=
    List.length_take_of_le (by omega)
  have h := AtomSep.ptsTo_append (addr := dataPtr) (dq := dq)
    (bs1 := bs.take (bs.length - curBs.length)) (bs2 := curBs) (by rw [hlen_t]; omega)
  rw [← htd, hlen_t] at h; exact h

theorem ptsToU64_pair_eq (p a b : BitVec 64) :
    ptsTo p .full (leBytes64 a ++ leBytes64 b) =
      (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) := by
  have hl8 : (leBytes64 a).length = 8 := by simp [leBytes64]
  rw [AtomSep.ptsTo_append (by simp [leBytes64]), hl8]; rfl

theorem prostKindNonOwning_of_word {w : BitVec 64} {k : Nat} (padBs : List (BitVec 8))
    (hpad : padBs.length = 40) (hk : k < 11)
    (hw : w = DefsLayout.speTagBaseWord + BitVec.ofNat 64 k) :
    ProstKindNonOwning (leBytes64 w ++ padBs) := by
  have hl8 : (leBytes64 w).length = 8 := by simp [leBytes64]
  refine ⟨by rw [List.length_append, hl8, hpad], k, hk, ?_⟩
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega), hw]

theorem wireType_ofNat_of_lt6 {v : BitVec 64} (hlt : v < 6#64) :
    ∃ wt : WireType, WireType.ofNat? v.toNat = some wt ∧ v = BitVec.ofNat 64 wt.toNat := by
  have hv : v.toNat < 6 := BitVec.lt_def.mp hlt
  have hc : v.toNat = 0 ∨ v.toNat = 1 ∨ v.toNat = 2 ∨ v.toNat = 3 ∨ v.toNat = 4 ∨ v.toNat = 5 := by
    omega
  rcases hc with h | h | h | h | h | h
  · rw [BitVec.eq_of_toNat_eq (y := 0#64) h]; exact ⟨.varint, rfl, rfl⟩
  · rw [BitVec.eq_of_toNat_eq (y := 1#64) h]; exact ⟨.sixtyFourBit, rfl, rfl⟩
  · rw [BitVec.eq_of_toNat_eq (y := 2#64) h]; exact ⟨.lengthDelimited, rfl, rfl⟩
  · rw [BitVec.eq_of_toNat_eq (y := 3#64) h]; exact ⟨.startGroup, rfl, rfl⟩
  · rw [BitVec.eq_of_toNat_eq (y := 4#64) h]; exact ⟨.endGroup, rfl, rfl⟩
  · rw [BitVec.eq_of_toNat_eq (y := 5#64) h]; exact ⟨.thirtyTwoBit, rfl, rfl⟩

theorem wireType_ofNat_of_ge6 {v : BitVec 64} (hge : 6#64 ≤ v) :
    WireType.ofNat? v.toNat = none := by
  have hv : 6 ≤ v.toNat := BitVec.le_def.mp hge
  match hn : v.toNat with
  | 0 | 1 | 2 | 3 | 4 | 5 => omega
  | _ + 6 => rfl

theorem key_and7_toNat (key : BitVec 64) : (key &&& 0x7#64).toNat = key.toNat % 8 := by
  rw [BitVec.toNat_and, show (0x7#64 : BitVec 64).toNat = 2 ^ 3 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

theorem key_hi32_iff {key : BitVec 64} :
    (key >>> 32 != 0#64) = true ↔ 2 ^ 32 ≤ key.toNat := by
  constructor
  · intro hne
    have hnz : (key >>> 32).toNat ≠ 0 := fun hz => (bne_iff_ne.mp hne) (BitVec.eq_of_toNat_eq hz)
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at hnz; omega
  · intro hge
    exact bne_iff_ne.mpr fun hz => by
      have ht := congrArg BitVec.toNat hz
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at ht
      change key.toNat / 2 ^ 32 = 0 at ht; omega

theorem lsr_w_3_toNat {key : BitVec 64} (hlt : key.toNat < 2 ^ 32) :
    ((key >>> 3).truncate 32).toNat = key.toNat / 8 ∧
    (key.truncate 32 >>> 3) = (key >>> 3).truncate 32 := by
  have h1 : ((key >>> 3).truncate 32).toNat = key.toNat / 8 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega : key.toNat / 2 ^ 3 < 2 ^ 32)]
    rfl
  refine ⟨h1, BitVec.eq_of_toNat_eq ?_⟩
  rw [h1, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt hlt]

end LibsignalBinary.Proofs.Protocol.SessionMerge1
