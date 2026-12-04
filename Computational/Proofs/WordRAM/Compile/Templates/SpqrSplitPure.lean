/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.SpqrSplitTypes  -- proof-setup: allow-public-import

/-!
# Pure Equivalence for `spqrStateSplit`: `spqrMDecode` ↔ `spqrSplitEval` (`SpqrSplitPure`, lane L1b)

Untrusted. Pure proof-only module establishing that the tail-recursive flat byte-cursor state
machine `spqrMDecode` (`Templates.SpqrSplitTypes`) agrees on all byte buffers `bs` with the
trusted `prost` 0.14.4 specification `ReductionDsl.spqrSplitEval` (`LibsignalSpqrV1.Proto`), and
that every decoded `st : FlatPqState` satisfies `st.Valid bs.length`:

1. `spqrMDecode_none_iff`: `spqrMDecode bs = none ↔ spqrSplitEval bs = none`
2. `spqrMDecode_some`: `spqrMDecode bs = some st → st.Valid bs.length ∧ spqrSplitEval bs = some (st.toParts bs)`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.SpqrSplitPure

open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (ChainParamsPB VersionNegotiationPB EpochDirectionPB
  ChainEpochPB ChainPB ProtoAuthenticator PolynomialEncoder PolynomialDecoder V1State
  PqRatchetState)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType DecodeErr RECURSION_LIMIT MIN_TAG
  decodeVarintAux decodeVarint decodeKey checkWireType takeExact dropExact skipGroupLoop
  skipFieldNonGroup skipFieldAux skipField mergeUint32 mergeUint64 mergeInt32 mergeBool
  mergeBytes mergeRepeatedBytes encodeUint32Field encodeUint64Field encodeBoolField
  encodeBytesField encodeRepeatedBytes mergeFieldsLoop mergeMessage mergeOptMessage
  mergeRepeatedMessage encodeMessage encodeOptMessage mergeTopLevelMessage decodeTopLevelMessage
  spqrDecodeState)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrSplitTypes (SliceRef FlatParams FlatVn
  FlatDir FlatLink FlatChain v1MaxBytesTag v1EncTag v1DecTag FlatV1 FlatPqState readDirAt
  readLinkAt slotsToFlat setSlot clearRange SpqrMState spqrMInit spqrMFail spqrSkipNonEnd
  spqrEnterSub spqrFinishVal spqrDispatchSchema spqrFinishKey spqrMStep spqrMMeasure spqrMRunAux
  spqrMDecode)

/-! ## 1. `Proto` Codec Slice Lemmas & Fuel-Irrelevance -/

section CodecFacts

/-- Subslice `(bs.take e).drop p` of `bs` on `[p, e)`. -/
@[expose] def subSlice (bs : Bytes) (p e : Nat) : Bytes :=
  (bs.take e).drop p

theorem subSlice_self (bs : Bytes) : subSlice bs 0 bs.length = bs := by
  simp [subSlice]

theorem subSlice_nil (bs : Bytes) {p e : Nat} (h : e ≤ p) : subSlice bs p e = [] := by
  unfold subSlice
  rw [List.drop_eq_nil_iff, List.length_take]
  omega

theorem subSlice_cons {bs : Bytes} {p e : Nat} (he : e ≤ bs.length) (hp : p < e) :
    subSlice bs p e = bs.getD p 0#8 :: subSlice bs (p + 1) e := by
  unfold subSlice
  have hlt : p < (bs.take e).length := by rw [List.length_take]; omega
  rw [List.drop_eq_getElem_cons hlt]
  congr 1
  rw [List.getElem_take, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
    Option.getD_some]

theorem subSlice_length {bs : Bytes} {p e : Nat} (he : e ≤ bs.length) (_hp : p ≤ e) :
    (subSlice bs p e).length = e - p := by
  unfold subSlice
  rw [List.length_drop, List.length_take, Nat.min_eq_left he]

theorem subSlice_take_bytes {bs : Bytes} {p e k : Nat} (_he : e ≤ bs.length) (hle : p + k ≤ e) :
    (subSlice bs p e).take k = (bs.drop p).take k := by
  unfold subSlice
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]

theorem subSlice_take_sub {bs : Bytes} {p e k : Nat} (hle : p + k ≤ e) :
    (subSlice bs p e).take k = subSlice bs p (p + k) := by
  unfold subSlice
  rw [List.drop_take, List.take_take, List.drop_take, Nat.min_eq_left (by omega),
    show p + k - p = k by omega]

theorem subSlice_drop (bs : Bytes) (p e k : Nat) :
    (subSlice bs p e).drop k = subSlice bs (p + k) e := by
  unfold subSlice
  rw [List.drop_drop]

theorem takeExact_toOption (n : Nat) (bs : Bytes) :
    (takeExact n bs).toOption =
      if bs.length < n then none else some (bs.take n, bs.drop n) := by
  induction n generalizing bs with
  | zero =>
    simp [takeExact, Except.toOption]
  | succ k ih =>
    cases bs with
    | nil =>
      simp [takeExact, Except.toOption]
    | cons b rest =>
      have hlen : (b :: rest).length < k + 1 ↔ rest.length < k := by
        simp only [List.length_cons]; omega
      rw [if_congr hlen rfl rfl]
      have hi := ih rest
      cases h : takeExact k rest with
      | error err =>
        rw [h] at hi
        simp only [takeExact, h, Bind.bind, Except.bind, Except.toOption] at hi ⊢
        by_cases hlt : rest.length < k
        · simp [hlt]
        · simp [hlt] at hi
      | ok pr =>
        rcases pr with ⟨hd, tl⟩
        rw [h] at hi
        simp only [takeExact, h, Bind.bind, Except.bind, Except.toOption] at hi ⊢
        by_cases hlt : rest.length < k
        · simp [hlt] at hi
        · simp only [hlt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hi ⊢
          exact ⟨congrArg (b :: ·) hi.1, hi.2⟩

theorem dropExact_toOption (n : Nat) (bs : Bytes) :
    (dropExact n bs).toOption =
      if bs.length < n then none else some (bs.drop n) := by
  induction n generalizing bs with
  | zero =>
    simp [dropExact, Except.toOption]
  | succ k ih =>
    cases bs with
    | nil =>
      simp [dropExact, Except.toOption]
    | cons b rest =>
      simp only [dropExact, List.length_cons, List.drop_succ_cons]
      rw [ih rest]
      have hlen : rest.length + 1 < k + 1 ↔ rest.length < k := by omega
      rw [if_congr hlen rfl rfl]

theorem except_bind_toOption {ε α β : Type} (x : Except ε α) (f : α → Except ε β) :
    (x >>= f).toOption = x.toOption.bind (fun a => (f a).toOption) := by
  cases x <;> rfl

theorem decodeVarintAux_suffix :
    ∀ (fuel idx : Nat) (acc : BitVec 64) (bs : Bytes) (v : BitVec 64) (rest : Bytes),
      (decodeVarintAux fuel idx acc bs).toOption = some (v, rest) →
      ∃ k, 1 ≤ k ∧ k ≤ bs.length ∧ rest = bs.drop k
  | 0, _, _, _, _, _, h => by simp [decodeVarintAux, Except.toOption] at h
  | fuel + 1, idx, acc, [], _, _, h => by simp [decodeVarintAux, Except.toOption] at h
  | fuel + 1, idx, acc, b :: tl, v, rest, h => by
    simp only [decodeVarintAux] at h
    split_ifs at h with h9 hb2 hb80
    · simp [Except.toOption] at h
    · simp only [Except.toOption, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨1, le_rfl, by simp, h.2.symm⟩
    · simp only [Except.toOption, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨1, le_rfl, by simp, h.2.symm⟩
    · obtain ⟨k, hk1, hkle, hrest⟩ := decodeVarintAux_suffix fuel (idx + 1) _ tl v rest h
      exact ⟨k + 1, by omega, by simp; omega, hrest⟩

theorem decodeVarint_slice {bs : Bytes} {p e : Nat} {v : BitVec 64} {rest : Bytes}
    (he : e ≤ bs.length) (hp : p ≤ e)
    (h : (decodeVarint (subSlice bs p e)).toOption = some (v, rest)) :
    p < e - rest.length ∧ e - rest.length ≤ e ∧ rest = subSlice bs (e - rest.length) e := by
  obtain ⟨k, hk1, hkle, hr⟩ := decodeVarintAux_suffix 10 0 0#64 (subSlice bs p e) v rest h
  have hsl := subSlice_length he hp
  have hrl : rest.length = e - p - k := by
    rw [hr, List.length_drop, hsl]
  have hp1_eq : e - rest.length = p + k := by omega
  rw [hp1_eq, hr, subSlice_drop]
  exact ⟨by omega, by omega, rfl⟩

theorem decodeVarint_length_lt {bs : Bytes} {v : BitVec 64} {rest : Bytes}
    (h : (decodeVarint bs).toOption = some (v, rest)) : rest.length < bs.length := by
  obtain ⟨k, hk1, hkle, rfl⟩ := decodeVarintAux_suffix 10 0 0#64 bs v rest h
  rw [List.length_drop]
  omega

theorem decodeKey_toOption (bs : Bytes) :
    (decodeKey bs).toOption =
      match (decodeVarint bs).toOption with
      | none => none
      | some (key, rest) =>
        if key > 0xffffffff#64 then none
        else match WireType.ofU64? (key &&& 0x7#64) with
          | none => none
          | some wt =>
            let tag : BitVec 32 := (key >>> 3).truncate 32
            if tag < MIN_TAG then none else some ((tag, wt), rest) := by
  unfold decodeKey
  cases hdv : decodeVarint bs with
  | error _ => simp [Bind.bind, Except.bind, Except.toOption]
  | ok pr =>
    rcases pr with ⟨key, rest⟩
    dsimp only [Bind.bind, Except.bind, Except.toOption]
    by_cases hk : key > 0xffffffff#64
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      cases WireType.ofU64? (key &&& 0x7#64) with
      | none => rfl
      | some wt =>
        dsimp only [Bind.bind, Except.bind]
        by_cases ht : (key >>> 3).truncate 32 < MIN_TAG <;> simp [ht]

theorem decodeKey_length_lt {bs : Bytes} {kw : BitVec 32 × WireType} {rest : Bytes}
    (h : (decodeKey bs).toOption = some (kw, rest)) : rest.length < bs.length := by
  rw [decodeKey_toOption] at h
  cases hdv : (decodeVarint bs).toOption with
  | none => simp [hdv] at h
  | some pr =>
    rcases pr with ⟨key, rest0⟩
    rw [hdv] at h
    dsimp only at h
    by_cases hk : key > 0xffffffff#64
    · simp [hk] at h
    · simp only [hk, ↓reduceIte] at h
      cases hwt : WireType.ofU64? (key &&& 0x7#64) with
      | none => simp [hwt] at h
      | some wt =>
        rw [hwt] at h
        dsimp only at h
        by_cases ht : (key >>> 3).truncate 32 < MIN_TAG
        · simp [ht] at h
        · simp only [ht, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.2]
          exact decodeVarint_length_lt hdv

theorem decodeKey_slice {bs : Bytes} {p e : Nat} {tag : BitVec 32} {wt : WireType} {rest : Bytes}
    (he : e ≤ bs.length) (hp : p ≤ e)
    (h : (decodeKey (subSlice bs p e)).toOption = some ((tag, wt), rest)) :
    p < e - rest.length ∧ e - rest.length ≤ e ∧ rest = subSlice bs (e - rest.length) e ∧
    1 ≤ tag.toNat ∧ tag.toNat < 2 ^ 29 := by
  rw [decodeKey_toOption] at h
  cases hdv : (decodeVarint (subSlice bs p e)).toOption with
  | none => simp [hdv] at h
  | some pr =>
    rcases pr with ⟨key, rest0⟩
    rw [hdv] at h
    dsimp only at h
    by_cases hk : key > 0xffffffff#64
    · simp [hk] at h
    · simp only [hk, ↓reduceIte] at h
      cases hwt : WireType.ofU64? (key &&& 0x7#64) with
      | none => simp [hwt] at h
      | some wt' =>
        rw [hwt] at h
        dsimp only at h
        by_cases ht : (key >>> 3).truncate 32 < MIN_TAG
        · simp [ht] at h
        · simp only [ht, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
          obtain ⟨h1, h2, h3⟩ := decodeVarint_slice he hp hdv
          have hk_le : key.toNat ≤ 0xffffffff := by
            simpa [BitVec.lt_def] using hk
          have ht_ge : 1 ≤ ((key >>> 3).truncate 32).toNat := by
            have : ¬ ((key >>> 3).truncate 32).toNat < 1 := by
              simpa [MIN_TAG, BitVec.lt_def] using ht
            omega
          have ht_lt : ((key >>> 3).truncate 32).toNat < 2 ^ 29 := by
            rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
            omega
          exact ⟨h1, h2, h3, ht_ge, ht_lt⟩

theorem skipFieldNonGroup_suffix {wt : WireType} {bs rest : Bytes}
    (h : (skipFieldNonGroup wt bs).toOption = some rest) :
    ∃ k, k ≤ bs.length ∧ rest = bs.drop k := by
  cases wt with
  | varint =>
    simp only [skipFieldNonGroup, except_bind_toOption] at h
    cases hdv : (decodeVarint bs).toOption with
    | none => simp [hdv] at h
    | some pr =>
      rcases pr with ⟨_, r⟩
      rw [hdv] at h
      simp only [Option.bind, Except.toOption, Option.some.injEq] at h
      subst h
      obtain ⟨k, _, hkle, rfl⟩ := decodeVarintAux_suffix 10 0 0#64 bs _ r hdv
      exact ⟨k, hkle, rfl⟩
  | ThirtyTwoBit =>
    simp only [skipFieldNonGroup, dropExact_toOption] at h
    split_ifs at h with hlt
    simp only [Option.some.injEq] at h
    exact ⟨4, by omega, h.symm⟩
  | SixtyFourBit =>
    simp only [skipFieldNonGroup, dropExact_toOption] at h
    split_ifs at h with hlt
    simp only [Option.some.injEq] at h
    exact ⟨8, by omega, h.symm⟩
  | lengthDelimited =>
    simp only [skipFieldNonGroup, except_bind_toOption] at h
    cases hdv : (decodeVarint bs).toOption with
    | none => simp [hdv] at h
    | some pr =>
      rcases pr with ⟨len, r0⟩
      rw [hdv] at h
      simp only [Option.bind, dropExact_toOption] at h
      split_ifs at h with hlt
      simp only [Option.some.injEq] at h
      obtain ⟨k, _, hkle, rfl⟩ := decodeVarintAux_suffix 10 0 0#64 bs len r0 hdv
      rw [List.length_drop] at hlt
      rw [List.drop_drop] at h
      exact ⟨k + len.toNat, by omega, h.symm⟩
  | startGroup | endGroup =>
    simp [skipFieldNonGroup, Except.toOption] at h

theorem skip_fuel_and_suffix :
    ∀ (n : Nat),
      (∀ (bs : Bytes), bs.length ≤ n →
        ∀ (d : Nat) (tag : BitVec 32) (f1 f2 : Nat), bs.length ≤ f1 → bs.length ≤ f2 →
          (skipGroupLoop (skipFieldAux d) f1 tag bs).toOption =
            (skipGroupLoop (skipFieldAux d) f2 tag bs).toOption ∧
          (∀ rest, (skipGroupLoop (skipFieldAux d) f1 tag bs).toOption = some rest →
            ∃ k, 1 ≤ k ∧ k ≤ bs.length ∧ rest = bs.drop k)) ∧
      (∀ (bs : Bytes), bs.length ≤ n →
        ∀ (d : Nat) (wt : WireType) (tag : BitVec 32) (rest : Bytes),
          (skipFieldAux d wt tag bs).toOption = some rest →
          ∃ k, k ≤ bs.length ∧ rest = bs.drop k)
  | 0 => by
    have hg : ∀ (bs : Bytes), bs.length ≤ 0 →
        ∀ (d : Nat) (tag : BitVec 32) (f1 f2 : Nat), bs.length ≤ f1 → bs.length ≤ f2 →
          (skipGroupLoop (skipFieldAux d) f1 tag bs).toOption =
            (skipGroupLoop (skipFieldAux d) f2 tag bs).toOption ∧
          (∀ rest, (skipGroupLoop (skipFieldAux d) f1 tag bs).toOption = some rest →
            ∃ k, 1 ≤ k ∧ k ≤ bs.length ∧ rest = bs.drop k) := by
      intro bs hbs d tag f1 f2 _ _
      have hb0 : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hb0
      have hnone : ∀ f, (skipGroupLoop (skipFieldAux d) f tag []).toOption = none := by
        intro f
        cases f <;> simp [skipGroupLoop, decodeKey, decodeVarint, decodeVarintAux,
          bind, Except.bind, Except.toOption]
      rw [hnone f1, hnone f2]
      exact ⟨rfl, fun _ h => by cases h⟩
    refine ⟨hg, ?_⟩
    intro bs hbs d wt tag rest hsf
    cases d with
    | zero => simp [skipFieldAux, Except.toOption] at hsf
    | succ d' =>
      simp only [skipFieldAux] at hsf
      split_ifs at hsf with hsg
      · obtain ⟨_, h2⟩ := hg bs hbs d' tag bs.length bs.length le_rfl le_rfl
        obtain ⟨k, _, hkle, hr⟩ := h2 rest hsf
        exact ⟨k, hkle, hr⟩
      · exact skipFieldNonGroup_suffix hsf
  | n + 1 => by
    obtain ⟨ihG, ihF⟩ := skip_fuel_and_suffix n
    have hg : ∀ (bs : Bytes), bs.length ≤ n + 1 →
        ∀ (d : Nat) (tag : BitVec 32) (f1 f2 : Nat), bs.length ≤ f1 → bs.length ≤ f2 →
          (skipGroupLoop (skipFieldAux d) f1 tag bs).toOption =
            (skipGroupLoop (skipFieldAux d) f2 tag bs).toOption ∧
          (∀ rest, (skipGroupLoop (skipFieldAux d) f1 tag bs).toOption = some rest →
            ∃ k, 1 ≤ k ∧ k ≤ bs.length ∧ rest = bs.drop k) := by
      intro bs hbs d tag f1 f2 hf1 hf2
      cases bs with
      | nil => exact ihG [] (by simp) d tag f1 f2 (by simp) (by simp)
      | cons b tl =>
        obtain ⟨f1', rfl⟩ : ∃ k, f1 = k + 1 := ⟨f1 - 1, by simp at hf1; omega⟩
        obtain ⟨f2', rfl⟩ : ∃ k, f2 = k + 1 := ⟨f2 - 1, by simp at hf2; omega⟩
        simp only [skipGroupLoop, except_bind_toOption]
        cases hdk : (decodeKey (b :: tl)).toOption with
        | none => exact ⟨rfl, fun _ h => by cases h⟩
        | some pr =>
          rcases pr with ⟨⟨itag, iwt⟩, r0⟩
          obtain ⟨_, _, hr0, _, _⟩ := decodeKey_slice (bs := b :: tl) (p := 0)
            (e := (b :: tl).length) le_rfl (Nat.zero_le _)
            (by rw [subSlice_self]; exact hdk)
          have hk0_pos : r0.length < (b :: tl).length := decodeKey_length_lt hdk
          set k0 := (b :: tl).length - r0.length
          have hk0_1 : 1 ≤ k0 := by omega
          have hk0_le : k0 ≤ (b :: tl).length := by omega
          have hr0' : r0 = (b :: tl).drop k0 := by
            simpa [subSlice, k0] using hr0
          have hr0_len : r0.length ≤ n := by simp at hbs hk0_pos; omega
          dsimp only [Option.bind]
          by_cases hend : (iwt == .endGroup) = true
          · simp only [hend, ↓reduceIte]
            by_cases hne : (itag != tag) = true
            · simp [hne, Except.toOption]
            · simp only [hne, Bool.false_eq_true, ↓reduceIte, Except.toOption, Option.some.injEq]
              exact ⟨trivial, fun rest h => by subst h; exact ⟨k0, hk0_1, hk0_le, hr0'⟩⟩
          · simp only [hend, Bool.false_eq_true, ↓reduceIte]
            rw [except_bind_toOption, except_bind_toOption]
            cases hsf : (skipFieldAux d iwt itag r0).toOption with
            | none => exact ⟨rfl, fun _ h => by cases h⟩
            | some r1 =>
              obtain ⟨k1, hk1_le, hr1⟩ := ihF r0 hr0_len d iwt itag r1 hsf
              have hr1_len : r1.length ≤ n := by
                rw [hr1, List.length_drop]; omega
              obtain ⟨heq, hsuf⟩ := ihG r1 hr1_len d tag f1' f2'
                (by rw [hr1, List.length_drop]; simp at hf1 hk0_pos; omega)
                (by rw [hr1, List.length_drop]; simp at hf2 hk0_pos; omega)
              dsimp only [Option.bind]
              refine ⟨heq, fun rest h => ?_⟩
              obtain ⟨k2, hk2_1, hk2_le, hr2⟩ := hsuf rest h
              rw [hr0', List.length_drop] at hk1_le
              rw [hr1, hr0', List.drop_drop, List.length_drop] at hk2_le
              rw [hr2, hr1, hr0', List.drop_drop, List.drop_drop]
              exact ⟨k0 + (k1 + k2), by omega, by omega, rfl⟩
    refine ⟨hg, ?_⟩
    intro bs hbs d wt tag rest hsf
    cases d with
    | zero => simp [skipFieldAux, Except.toOption] at hsf
    | succ d' =>
      simp only [skipFieldAux] at hsf
      split_ifs at hsf with hsg
      · obtain ⟨_, h2⟩ := hg bs hbs d' tag bs.length bs.length le_rfl le_rfl
        obtain ⟨k, _, hkle, hr⟩ := h2 rest hsf
        exact ⟨k, hkle, hr⟩
      · exact skipFieldNonGroup_suffix hsf

theorem skipGroupLoop_unroll (d : Nat) (tag : BitVec 32) (bs : Bytes) :
    (skipGroupLoop (skipFieldAux d) bs.length tag bs).toOption =
      match (decodeKey bs).toOption with
      | none => none
      | some ((itag, iwt), rest) =>
        if iwt == .endGroup then
          if itag != tag then none else some rest
        else
          match (skipFieldAux d iwt itag rest).toOption with
          | none => none
          | some rest' => (skipGroupLoop (skipFieldAux d) rest'.length tag rest').toOption := by
  cases bs with
  | nil =>
    simp [skipGroupLoop, decodeKey, decodeVarint, decodeVarintAux,
      Bind.bind, Except.bind, Except.toOption]
  | cons b tl =>
    simp only [List.length_cons, skipGroupLoop, except_bind_toOption]
    cases hdk : (decodeKey (b :: tl)).toOption with
    | none => rfl
    | some pr =>
      rcases pr with ⟨⟨itag, iwt⟩, rest⟩
      have hr_lt := decodeKey_length_lt hdk
      dsimp only [Option.bind]
      split_ifs with hend hne
      · rfl
      · rfl
      · rw [except_bind_toOption]
        cases hsf : (skipFieldAux d iwt itag rest).toOption with
        | none => rfl
        | some rest' =>
          dsimp only [Option.bind]
          obtain ⟨k, hkle, rfl⟩ := (skip_fuel_and_suffix rest.length).2 rest le_rfl d iwt itag rest' hsf
          exact ((skip_fuel_and_suffix (rest.drop k).length).1 (rest.drop k) le_rfl d tag
            tl.length (rest.drop k).length (by rw [List.length_drop]; simp at hr_lt; omega) le_rfl).1

theorem skipField_slice {bs : Bytes} {p e d : Nat} {wt : WireType} {tag : BitVec 32} {rest : Bytes}
    (he : e ≤ bs.length) (hp : p ≤ e)
    (h : (skipField wt tag (subSlice bs p e) d).toOption = some rest) :
    p ≤ e - rest.length ∧ e - rest.length ≤ e ∧ rest = subSlice bs (e - rest.length) e := by
  obtain ⟨k, hkle, hr⟩ := (skip_fuel_and_suffix (subSlice bs p e).length).2
    (subSlice bs p e) le_rfl d wt tag rest h
  have hsl := subSlice_length he hp
  have hrl : rest.length = e - p - k := by rw [hr, List.length_drop, hsl]
  have hp1_eq : e - rest.length = p + k := by omega
  rw [hp1_eq, hr, subSlice_drop]
  exact ⟨by omega, by omega, rfl⟩

theorem skipGroup_slice {bs : Bytes} {p e d : Nat} {tag : BitVec 32} {rest : Bytes}
    (he : e ≤ bs.length) (hp : p ≤ e)
    (h : (skipGroupLoop (skipFieldAux d) (subSlice bs p e).length tag (subSlice bs p e)).toOption =
      some rest) :
    p < e - rest.length ∧ e - rest.length ≤ e ∧ rest = subSlice bs (e - rest.length) e := by
  obtain ⟨k, hk1, hkle, hr⟩ := ((skip_fuel_and_suffix (subSlice bs p e).length).1
    (subSlice bs p e) le_rfl d tag _ _ le_rfl le_rfl).2 rest h
  have hsl := subSlice_length he hp
  have hrl : rest.length = e - p - k := by rw [hr, List.length_drop, hsl]
  have hp1_eq : e - rest.length = p + k := by omega
  rw [hp1_eq, hr, subSlice_drop]
  exact ⟨by omega, by omega, rfl⟩

theorem skipField_length_le {wt : WireType} {tag : BitVec 32} {bs rest : Bytes} {d : Nat}
    (h : (skipField wt tag bs d).toOption = some rest) : rest.length ≤ bs.length := by
  obtain ⟨k, _, rfl⟩ := (skip_fuel_and_suffix bs.length).2 bs le_rfl d wt tag rest h
  rw [List.length_drop]; omega

theorem mergeFieldsLoop_fuel_irrel {M : Type}
    (mf : M → BitVec 32 → WireType → Bytes → Nat → Except DecodeErr (M × Bytes))
    (hmf : ∀ m t wt b d m' r, (mf m t wt b d).toOption = some (m', r) → r.length ≤ b.length) :
    ∀ (n : Nat) (bs : Bytes), bs.length ≤ n →
      ∀ (m : M) (d f1 f2 : Nat), bs.length ≤ f1 → bs.length ≤ f2 →
        (mergeFieldsLoop mf f1 m bs d).toOption = (mergeFieldsLoop mf f2 m bs d).toOption
  | 0, bs, hbs, m, d, f1, f2, _, _ => by
    have hb0 : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hb0; cases f1 <;> cases f2 <;> rfl
  | n + 1, [], _, m, d, f1, f2, _, _ => by cases f1 <;> cases f2 <;> rfl
  | n + 1, b :: tl, hbs, m, d, f1, f2, hf1, hf2 => by
    obtain ⟨f1', rfl⟩ : ∃ k, f1 = k + 1 := ⟨f1 - 1, by simp at hf1; omega⟩
    obtain ⟨f2', rfl⟩ : ∃ k, f2 = k + 1 := ⟨f2 - 1, by simp at hf2; omega⟩
    simp only [mergeFieldsLoop, except_bind_toOption]
    cases hdk : (decodeKey (b :: tl)).toOption with
    | none => rfl
    | some pr =>
      rcases pr with ⟨⟨tag, wt⟩, rest⟩
      have hr_lt := decodeKey_length_lt hdk
      dsimp only [Option.bind]
      cases hm : (mf m tag wt rest d).toOption with
      | none => rfl
      | some pm =>
        rcases pm with ⟨m', rest'⟩
        have hr'_le := hmf m tag wt rest d m' rest' hm
        dsimp only [Option.bind]
        exact mergeFieldsLoop_fuel_irrel mf hmf n rest'
          (by simp at hbs hr_lt; omega) m' d f1' f2'
          (by simp at hf1 hr_lt; omega) (by simp at hf2 hr_lt; omega)

theorem mergeFieldsLoop_unroll {M : Type}
    (mf : M → BitVec 32 → WireType → Bytes → Nat → Except DecodeErr (M × Bytes))
    (hmf : ∀ m t wt b d m' r, (mf m t wt b d).toOption = some (m', r) → r.length ≤ b.length)
    (m : M) (b : BitVec 8) (tl : Bytes) (d : Nat) :
    (mergeFieldsLoop mf (b :: tl).length m (b :: tl) d).toOption =
      match (decodeKey (b :: tl)).toOption with
      | none => none
      | some ((tag, wt), rest) =>
        match (mf m tag wt rest d).toOption with
        | none => none
        | some (m', rest') => (mergeFieldsLoop mf rest'.length m' rest' d).toOption := by
  simp only [List.length_cons, mergeFieldsLoop, except_bind_toOption]
  cases hdk : (decodeKey (b :: tl)).toOption with
  | none => rfl
  | some pr =>
    rcases pr with ⟨⟨tag, wt⟩, rest⟩
    have hr_lt := decodeKey_length_lt hdk
    dsimp only [Option.bind]
    cases hm : (mf m tag wt rest d).toOption with
    | none => rfl
    | some pm =>
      rcases pm with ⟨m', rest'⟩
      have hr'_le := hmf m tag wt rest d m' rest' hm
      dsimp only [Option.bind]
      exact mergeFieldsLoop_fuel_irrel mf hmf tl.length rest'
        (by simp at hr_lt; omega) m' d tl.length rest'.length
        (by simp at hr_lt; omega) le_rfl

end CodecFacts

/-! ## 2. Slice-Positioned Schema Evaluator (`flatCtx`) & Machine Denotation (`evalSpqrM`) -/

section FlatEval

/-- Mutable scratch store projected from `SpqrMState`. -/
structure FlatStore where
  slots       : Nat → Nat := fun _ => 0
  encPtsRev   : List SliceRef := []
  encPolysRev : List SliceRef := []
  decPtsRev   : List SliceRef := []

@[expose] def storeOf (s : SpqrMState) : FlatStore :=
  { slots := s.slots
    encPtsRev := s.encPtsRev
    encPolysRev := s.encPolysRev
    decPtsRev := s.decPtsRev }

@[expose] def FlatStore.toFlat (fs : FlatStore) : FlatPqState :=
  slotsToFlat fs.slots fs.encPtsRev fs.encPolysRev fs.decPtsRev

/-- Recursion-limit budget `depth = 100 - msgDepth` of context `ctx ∈ 0..13`. -/
@[expose] def ctxDepth : Nat → Nat
  | 0 => 100
  | 1 | 2 | 3 => 99
  | 4 | 5 | 6 | 7 => 98
  | 8 | 9 | 10 | 11 | 12 => 97
  | _ => 96

/-- Nesting rank `4 - msgDepth` (`4` at top level `ctx = 0`, `0` at leaf `ctx = 13`). -/
@[expose] def ctxRank (ctx : Nat) : Nat :=
  ctxDepth ctx - 96

/-- Schema action for `(ctx, curLinkIdx, slots[81], tag)`. -/
inductive SchemaAction where
  | skip
  | scalar (mode target : Nat)
  | bytes (target : Nat)
  | repBytes (target : Nat)
  | subMsg (nextCtx nextVarTag : Nat)

@[expose] def schemaOf (ctx cli vt tag : Nat) : SchemaAction :=
  if ctx = 0 then
    if tag = 1 then .subMsg 1 0
    else if tag = 2 then .subMsg 2 0
    else if tag = 3 then .subMsg 3 0
    else .skip
  else if ctx = 1 then
    if tag = 1 then .bytes 2
    else if tag = 2 then .scalar 4 4
    else if tag = 3 then .scalar 4 5
    else if tag = 4 then .subMsg 4 0
    else .skip
  else if ctx = 2 then
    if tag = 1 then .scalar 4 11
    else if tag = 2 then .scalar 5 12
    else if tag = 3 then .subMsg 6 0
    else if tag = 4 then .bytes 13
    else if tag = 5 then .scalar 5 15
    else if tag = 6 then .subMsg 5 0
    else .skip
  else if ctx = 3 then
    if 1 ≤ tag ∧ tag ≤ 11 then .subMsg 7 tag else .skip
  else if ctx = 4 then
    if tag = 1 then .scalar 4 7
    else if tag = 2 then .scalar 4 8
    else .skip
  else if ctx = 5 then
    if tag = 1 then .scalar 4 17
    else if tag = 2 then .scalar 4 18
    else .skip
  else if ctx = 6 then
    if tag = 1 then .subMsg 8 0
    else if tag = 2 then .subMsg 9 0
    else .skip
  else if ctx = 7 then
    if tag = 1 then .subMsg 10 0
    else if v1EncTag vt ≠ 0 ∧ tag = v1EncTag vt then .subMsg 11 0
    else if v1DecTag vt ≠ 0 ∧ tag = v1DecTag vt then .subMsg 12 0
    else .skip
  else if ctx = 8 then
    let b := 20 + 12 * cli
    if tag = 1 then .scalar 4 (b + 1)
    else if tag = 2 then .bytes (b + 2)
    else if tag = 3 then .bytes (b + 4)
    else .skip
  else if ctx = 9 then
    let b := 26 + 12 * cli
    if tag = 1 then .scalar 4 (b + 1)
    else if tag = 2 then .bytes (b + 2)
    else if tag = 3 then .bytes (b + 4)
    else .skip
  else if ctx = 10 then
    let mb := v1MaxBytesTag vt
    if tag = 1 then .scalar 5 83
    else if tag = 2 then .subMsg 13 0
    else if tag = 3 ∧ 3 ≤ mb then .bytes 89
    else if tag = 4 ∧ 4 ≤ mb then .bytes 91
    else if tag = 5 ∧ 5 ≤ mb then .bytes 93
    else .skip
  else if ctx = 11 then
    if tag = 1 then .scalar 4 96
    else if tag = 2 then .repBytes 0
    else if tag = 3 then .repBytes 1
    else .skip
  else if ctx = 12 then
    if tag = 1 then .scalar 4 100
    else if tag = 2 then .scalar 4 101
    else if tag = 3 then .repBytes 2
    else if tag = 4 then .scalar 6 103
    else .skip
  else
    if tag = 1 then .bytes 85
    else if tag = 2 then .bytes 87
    else .skip

/-- Pure store update on entering `nextCtx` (`spqrEnterSub`). -/
@[expose] def enterSubStore (nextCtx nextVarTag curLinkIdx : Nat) (fs : FlatStore) :
    Nat × FlatStore :=
  if nextCtx = 1 then (curLinkIdx, { fs with slots := setSlot fs.slots 1 1 })
  else if nextCtx = 2 then (curLinkIdx, { fs with slots := setSlot fs.slots 10 1 })
  else if nextCtx = 3 then (curLinkIdx, { fs with slots := setSlot fs.slots 80 1 })
  else if nextCtx = 4 then (curLinkIdx, { fs with slots := setSlot fs.slots 6 1 })
  else if nextCtx = 5 then (curLinkIdx, { fs with slots := setSlot fs.slots 16 1 })
  else if nextCtx = 6 then
    let cnt := fs.slots 19
    let idx := if cnt < 4 then cnt else 4
    let cnt' := if cnt < 4 then cnt + 1 else 4
    let sl1 := clearRange (setSlot fs.slots 19 cnt') (20 + 12 * idx) 12
    (idx, { fs with slots := sl1 })
  else if nextCtx = 7 then
    if fs.slots 81 = nextVarTag then (curLinkIdx, fs)
    else
      let sl1 := setSlot (clearRange fs.slots 82 22) 81 nextVarTag
      (curLinkIdx, { slots := sl1, encPtsRev := [], encPolysRev := [], decPtsRev := [] })
  else if nextCtx = 8 then
    (curLinkIdx, { fs with slots := setSlot fs.slots (20 + 12 * curLinkIdx) 1 })
  else if nextCtx = 9 then
    (curLinkIdx, { fs with slots := setSlot fs.slots (26 + 12 * curLinkIdx) 1 })
  else if nextCtx = 10 then (curLinkIdx, { fs with slots := setSlot fs.slots 82 1 })
  else if nextCtx = 11 then (curLinkIdx, { fs with slots := setSlot fs.slots 95 1 })
  else if nextCtx = 12 then (curLinkIdx, { fs with slots := setSlot fs.slots 99 1 })
  else (curLinkIdx, { fs with slots := setSlot fs.slots 84 1 })

/-- Pure store update for scalar modes `4, 5, 6`. -/
@[expose] def applyScalarStore (mode target val : Nat) (fs : FlatStore) : FlatStore :=
  if mode = 4 then { fs with slots := setSlot fs.slots target (val % 2 ^ 32) }
  else if mode = 5 then { fs with slots := setSlot fs.slots target val }
  else { fs with slots := setSlot fs.slots target (if val = 0 then 0 else 1) }

/-- Pure store update for `mode = 7` (`bytes` slice). -/
@[expose] def applyBytesStore (target p2 val : Nat) (fs : FlatStore) : FlatStore :=
  { fs with slots := setSlot (setSlot fs.slots target p2) (target + 1) val }

/-- Pure store update for `mode = 8` (repeated `bytes` slice). -/
@[expose] def applyRepBytesStore (target p2 val : Nat) (fs : FlatStore) : FlatStore :=
  let sl : SliceRef := ⟨p2, val⟩
  if target = 0 then { fs with encPtsRev := sl :: fs.encPtsRev }
  else if target = 1 then { fs with encPolysRev := sl :: fs.encPolysRev }
  else { fs with decPtsRev := sl :: fs.decPtsRev }

/-- Single field step at `p1 ≤ curEnd` after decoding `(tagBV, wt)`. -/
@[expose] def flatFieldStep
    (sub : Nat → Nat → Nat → Nat → FlatStore → Option (Nat × FlatStore))
    (bs : Bytes) (ctx cli p1 curEnd : Nat) (tagBV : BitVec 32) (wt : WireType) (fs : FlatStore) :
    Option (Nat × Nat × FlatStore) :=
  let slice1 := subSlice bs p1 curEnd
  match schemaOf ctx cli (fs.slots 81) tagBV.toNat with
  | .skip =>
    match (skipField wt tagBV slice1 (ctxDepth ctx)).toOption with
    | none => none
    | some rest' =>
      let p2 := curEnd - rest'.length
      if p1 ≤ p2 then some (p2, cli, fs) else none
  | .scalar mode tgt =>
    if wt == .varint then
      match (decodeVarint slice1).toOption with
      | none => none
      | some (valBV, rest') =>
        let p2 := curEnd - rest'.length
        if p1 < p2 then some (p2, cli, applyScalarStore mode tgt valBV.toNat fs) else none
    else none
  | .bytes tgt =>
    if wt == .lengthDelimited then
      match (decodeVarint slice1).toOption with
      | none => none
      | some (lenBV, rest') =>
        let p2 := curEnd - rest'.length
        let val := lenBV.toNat
        if p1 < p2 ∧ val ≤ curEnd - p2 then
          some (p2 + val, cli, applyBytesStore tgt p2 val fs)
        else none
    else none
  | .repBytes tgt =>
    if wt == .lengthDelimited then
      match (decodeVarint slice1).toOption with
      | none => none
      | some (lenBV, rest') =>
        let p2 := curEnd - rest'.length
        let val := lenBV.toNat
        if p1 < p2 ∧ val ≤ curEnd - p2 then
          some (p2 + val, cli, applyRepBytesStore tgt p2 val fs)
        else none
    else none
  | .subMsg nextCtx nv =>
    if wt == .lengthDelimited then
      match (decodeVarint slice1).toOption with
      | none => none
      | some (lenBV, rest') =>
        let p2 := curEnd - rest'.length
        let val := lenBV.toNat
        if p1 < p2 ∧ val ≤ curEnd - p2 then
          let (cli1, fs1) := enterSubStore nextCtx nv cli fs
          match sub nextCtx cli1 p2 (p2 + val) fs1 with
          | none => none
          | some (cli2, fs2) => some (p2 + val, cli2, fs2)
        else none
    else none

theorem flatFieldStep_pos_gt
    {sub : Nat → Nat → Nat → Nat → FlatStore → Option (Nat × FlatStore)}
    {bs : Bytes} {ctx cli pos p1 curEnd : Nat} {tagBV : BitVec 32} {wt : WireType}
    {fs : FlatStore} {p2 cli' : Nat} {fs' : FlatStore}
    (hp1 : pos < p1)
    (h : flatFieldStep sub bs ctx cli p1 curEnd tagBV wt fs = some (p2, cli', fs')) :
    pos < p2 := by
  unfold flatFieldStep at h
  cases hsc : schemaOf ctx cli (fs.slots 81) tagBV.toNat <;> rw [hsc] at h <;> dsimp only at h
  · cases hsf : (skipField wt tagBV (subSlice bs p1 curEnd) (ctxDepth ctx)).toOption with
    | none => simp [hsf] at h
    | some r =>
      rw [hsf] at h; dsimp only at h; split_ifs at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h; omega
  all_goals
    split_ifs at h with hwt
    cases hdv : (decodeVarint (subSlice bs p1 curEnd)).toOption with
    | none => simp [hdv] at h
    | some pr =>
      rcases pr with ⟨v, r⟩; rw [hdv] at h; dsimp only at h; split_ifs at h
      first
      | (simp only [Option.some.injEq, Prod.mk.injEq] at h; omega)
      | (cases hsub : sub _ _ _ _ _ with
         | none => rw [hsub] at h; cases h
         | some res => rcases res with ⟨_, _⟩; rw [hsub] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; omega)

/-- Message-field loop in `ctx` over `[pos, curEnd)`, calling `sub` on nested messages. -/
@[expose] def flatLoopOn
    (sub : Nat → Nat → Nat → Nat → FlatStore → Option (Nat × FlatStore))
    (bs : Bytes) (ctx cli pos curEnd : Nat) (fs : FlatStore) : Option (Nat × FlatStore) :=
  if _hpos : pos < curEnd then
    match _hdk : (decodeKey (subSlice bs pos curEnd)).toOption with
    | none => none
    | some ((tagBV, wt), rest) =>
      let p1 := curEnd - rest.length
      if hp1 : pos < p1 then
        match hst : flatFieldStep sub bs ctx cli p1 curEnd tagBV wt fs with
        | none => none
        | some (p2, cli', fs') =>
          have _ : pos < p2 := flatFieldStep_pos_gt hp1 hst
          flatLoopOn sub bs ctx cli' p2 curEnd fs'
      else none
  else some (cli, fs)
termination_by curEnd - pos
decreasing_by omega

theorem flatLoopOn_done (sub : Nat → Nat → Nat → Nat → FlatStore → Option (Nat × FlatStore))
    (bs : Bytes) (ctx cli pos curEnd : Nat) (fs : FlatStore) (h : ¬ pos < curEnd) :
    flatLoopOn sub bs ctx cli pos curEnd fs = some (cli, fs) := by
  rw [flatLoopOn]; simp [h]

theorem flatLoopOn_step (sub : Nat → Nat → Nat → Nat → FlatStore → Option (Nat × FlatStore))
    (bs : Bytes) {ctx cli pos curEnd : Nat} (fs : FlatStore)
    (he : curEnd ≤ bs.length) (hpos : pos < curEnd) :
    flatLoopOn sub bs ctx cli pos curEnd fs =
      match (decodeKey (subSlice bs pos curEnd)).toOption with
      | none => none
      | some ((tagBV, wt), rest) =>
        match flatFieldStep sub bs ctx cli (curEnd - rest.length) curEnd tagBV wt fs with
        | none => none
        | some (p2, cli', fs') => flatLoopOn sub bs ctx cli' p2 curEnd fs' := by
  conv_lhs => rw [flatLoopOn]
  simp only [hpos, ↓reduceDIte]
  cases hdk : (decodeKey (subSlice bs pos curEnd)).toOption with
  | none => rfl
  | some pr =>
    rcases pr with ⟨⟨tagBV, wt⟩, rest⟩
    obtain ⟨hp1, _, _, _, _⟩ := decodeKey_slice he (Nat.le_of_lt hpos) hdk
    simp only [hp1, ↓reduceDIte]
    cases flatFieldStep sub bs ctx cli (curEnd - rest.length) curEnd tagBV wt fs <;> rfl

/-- Rank-indexed flat message interpreter (`rk = ctxRank ctx + 1`, so `rk = 5` at `ctx = 0`). -/
@[expose] def flatCtx : Nat → Bytes → Nat → Nat → Nat → Nat → FlatStore →
    Option (Nat × FlatStore)
  | 0, _, _, _, _, _, _ => none
  | rk + 1, bs, ctx, cli, pos, curEnd, fs =>
    flatLoopOn (flatCtx rk bs) bs ctx cli pos curEnd fs

/-- Continuation across the open submessage stack `msgStk`. -/
@[expose] def runMsgStk (bs : Bytes) :
    List (Nat × Nat) → Nat → Nat → Nat → Nat → FlatStore → Option FlatStore
  | [], ctx, cli, pos, curEnd, fs =>
    (flatCtx (ctxRank ctx + 1) bs ctx cli pos curEnd fs).map Prod.snd
  | (pCtx, pEnd) :: ms, ctx, cli, pos, curEnd, fs =>
    match flatCtx (ctxRank ctx + 1) bs ctx cli pos curEnd fs with
    | none => none
    | some (cli', fs') => runMsgStk bs ms pCtx cli' curEnd pEnd fs'

/-- Continuation across open `startGroup` frames `grpStk`, then `runMsgStk`. -/
@[expose] def runWithGroups (bs : Bytes) (msgDepth : Nat) :
    List Nat → Nat → List (Nat × Nat) → Nat → Nat → Nat → FlatStore → Option FlatStore
  | [], pos, ms, ctx, cli, curEnd, fs =>
    runMsgStk bs ms ctx cli pos curEnd fs
  | g :: gs, pos, ms, ctx, cli, curEnd, fs =>
    let slice := subSlice bs pos curEnd
    let d := 100 - (msgDepth + (g :: gs).length)
    match (skipGroupLoop (skipFieldAux d) slice.length (BitVec.ofNat 32 g) slice).toOption with
    | none => none
    | some rest => runWithGroups bs msgDepth gs (curEnd - rest.length) ms ctx cli curEnd fs

/-- Mid-varint key continuation starting at `(vi, acc)` on `slice`. -/
@[expose] def decodeKeyFrom (vi : Nat) (acc : BitVec 64) (slice : Bytes) :
    Option ((BitVec 32 × WireType) × Bytes) :=
  match (decodeVarintAux (10 - vi) vi acc slice).toOption with
  | none => none
  | some (key, rest) =>
    if key > 0xffffffff#64 then none
    else match WireType.ofU64? (key &&& 0x7#64) with
      | none => none
      | some wt =>
        let tag : BitVec 32 := (key >>> 3).truncate 32
        if tag < MIN_TAG then none else some ((tag, wt), rest)

/-- Key-dispatch continuation at `p1` after decoding `(tagBV, wt)`. -/
@[expose] def dispatchKeyM (bs : Bytes) (s : SpqrMState) (p1 : Nat)
    (tagBV : BitVec 32) (wt : WireType) : Option FlatStore :=
  match s.grpStk with
  | [] =>
    match flatFieldStep (flatCtx (ctxRank s.ctx) bs) bs s.ctx s.curLinkIdx p1 s.curEnd
        tagBV wt (storeOf s) with
    | none => none
    | some (p2, cli', fs') => runMsgStk bs s.msgStk s.ctx cli' p2 s.curEnd fs'
  | g :: gs =>
    if wt == .endGroup then
      if tagBV.toNat = g then
        runWithGroups bs s.msgDepth gs p1 s.msgStk s.ctx s.curLinkIdx s.curEnd (storeOf s)
      else none
    else
      let d := 100 - (s.msgDepth + s.grpDepth)
      match (skipField wt tagBV (subSlice bs p1 s.curEnd) d).toOption with
      | none => none
      | some rest' =>
        runWithGroups bs s.msgDepth (g :: gs) (s.curEnd - rest'.length) s.msgStk
          s.ctx s.curLinkIdx s.curEnd (storeOf s)

/-- Value/length-varint continuation at `p2` after decoding `valBV` in `s.mode ∈ 1..8`. -/
@[expose] def dispatchValM (bs : Bytes) (s : SpqrMState) (p2 : Nat) (valBV : BitVec 64) :
    Option FlatStore :=
  let val := valBV.toNat
  if s.mode = 1 then
    runWithGroups bs s.msgDepth s.grpStk p2 s.msgStk s.ctx s.curLinkIdx s.curEnd (storeOf s)
  else if s.mode = 4 ∨ s.mode = 5 ∨ s.mode = 6 then
    runMsgStk bs s.msgStk s.ctx s.curLinkIdx p2 s.curEnd
      (applyScalarStore s.mode s.target val (storeOf s))
  else if s.curEnd - p2 < val then none
  else if s.mode = 2 then
    runWithGroups bs s.msgDepth s.grpStk (p2 + val) s.msgStk s.ctx s.curLinkIdx s.curEnd (storeOf s)
  else if s.mode = 3 then
    let (cli1, fs1) := enterSubStore s.target s.nextVarTag s.curLinkIdx (storeOf s)
    runMsgStk bs ((s.ctx, s.curEnd) :: s.msgStk) s.target cli1 p2 (p2 + val) fs1
  else if s.mode = 7 then
    runMsgStk bs s.msgStk s.ctx s.curLinkIdx (p2 + val) s.curEnd
      (applyBytesStore s.target p2 val (storeOf s))
  else
    runMsgStk bs s.msgStk s.ctx s.curLinkIdx (p2 + val) s.curEnd
      (applyRepBytesStore s.target p2 val (storeOf s))

/-- Exact continuation denotation of any `s : SpqrMState` on `bs`. -/
@[expose] def evalSpqrM (bs : Bytes) (s : SpqrMState) : Option FlatStore :=
  if s.err ≠ 0 then none
  else if s.mode = 0 then
    if s.shift = 0 then
      runWithGroups bs s.msgDepth s.grpStk s.pos s.msgStk s.ctx s.curLinkIdx s.curEnd (storeOf s)
    else
      let slice := subSlice bs s.pos s.curEnd
      match decodeKeyFrom (s.shift / 7) (BitVec.ofNat 64 s.acc) slice with
      | none => none
      | some ((tagBV, wt), rest) => dispatchKeyM bs s (s.curEnd - rest.length) tagBV wt
  else
    let slice := subSlice bs s.pos s.curEnd
    match (decodeVarintAux (10 - s.shift / 7) (s.shift / 7) (BitVec.ofNat 64 s.acc) slice).toOption
    with
    | none => none
    | some (valBV, rest) => dispatchValM bs s (s.curEnd - rest.length) valBV

end FlatEval

/-! ## 3. Stage A: Machine Invariants, `Valid`, and `spqrMDecode` ↔ `flatCtx` -/

section StageA

/-- Combined count + payload-length budget of repeated bytes lists. -/
@[expose] def listCost (fs : FlatStore) : Nat :=
  (fs.encPtsRev.length + fs.encPolysRev.length + fs.decPtsRev.length) +
  ((fs.encPtsRev.map SliceRef.len).sum + (fs.encPolysRev.map SliceRef.len).sum +
    (fs.decPtsRev.map SliceRef.len).sum)

/-- Valid parent → child edge in the message-context DAG. -/
@[expose] def ValidParent (pCtx cCtx : Nat) : Prop :=
  (pCtx = 0 ∧ (cCtx = 1 ∨ cCtx = 2 ∨ cCtx = 3)) ∨
  (pCtx = 1 ∧ cCtx = 4) ∨
  (pCtx = 2 ∧ (cCtx = 5 ∨ cCtx = 6)) ∨
  (pCtx = 3 ∧ cCtx = 7) ∨
  (pCtx = 6 ∧ (cCtx = 8 ∨ cCtx = 9)) ∨
  (pCtx = 7 ∧ (cCtx = 10 ∨ cCtx = 11 ∨ cCtx = 12)) ∨
  (pCtx = 10 ∧ cCtx = 13)

theorem validParent_rank {pCtx cCtx : Nat} (h : ValidParent pCtx cCtx) :
    ctxRank cCtx + 1 = ctxRank pCtx ∧ ctxDepth cCtx + 1 = ctxDepth pCtx ∧ cCtx ≤ 13 := by
  rcases h with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩ <;>
    decide

/-- Well-formedness of `(ctx, curEnd, msgStk)` within `[0, topEnd]`. -/
@[expose] def CtxStackWF (topEnd : Nat) : Nat → Nat → List (Nat × Nat) → Prop
  | ctx, curEnd, [] => ctx = 0 ∧ curEnd = topEnd
  | ctx, curEnd, (pCtx, pEnd) :: ms =>
    ValidParent pCtx ctx ∧ curEnd ≤ pEnd ∧ CtxStackWF topEnd pCtx pEnd ms

theorem ctxStackWF_props {topEnd : Nat} :
    ∀ {ctx curEnd : Nat} {ms : List (Nat × Nat)},
      CtxStackWF topEnd ctx curEnd ms →
      ctx ≤ 13 ∧ curEnd ≤ topEnd ∧ ctxRank ctx + ms.length = 4 ∧
      ctxDepth ctx = 100 - ms.length ∧ ms.length ≤ 4
  | ctx, curEnd, [], ⟨h1, h2⟩ => by
    subst h1; subst h2
    exact ⟨by decide, le_rfl, rfl, rfl, by decide⟩
  | ctx, curEnd, (pCtx, pEnd) :: ms, ⟨hp, hle, hwf⟩ => by
    obtain ⟨_, hpTop, hrk, hd_p, hml⟩ := ctxStackWF_props hwf
    obtain ⟨hrk_step, hd_step, hctx13⟩ := validParent_rank hp
    simp only [List.length_cons]
    refine ⟨hctx13, le_trans hle hpTop, by omega, by omega, by omega⟩

/-- Context-specific invariant on `cli` (`curLinkIdx`) and `vt` (`slots 81`). -/
@[expose] def CtxSideInv (ctx cli vt : Nat) (ms : List (Nat × Nat)) : Prop :=
  ((ctx = 6 ∨ ctx = 8 ∨ ctx = 9 ∨ ∃ e, (6, e) ∈ ms) → cli ≤ 4) ∧
  ((ctx = 7 ∨ ctx = 10 ∨ ctx = 11 ∨ ctx = 12 ∨ ctx = 13 ∨ ∃ e, (7, e) ∈ ms) →
    1 ≤ vt ∧ vt ≤ 11)

/-- Armed `(mode, target, nextVarTag)` invariant for `mode ∈ 3..8`. -/
@[expose] def ValidArmed (ctx cli vt mode target nv : Nat) : Prop :=
  (mode = 3 ∧ ValidParent ctx target ∧
    (target = 7 → 1 ≤ nv ∧ nv ≤ 11) ∧
    (target = 11 → v1EncTag vt ≠ 0) ∧
    (target = 12 → v1DecTag vt ≠ 0)) ∨
  (mode = 4 ∧ (target = 4 ∨ target = 5 ∨ target = 7 ∨ target = 8 ∨ target = 11 ∨
    target = 17 ∨ target = 18 ∨ target = 96 ∨ target = 100 ∨ target = 101 ∨
    (cli ≤ 4 ∧ (target = 21 + 12 * cli ∨ target = 27 + 12 * cli)))) ∨
  (mode = 5 ∧ (target = 12 ∨ target = 15 ∨ target = 83)) ∨
  (mode = 6 ∧ target = 103) ∨
  (mode = 7 ∧ (target = 2 ∨ target = 13 ∨ target = 85 ∨ target = 87 ∨
    (target = 89 ∧ 3 ≤ v1MaxBytesTag vt) ∨
    (target = 91 ∧ 4 ≤ v1MaxBytesTag vt) ∨
    (target = 93 ∧ 5 ≤ v1MaxBytesTag vt) ∨
    (cli ≤ 4 ∧ (target = 22 + 12 * cli ∨ target = 24 + 12 * cli ∨
                target = 28 + 12 * cli ∨ target = 30 + 12 * cli)))) ∨
  (mode = 8 ∧ target ≤ 2)

/-- Store validity invariant (implies `fs.toFlat.Valid topEnd` when `listCost fs ≤ topEnd`). -/
@[expose] def SpqrStoreWF (n : Nat) (fs : FlatStore) : Prop :=
  let sl := fs.slots
  sl 1 ≤ 1 ∧ sl 2 + sl 3 ≤ n ∧ sl 4 < 2 ^ 32 ∧ sl 5 < 2 ^ 32 ∧
  sl 6 ≤ 1 ∧ sl 7 < 2 ^ 32 ∧ sl 8 < 2 ^ 32 ∧
  sl 10 ≤ 1 ∧ sl 11 < 2 ^ 32 ∧ sl 12 < 2 ^ 64 ∧ sl 13 + sl 14 ≤ n ∧
  sl 15 < 2 ^ 64 ∧ sl 16 ≤ 1 ∧ sl 17 < 2 ^ 32 ∧ sl 18 < 2 ^ 32 ∧ sl 19 ≤ 4 ∧
  (∀ b, (b = 20 ∨ b = 26 ∨ b = 32 ∨ b = 38 ∨ b = 44 ∨ b = 50 ∨ b = 56 ∨ b = 62) →
    sl b ≤ 1 ∧ sl (b + 1) < 2 ^ 32 ∧ sl (b + 2) + sl (b + 3) ≤ n ∧
    sl (b + 4) + sl (b + 5) ≤ n) ∧
  sl 80 ≤ 1 ∧ sl 81 ≤ 11 ∧
  (sl 81 = 0 → sl 82 = 0 ∧ sl 95 = 0 ∧ sl 99 = 0) ∧
  sl 82 ≤ 1 ∧ sl 83 < 2 ^ 64 ∧
  sl 84 ≤ 1 ∧ sl 85 + sl 86 ≤ n ∧ sl 87 + sl 88 ≤ n ∧
  sl 89 + sl 90 ≤ n ∧ sl 91 + sl 92 ≤ n ∧ sl 93 + sl 94 ≤ n ∧
  (v1MaxBytesTag (sl 81) < 3 → sl 90 = 0) ∧
  (v1MaxBytesTag (sl 81) < 4 → sl 92 = 0) ∧
  (v1MaxBytesTag (sl 81) < 5 → sl 94 = 0) ∧
  sl 95 ≤ 1 ∧ (v1EncTag (sl 81) = 0 → sl 95 = 0) ∧ sl 96 < 2 ^ 32 ∧
  (∀ r ∈ fs.encPtsRev, r.Valid n) ∧ (∀ r ∈ fs.encPolysRev, r.Valid n) ∧
  sl 99 ≤ 1 ∧ (v1DecTag (sl 81) = 0 → sl 99 = 0) ∧
  sl 100 < 2 ^ 32 ∧ sl 101 < 2 ^ 32 ∧
  (∀ r ∈ fs.decPtsRev, r.Valid n) ∧ sl 103 ≤ 1

theorem toFlat_valid_of_storeWF {n : Nat} {fs : FlatStore}
    (hwf : SpqrStoreWF n fs) (hlc : listCost fs ≤ n) :
    fs.toFlat.Valid n := by
  obtain ⟨h1, h23, h4, h5, h6, h7, h8, h10, h11, h12, h13, h15, h16, h17, h18, h19,
    hdirs, h80, h81, h81_0, h82, h83, h84, h85, h87, h89, h91, h93,
    hmb3, hmb4, hmb5, h95, henc0, h96, hepts, hepolys,
    h99, hdec0, h100, h101, hdpts, h103⟩ := hwf
  unfold listCost at hlc
  have hsum_rev : ∀ xs : List SliceRef, (xs.reverse.map SliceRef.len).sum =
      (xs.map SliceRef.len).sum := by
    intro xs
    rw [List.map_reverse, List.sum_reverse]
  refine ⟨⟨h1, h23, h4, h5, h6, h7, h8⟩,
    ⟨h10, h11, h12, h13, h15, h16, ⟨h17, h18⟩, h19,
      ⟨hdirs 20 (by omega), hdirs 26 (by omega)⟩,
      ⟨hdirs 32 (by omega), hdirs 38 (by omega)⟩,
      ⟨hdirs 44 (by omega), hdirs 50 (by omega)⟩,
      ⟨hdirs 56 (by omega), hdirs 62 (by omega)⟩⟩,
    ⟨h80, h81, h81_0, h82, h83, h84, h85, h87, h89, h91, h93, hmb3, hmb4, hmb5,
      h95, henc0, h96,
      fun s hs => hepts s (List.mem_reverse.mp hs),
      fun s hs => hepolys s (List.mem_reverse.mp hs),
      h99, hdec0, h100, h101,
      fun s hs => hdpts s (List.mem_reverse.mp hs),
      h103, ?_, ?_⟩⟩
  · simp only [FlatStore.toFlat, slotsToFlat, List.length_reverse]
    omega
  · simp only [FlatStore.toFlat, slotsToFlat, hsum_rev]
    omega

/-- Full invariant of `SpqrMState` during `spqrMRunAux`. -/
structure SpqrMInv (topEnd : Nat) (s : SpqrMState) : Prop where
  pos_le  : s.pos ≤ s.curEnd ∧ s.curEnd ≤ topEnd
  stk_wf  : s.msgDepth = s.msgStk.length ∧ (s.err = 0 → CtxStackWF topEnd s.ctx s.curEnd s.msgStk)
  side_wf : s.err = 0 → CtxSideInv s.ctx s.curLinkIdx (s.slots 81) s.msgStk
  grp_wf  : s.grpDepth = s.grpStk.length ∧ s.msgDepth + s.grpDepth ≤ 100 ∧
            ∀ g ∈ s.grpStk, g < 2 ^ 32
  mode_wf : s.mode ≤ 8 ∧ (s.err = 0 → 3 ≤ s.mode →
    s.grpDepth = 0 ∧ ValidArmed s.ctx s.curLinkIdx (s.slots 81) s.mode s.target s.nextVarTag)
  shf_wf  : ∃ vi, vi ≤ 9 ∧ s.shift = vi * 7 ∧ (vi = 0 → s.acc = 0)
  acc_lt  : s.acc < 2 ^ 64
  err_wf  : s.err ≤ 1 ∧ (s.err ≠ 0 →
    s.pos = topEnd ∧ s.curEnd = topEnd ∧ s.msgDepth = 0 ∧ s.msgStk = [] ∧
    s.mode = 0 ∧ s.shift = 0)
  store_wf : SpqrStoreWF topEnd (storeOf s)
  cost_le  : listCost (storeOf s) ≤ s.pos

private theorem bv64_or_chunk {acc b vi : Nat} (hacc : acc < 2 ^ 64) (hvi : vi < 9) :
    (BitVec.ofNat 64 acc |||
      (((BitVec.ofNat 8 b &&& 0x7f#8).zeroExtend 64) <<< (vi * 7))) =
      BitVec.ofNat 64 (acc ||| ((b &&& 127) <<< (vi * 7))) ∧
    acc ||| ((b &&& 127) <<< (vi * 7)) < 2 ^ 64 := by
  have hb7 : (b &&& 127) ≤ 127 := Nat.and_le_right
  have hsh_lt : (b &&& 127) <<< (vi * 7) < 2 ^ 64 := by
    rw [Nat.shiftLeft_eq]
    have hp : 2 ^ (vi * 7) ≤ 2 ^ 56 := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc (b &&& 127) * 2 ^ (vi * 7) ≤ 127 * 2 ^ 56 := Nat.mul_le_mul hb7 hp
      _ < 2 ^ 64 := by norm_num
  have hor_lt : acc ||| ((b &&& 127) <<< (vi * 7)) < 2 ^ 64 := Nat.or_lt_two_pow hacc hsh_lt
  refine ⟨?_, hor_lt⟩
  apply BitVec.eq_of_toNat_eq
  have h127 : (0x7f#8 : BitVec 8) = 127#8 := rfl
  rw [h127, BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hacc,
    BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  have hmod8 : (b % 2 ^ 8) &&& 127 = b &&& 127 := by
    rw [show (127 : Nat) = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.and_two_pow_sub_one_eq_mod, ← Nat.mod_mod_of_dvd b (show 2 ^ 7 ∣ 2 ^ 8 by decide)]
  change (acc ||| ((((b % 256) &&& 127) % 2 ^ 64) <<< (vi * 7)) % 2 ^ 64) =
    (acc ||| ((b &&& 127) <<< (vi * 7))) % 2 ^ 64
  rw [show (256 : Nat) = 2 ^ 8 from rfl, hmod8,
    Nat.mod_eq_of_lt (by omega : b &&& 127 < 2 ^ 64),
    Nat.mod_eq_of_lt hsh_lt, Nat.mod_eq_of_lt hor_lt]

private theorem bv64_or_tenth {acc b : Nat} (hacc : acc < 2 ^ 64) (hb : b ≤ 1) :
    (BitVec.ofNat 64 acc |||
      (((BitVec.ofNat 8 b &&& 0x7f#8).zeroExtend 64) <<< 63)) =
      BitVec.ofNat 64 (acc ||| (b <<< 63)) ∧
    acc ||| (b <<< 63) < 2 ^ 64 := by
  have hsh_lt : b <<< 63 < 2 ^ 64 := by
    rw [Nat.shiftLeft_eq]
    calc b * 2 ^ 63 ≤ 1 * 2 ^ 63 := Nat.mul_le_mul_right _ hb
      _ < 2 ^ 64 := by norm_num
  have hor_lt : acc ||| (b <<< 63) < 2 ^ 64 := Nat.or_lt_two_pow hacc hsh_lt
  refine ⟨?_, hor_lt⟩
  apply BitVec.eq_of_toNat_eq
  have h127 : (0x7f#8 : BitVec 8) = 127#8 := rfl
  rw [h127, BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hacc,
    BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  have hbm : (b % 256) &&& 127 = b := by
    rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;> decide
  change (acc ||| ((((b % 256) &&& 127) % 2 ^ 64) <<< 63) % 2 ^ 64) =
    (acc ||| (b <<< 63)) % 2 ^ 64
  rw [hbm, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), Nat.mod_eq_of_lt hsh_lt,
    Nat.mod_eq_of_lt hor_lt]

private theorem decodeVarintAux_step {vi acc : Nat} (hvi : vi ≤ 9) (hacc : acc < 2 ^ 64)
    (b8 : BitVec 8) (tl : Bytes) :
    (decodeVarintAux (10 - vi) vi (BitVec.ofNat 64 acc) (b8 :: tl)).toOption =
      if b8.toNat < 128 then
        if vi = 9 ∧ 1 < b8.toNat then none
        else some (BitVec.ofNat 64 (acc ||| (b8.toNat <<< (vi * 7))), tl)
      else
        if vi = 9 then none
        else (decodeVarintAux (10 - (vi + 1)) (vi + 1)
          (BitVec.ofNat 64 (acc ||| ((b8.toNat &&& 127) <<< (vi * 7)))) tl).toOption := by
  have hb8_eq : BitVec.ofNat 8 b8.toNat = b8 := by simp
  by_cases h9 : vi = 9
  · subst h9
    have h10 : 10 - 9 = 1 := rfl
    rw [h10]
    dsimp only [decodeVarintAux]
    simp only [beq_self_eq_true, ↓reduceIte, true_and, show 9 * 7 = 63 by decide]
    have hge2 : (b8 ≥ 0x02#8) ↔ 1 < b8.toNat := by
      simp only [ge_iff_le, BitVec.le_def]; change 2 ≤ b8.toNat ↔ 1 < b8.toNat; omega
    by_cases hb128 : b8.toNat < 128
    · simp only [hb128, ↓reduceIte]
      by_cases hb1 : 1 < b8.toNat
      · rw [ite_eq_left (hge2.mpr hb1), ite_eq_left hb1]; rfl
      · rw [ite_eq_right (mt hge2.mp hb1), ite_eq_right hb1]
        obtain ⟨heq, _⟩ := bv64_or_tenth hacc (by omega : b8.toNat ≤ 1)
        rw [hb8_eq] at heq
        rw [heq]; rfl
    · simp only [hb128, ↓reduceIte]
      have hb1 : 1 < b8.toNat := by omega
      rw [ite_eq_left (hge2.mpr hb1)]; rfl
  · have hvi_lt9 : vi < 9 := by omega
    obtain ⟨f, hf⟩ : ∃ f, 10 - vi = f + 1 := ⟨9 - vi, by omega⟩
    have hf_eq : f = 10 - (vi + 1) := by omega
    have hbeq9 : (vi == 9) = false := beq_false_of_ne h9
    rw [hf]
    dsimp only [decodeVarintAux]
    simp only [hbeq9, Bool.false_eq_true, ↓reduceIte, h9, false_and]
    obtain ⟨heq, _⟩ := bv64_or_chunk (b := b8.toNat) hacc hvi_lt9
    rw [hb8_eq] at heq
    rw [heq]
    have hlt80 : (b8 < 0x80#8) ↔ b8.toNat < 128 := by
      simp only [BitVec.lt_def]; rfl
    by_cases hb128 : b8.toNat < 128
    · rw [ite_eq_left (hlt80.mpr hb128), ite_eq_left hb128]
      have h7f : b8.toNat &&& 127 = b8.toNat := by
        rw [show (127 : Nat) = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
          Nat.mod_eq_of_lt hb128]
      rw [h7f]; rfl
    · rw [ite_eq_right (mt hlt80.mp hb128), ite_eq_right hb128, hf_eq]

@[simp] private theorem setSlot_apply (sl : Nat → Nat) (k v i : Nat) :
    setSlot sl k v i = if i = k then v else sl i := by
  by_cases h : i = k
  · subst h; rw [ite_eq_left rfl]; exact Function.update_self i v sl
  · rw [ite_eq_right h]; exact Function.update_of_ne h v sl

private theorem dirs_unchanged_of_out {n : Nat} {sl1 sl2 : Nat → Nat}
    (hdirs : ∀ b, (b = 20 ∨ b = 26 ∨ b = 32 ∨ b = 38 ∨ b = 44 ∨ b = 50 ∨ b = 56 ∨ b = 62) →
      sl1 b ≤ 1 ∧ sl1 (b + 1) < 2 ^ 32 ∧ sl1 (b + 2) + sl1 (b + 3) ≤ n ∧
      sl1 (b + 4) + sl1 (b + 5) ≤ n)
    (heq : ∀ k, 20 ≤ k → k ≤ 67 → sl2 k = sl1 k) :
    ∀ b, (b = 20 ∨ b = 26 ∨ b = 32 ∨ b = 38 ∨ b = 44 ∨ b = 50 ∨ b = 56 ∨ b = 62) →
      sl2 b ≤ 1 ∧ sl2 (b + 1) < 2 ^ 32 ∧ sl2 (b + 2) + sl2 (b + 3) ≤ n ∧
      sl2 (b + 4) + sl2 (b + 5) ≤ n := fun b hb => by
  rw [heq b (by omega) (by omega), heq (b + 1) (by omega) (by omega),
    heq (b + 2) (by omega) (by omega), heq (b + 3) (by omega) (by omega),
    heq (b + 4) (by omega) (by omega), heq (b + 5) (by omega) (by omega)]
  exact hdirs b hb

private theorem spqrStoreWF_upd_dirs {n : Nat} {fs : FlatStore} {sl2 : Nat → Nat}
    (hwf : SpqrStoreWF n fs)
    (heq : ∀ k, (k ≤ 18 ∨ 80 ≤ k) → sl2 k = fs.slots k)
    (h19' : sl2 19 ≤ 4)
    (hdirs' : ∀ b, (b = 20 ∨ b = 26 ∨ b = 32 ∨ b = 38 ∨ b = 44 ∨ b = 50 ∨ b = 56 ∨ b = 62) →
      sl2 b ≤ 1 ∧ sl2 (b + 1) < 2 ^ 32 ∧ sl2 (b + 2) + sl2 (b + 3) ≤ n ∧
      sl2 (b + 4) + sl2 (b + 5) ≤ n) :
    SpqrStoreWF n { fs with slots := sl2 } := by
  have ⟨h1, h23, h4, h5, h6, h7, h8, h10, h11, h12, h13, h15, h16, h17, h18, _,
    _, h80, h81, h81_0, h82, h83, h84, h85, h87, h89, h91, h93,
    hmb3, hmb4, hmb5, h95, henc0, h96, hepts, hepolys, h99, hdec0, h100, h101, hdpts, h103⟩ := hwf
  unfold SpqrStoreWF; dsimp only
  simp (discharger := decide) only [heq]
  exact ⟨h1, h23, h4, h5, h6, h7, h8, h10, h11, h12, h13, h15, h16, h17, h18, h19',
    hdirs', h80, h81, h81_0, h82, h83, h84, h85, h87, h89, h91, h93,
    hmb3, hmb4, hmb5, h95, henc0, h96, hepts, hepolys, h99, hdec0, h100, h101, hdpts, h103⟩

private theorem spqrStoreWF_congr {n : Nat} {fs1 fs2 : FlatStore}
    (hsl : ∀ k, (k ≤ 67 ∨ 80 ≤ k) → fs1.slots k = fs2.slots k)
    (hep : fs1.encPtsRev = fs2.encPtsRev)
    (hepy : fs1.encPolysRev = fs2.encPolysRev)
    (hdp : fs1.decPtsRev = fs2.decPtsRev)
    (hwf : SpqrStoreWF n fs1) : SpqrStoreWF n fs2 := by
  have h1 := spqrStoreWF_upd_dirs (sl2 := fs2.slots) hwf
    (fun k hk => (hsl k (by omega)).symm)
    (by rw [← hsl 19 (by omega)]; exact hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (dirs_unchanged_of_out hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (fun k h1 h2 => (hsl k (Or.inl h2)).symm))
  cases fs1; cases fs2; dsimp only at hep hepy hdp h1 ⊢; subst hep hepy hdp; exact h1

private theorem enterSubStore_nv_irrel {nextCtx nv1 nv2 cli : Nat} {fs : FlatStore}
    (h : nextCtx = 7 → nv1 = nv2) :
    enterSubStore nextCtx nv1 cli fs = enterSubStore nextCtx nv2 cli fs := by
  unfold enterSubStore; by_cases h7 : nextCtx = 7
  · rw [h h7]
  · simp [h7]

private theorem spqrStoreWF_reset_v1 {n nv : Nat} {fs : FlatStore}
    (hwf : SpqrStoreWF n fs) (hnv1 : 1 ≤ nv) (hnv11 : nv ≤ 11) :
    SpqrStoreWF n { slots := setSlot (clearRange fs.slots 82 22) 81 nv,
                    encPtsRev := [], encPolysRev := [], decPtsRev := [] } := by
  have ⟨h1, h23, h4, h5, h6, h7, h8, h10, h11, h12, h13, h15, h16, h17, h18, h19, hdirs, h80, _⟩ := hwf
  set sl1 := setSlot (clearRange fs.slots 82 22) 81 nv
  have hlo : ∀ k, k ≤ 80 → sl1 k = fs.slots k := fun k hk => by
    simp only [sl1, setSlot_apply, clearRange, ite_eq_right (by omega : k ≠ 81),
      ite_eq_right (by omega : ¬ (82 ≤ k ∧ k < 82 + 22))]
  have hhi : ∀ k, 82 ≤ k → k ≤ 103 → sl1 k = 0 := fun k h1 h2 => by
    simp only [sl1, setSlot_apply, clearRange, ite_eq_right (by omega : k ≠ 81),
      ite_eq_left (by omega : 82 ≤ k ∧ k < 82 + 22)]
  unfold SpqrStoreWF; dsimp only
  simp (discharger := decide) only [hlo, hhi, show sl1 81 = nv by simp [sl1]]
  refine ⟨h1, h23, h4, h5, h6, h7, h8, h10, h11, h12, h13, h15, h16, h17, h18, h19,
    dirs_unchanged_of_out hdirs (fun k _ hk2 => hlo k (by omega)), h80, hnv11, fun _ => by omega,
    by decide, by norm_num, by decide, by omega, by omega, by omega, by omega, by omega,
    fun _ => trivial, fun _ => trivial, fun _ => trivial, by decide, fun _ => trivial, by norm_num,
    fun _ h => by simp at h, fun _ h => by simp at h,
    by decide, fun _ => trivial, by norm_num, by norm_num, fun _ h => by simp at h, by decide⟩

local macro "close_wf" : tactic => `(tactic| (
  unfold SpqrStoreWF; dsimp only
  repeat' apply And.intro
  all_goals first
    | assumption
    | exact dirs_unchanged_of_out ‹_› (fun k _ _ => by simp only [setSlot_apply]; split_ifs <;> omega)
    | (simp only [setSlot_apply]; split_ifs <;> first | assumption | omega | (intro _; omega) | (intro h; exact absurd h ‹_›))
    | (intro h; simp only [setSlot_apply] at h ⊢; split_ifs at h ⊢ <;> first | assumption | omega | exact absurd h ‹_›)))

private theorem enterSubStore_wf {topEnd p2 ctx curEnd cli nextCtx nv : Nat}
    {ms : List (Nat × Nat)} {fs : FlatStore}
    (hwf : SpqrStoreWF topEnd fs) (hlc : listCost fs ≤ p2)
    (hside : CtxSideInv ctx cli (fs.slots 81) ms)
    (harm : ValidParent ctx nextCtx ∧
      (nextCtx = 7 → 1 ≤ nv ∧ nv ≤ 11) ∧
      (nextCtx = 11 → v1EncTag (fs.slots 81) ≠ 0) ∧
      (nextCtx = 12 → v1DecTag (fs.slots 81) ≠ 0)) :
    let (cli1, fs1) := enterSubStore nextCtx nv cli fs
    SpqrStoreWF topEnd fs1 ∧ listCost fs1 ≤ p2 ∧
    CtxSideInv nextCtx cli1 (fs1.slots 81) ((ctx, curEnd) :: ms) := by
  obtain ⟨hp, hnv7, henc11, hdec12⟩ := harm
  have ⟨h1, h23, h4, h5, h6, h7, h8, h10, h11, h12, h13, h15, h16, h17, h18, h19,
    hdirs, h80, h81, h81_0, h82, h83, h84, h85, h87, h89, h91, h93,
    hmb3, hmb4, hmb5, h95, henc0, h96, hepts, hepolys, h99, hdec0, h100, h101, hdpts, h103⟩ := hwf
  have hside_push_non67 : ∀ (c' : Nat) (sl' : Nat → Nat),
      c' ≠ 6 → c' ≠ 7 → c' ≠ 8 → c' ≠ 9 →
      (c' = 10 ∨ c' = 11 ∨ c' = 12 → ctx = 7) → (c' = 13 → ctx = 10) →
      sl' 81 = fs.slots 81 → CtxSideInv c' cli (sl' 81) ((ctx, curEnd) :: ms) := by
    intro c' sl' hc6 hc7 hc8 hc9 hc10 hc13 hsl81; rw [hsl81]
    refine ⟨fun h => hside.1 ?_, fun h => hside.2 ?_⟩
    · rcases h with rfl | rfl | rfl | ⟨e, he⟩
      · exact absurd rfl hc6
      · exact absurd rfl hc8
      · exact absurd rfl hc9
      · simp only [List.mem_cons, Prod.mk.injEq] at he
        rcases he with ⟨rfl, _⟩ | hm
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr ⟨e, hm⟩))
    · rcases h with rfl | rfl | rfl | rfl | rfl | ⟨e, he⟩
      · exact absurd rfl hc7
      · exact Or.inl (hc10 (Or.inl rfl))
      · exact Or.inl (hc10 (Or.inr (Or.inl rfl)))
      · exact Or.inl (hc10 (Or.inr (Or.inr rfl)))
      · exact Or.inr (Or.inl (hc13 rfl))
      · simp only [List.mem_cons, Prod.mk.injEq] at he
        rcases he with ⟨rfl, _⟩ | hm
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e, hm⟩))))
  have hside_v1_pass : ∀ c' (hc : c' ≠ 7 ∧ c' ≠ 10 ∧ c' ≠ 11 ∧ c' ≠ 12 ∧ c' ≠ 13)
      (hctx_ne : ctx ≠ 7),
      (c' = 7 ∨ c' = 10 ∨ c' = 11 ∨ c' = 12 ∨ c' = 13 ∨ ∃ e, (7, e) ∈ (ctx, curEnd) :: ms) →
      1 ≤ fs.slots 81 ∧ fs.slots 81 ≤ 11 := fun c' hc hne h => hside.2 (by
    rcases h with rfl | rfl | rfl | rfl | rfl | ⟨e, he⟩ <;> try omega
    simp only [List.mem_cons, Prod.mk.injEq] at he
    rcases he with ⟨rfl, _⟩ | hm
    · exact absurd rfl hne
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e, hm⟩)))))
  rcases hp with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩
  · dsimp only [enterSubStore]; simp +decide only [↓reduceIte]
    refine ⟨by close_wf, hlc, hside_push_non67 1 _ (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by simp)⟩
  · dsimp only [enterSubStore]; simp +decide only [↓reduceIte]
    refine ⟨by close_wf, hlc, hside_push_non67 2 _ (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by simp)⟩
  · dsimp only [enterSubStore]; simp +decide only [↓reduceIte]
    refine ⟨by close_wf, hlc, hside_push_non67 3 _ (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by simp)⟩
  · dsimp only [enterSubStore]; simp +decide only [↓reduceIte]
    refine ⟨by close_wf, hlc, hside_push_non67 4 _ (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by simp)⟩
  · dsimp only [enterSubStore]; simp +decide only [↓reduceIte]
    refine ⟨by close_wf, hlc, hside_push_non67 5 _ (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by simp)⟩
  · dsimp only [enterSubStore]; simp +decide only [↓reduceIte]
    set cnt := fs.slots 19; set idx := if cnt < 4 then cnt else 4; set cnt' := if cnt < 4 then cnt + 1 else 4
    have hidx4 : idx ≤ 4 := by dsimp [idx]; split_ifs <;> omega
    have hcnt4 : cnt' ≤ 4 := by dsimp [cnt']; split_ifs <;> omega
    set sl1 := clearRange (setSlot fs.slots 19 cnt') (20 + 12 * idx) 12
    have h81_eq : sl1 81 = fs.slots 81 := by
      simp only [sl1, clearRange, setSlot_apply,
        ite_eq_right (by omega : ¬ (20 + 12 * idx ≤ 81 ∧ 81 < 20 + 12 * idx + 12)),
        ite_eq_right (by decide : (81 : Nat) ≠ 19)]
    refine ⟨spqrStoreWF_upd_dirs hwf
      (fun k hk => by
        simp only [sl1, clearRange, setSlot_apply,
          ite_eq_right (by omega : ¬ (20 + 12 * idx ≤ k ∧ k < 20 + 12 * idx + 12)),
          ite_eq_right (by omega : k ≠ 19)])
      (by
        simp only [sl1, clearRange, setSlot_apply,
          ite_eq_right (by omega : ¬ (20 + 12 * idx ≤ 19 ∧ 19 < 20 + 12 * idx + 12))]; exact hcnt4)
      (fun b hb => by
        by_cases hbin : 20 + 12 * idx ≤ b ∧ b < 20 + 12 * idx + 12
        · have hz : ∀ j ≤ 5, sl1 (b + j) = 0 := fun j hj => by simp only [sl1, clearRange]; exact ite_eq_left (by omega)
          rw [show sl1 b = sl1 (b + 0) by simp, hz 0 (by decide), hz 1 (by decide), hz 2 (by decide),
            hz 3 (by decide), hz 4 (by decide), hz 5 (by decide)]; exact ⟨by decide, by norm_num, by omega, by omega⟩
        · have ho : ∀ j ≤ 5, sl1 (b + j) = fs.slots (b + j) := fun j hj => by
            simp only [sl1, clearRange, setSlot_apply,
              ite_eq_right (by omega : ¬ (20 + 12 * idx ≤ b + j ∧ b + j < 20 + 12 * idx + 12)),
              ite_eq_right (by omega : b + j ≠ 19)]
          rw [show sl1 b = sl1 (b + 0) by simp, ho 0 (by decide), ho 1 (by decide), ho 2 (by decide),
            ho 3 (by decide), ho 4 (by decide), ho 5 (by decide)]; exact hdirs b hb),
      hlc, ⟨fun _ => hidx4, fun h => h81_eq ▸ hside_v1_pass 6 (by decide) (by decide) h⟩⟩
  · obtain ⟨hnv1, hnv11⟩ := hnv7 rfl
    dsimp only [enterSubStore]; simp +decide only [↓reduceIte]
    have hcli_side : (7 = 6 ∨ 7 = 8 ∨ 7 = 9 ∨ ∃ e, (6, e) ∈ (3, curEnd) :: ms) → cli ≤ 4 := fun h => hside.1 (by
      rcases h with h | h | h | ⟨e, he⟩ <;> try omega
      simp only [List.mem_cons, Prod.mk.injEq] at he
      rcases he with ⟨h, _⟩ | hm
      · omega
      · exact Or.inr (Or.inr (Or.inr ⟨e, hm⟩)))
    by_cases hsame : fs.slots 81 = nv
    · simp only [hsame, ↓reduceIte]; exact ⟨hwf, hlc, ⟨hcli_side, fun _ => ⟨hnv1, hnv11⟩⟩⟩
    · simp only [hsame, ↓reduceIte]
      exact ⟨spqrStoreWF_reset_v1 hwf hnv1 hnv11, by simp [listCost],
        ⟨hcli_side, fun _ => by simp [setSlot_apply]; exact ⟨hnv1, hnv11⟩⟩⟩
  · have hcli4 : cli ≤ 4 := hside.1 (Or.inl rfl)
    dsimp only [enterSubStore]; simp +decide only [↓reduceIte]
    have h81_eq : setSlot fs.slots (20 + 12 * cli) 1 81 = fs.slots 81 := by simp only [setSlot_apply]; exact ite_eq_right (by omega)
    refine ⟨?_, hlc, ⟨fun _ => hcli4, fun h => h81_eq ▸ hside_v1_pass 8 (by decide) (by decide) h⟩⟩
    by_cases hc4 : cli = 4
    · subst hc4; exact spqrStoreWF_congr (fs1 := fs) (fun k hk => by dsimp only; rw [setSlot_apply, ite_eq_right (by omega)]) rfl rfl rfl hwf
    · exact spqrStoreWF_upd_dirs hwf (fun k hk => by simp only [setSlot_apply]; exact ite_eq_right (by omega))
        (by simp only [setSlot_apply, ite_eq_right (by omega : (19 : Nat) ≠ 20 + 12 * cli)]; exact h19)
        (fun b hb => by
          obtain ⟨hb0, hb1, hb2, hb4⟩ := hdirs b hb
          simp (discharger := omega) only [setSlot_apply, ite_eq_right]
          split_ifs <;> exact ⟨by omega, hb1, hb2, hb4⟩)
  · have hcli4 : cli ≤ 4 := hside.1 (Or.inl rfl)
    dsimp only [enterSubStore]; simp +decide only [↓reduceIte]
    have h81_eq : setSlot fs.slots (26 + 12 * cli) 1 81 = fs.slots 81 := by simp only [setSlot_apply]; exact ite_eq_right (by omega)
    refine ⟨?_, hlc, ⟨fun _ => hcli4, fun h => h81_eq ▸ hside_v1_pass 9 (by decide) (by decide) h⟩⟩
    by_cases hc4 : cli = 4
    · subst hc4; exact spqrStoreWF_congr (fs1 := fs) (fun k hk => by dsimp only; rw [setSlot_apply, ite_eq_right (by omega)]) rfl rfl rfl hwf
    · exact spqrStoreWF_upd_dirs hwf (fun k hk => by simp only [setSlot_apply]; exact ite_eq_right (by omega))
        (by simp only [setSlot_apply, ite_eq_right (by omega : (19 : Nat) ≠ 26 + 12 * cli)]; exact h19)
        (fun b hb => by
          obtain ⟨hb0, hb1, hb2, hb4⟩ := hdirs b hb
          simp (discharger := omega) only [setSlot_apply, ite_eq_right]
          split_ifs <;> exact ⟨by omega, hb1, hb2, hb4⟩)
  · obtain ⟨hvt1, _⟩ := hside.2 (Or.inl rfl)
    dsimp only [enterSubStore]; simp +decide only [↓reduceIte]
    refine ⟨by close_wf, hlc, hside_push_non67 10 _ (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) (by omega) (by simp)⟩
  · obtain ⟨hvt1, _⟩ := hside.2 (Or.inl rfl); have henc_ne := henc11 rfl
    dsimp only [enterSubStore]; simp +decide only [↓reduceIte]
    refine ⟨by close_wf, hlc, hside_push_non67 11 _ (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) (by omega) (by simp)⟩
  · obtain ⟨hvt1, _⟩ := hside.2 (Or.inl rfl); have hdec_ne := hdec12 rfl
    dsimp only [enterSubStore]; simp +decide only [↓reduceIte]
    refine ⟨by close_wf, hlc, hside_push_non67 12 _ (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) (by omega) (by simp)⟩
  · dsimp only [enterSubStore]; simp +decide only [↓reduceIte]
    refine ⟨by close_wf, hlc, hside_push_non67 13 _ (by decide) (by decide) (by decide) (by decide) (by omega) (fun _ => rfl) (by simp)⟩

private theorem applyScalarStore_wf {topEnd ctx cli mode target nv val : Nat} {fs : FlatStore}
    (hwf : SpqrStoreWF topEnd fs) (hval64 : val < 2 ^ 64)
    (hm : mode = 4 ∨ mode = 5 ∨ mode = 6)
    (harm : ValidArmed ctx cli (fs.slots 81) mode target nv) :
    SpqrStoreWF topEnd (applyScalarStore mode target val fs) ∧
    (applyScalarStore mode target val fs).slots 81 = fs.slots 81 ∧
    listCost (applyScalarStore mode target val fs) = listCost fs := by
  have ⟨h1, h23, h4, h5, h6, h7, h8, h10, h11, h12, h13, h15, h16, h17, h18, h19,
    hdirs, h80, h81, h81_0, h82, h83, h84, h85, h87, h89, h91, h93,
    hmb3, hmb4, hmb5, h95, henc0, h96, hepts, hepolys, h99, hdec0, h100, h101, hdpts, h103⟩ := hwf
  have hv32 : val % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
  have hbool : (if val = 0 then 0 else 1) ≤ 1 := by split_ifs <;> decide
  rcases harm with ⟨rfl, _⟩ | ⟨rfl, ht4⟩ | ⟨rfl, ht5⟩ | ⟨rfl, rfl⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · omega
  · unfold applyScalarStore; simp only [↓reduceIte]
    rcases ht4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨hcli4, htdir⟩
    · refine ⟨by close_wf, by simp, rfl⟩
    · refine ⟨by close_wf, by simp, rfl⟩
    · refine ⟨by close_wf, by simp, rfl⟩
    · refine ⟨by close_wf, by simp, rfl⟩
    · refine ⟨by close_wf, by simp, rfl⟩
    · refine ⟨by close_wf, by simp, rfl⟩
    · refine ⟨by close_wf, by simp, rfl⟩
    · refine ⟨by close_wf, by simp, rfl⟩
    · refine ⟨by close_wf, by simp, rfl⟩
    · refine ⟨by close_wf, by simp, rfl⟩
    · have hb_t : 20 ≤ target ∧ target ≤ 75 := by rcases htdir with rfl | rfl <;> omega
      refine ⟨?_, by simp only [setSlot_apply]; exact ite_eq_right (by omega), rfl⟩
      by_cases hc4 : cli = 4
      · subst hc4; have hb68 : 68 ≤ target := by rcases htdir with rfl | rfl <;> omega
        exact spqrStoreWF_congr (fs1 := fs) (fun k hk => by dsimp only; rw [setSlot_apply, ite_eq_right (by omega)]) rfl rfl rfl hwf
      · have hmod : target % 6 = 3 := by rcases htdir with rfl | rfl <;> omega
        exact spqrStoreWF_upd_dirs hwf (fun k hk => by simp only [setSlot_apply]; exact ite_eq_right (by omega))
          (by simp only [setSlot_apply, ite_eq_right (by omega : (19 : Nat) ≠ target)]; exact h19)
          (fun b hb => by
            obtain ⟨hb0, hb1, hb2, hb4⟩ := hdirs b hb
            have hbmod : b % 6 = 2 := by omega
            simp only [setSlot_apply, ite_eq_right (by omega : b ≠ target),
              ite_eq_right (by omega : b + 2 ≠ target), ite_eq_right (by omega : b + 3 ≠ target),
              ite_eq_right (by omega : b + 4 ≠ target), ite_eq_right (by omega : b + 5 ≠ target)]
            split_ifs <;> exact ⟨hb0, by assumption, hb2, hb4⟩)
  · dsimp only [applyScalarStore]; simp +decide only [↓reduceIte]
    rcases ht5 with rfl | rfl | rfl <;> exact ⟨by close_wf, by simp, rfl⟩
  · dsimp only [applyScalarStore]; simp +decide only [↓reduceIte]
    exact ⟨by close_wf, by simp, rfl⟩
  · omega
  · omega

private theorem applyBytesStore_wf {topEnd ctx cli target nv p2 val : Nat} {fs : FlatStore}
    (hwf : SpqrStoreWF topEnd fs) (hbnd : p2 + val ≤ topEnd)
    (harm : ValidArmed ctx cli (fs.slots 81) 7 target nv) :
    SpqrStoreWF topEnd (applyBytesStore target p2 val fs) ∧
    (applyBytesStore target p2 val fs).slots 81 = fs.slots 81 ∧
    listCost (applyBytesStore target p2 val fs) = listCost fs := by
  have ⟨h1, h23, h4, h5, h6, h7, h8, h10, h11, h12, h13, h15, h16, h17, h18, h19,
    hdirs, h80, h81, h81_0, h82, h83, h84, h85, h87, h89, h91, h93,
    hmb3, hmb4, hmb5, h95, henc0, h96, hepts, hepolys, h99, hdec0, h100, h101, hdpts, h103⟩ := hwf
  rcases harm with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hbytes⟩ | ⟨h, _⟩
  · omega
  · omega
  · omega
  · omega
  · dsimp only [applyBytesStore]
    rcases hbytes with rfl | rfl | rfl | rfl | ⟨rfl, hmb⟩ | ⟨rfl, hmb⟩ | ⟨rfl, hmb⟩ | ⟨hcli4, htdir⟩
    · exact ⟨by close_wf, by simp, rfl⟩
    · exact ⟨by close_wf, by simp, rfl⟩
    · exact ⟨by close_wf, by simp, rfl⟩
    · exact ⟨by close_wf, by simp, rfl⟩
    · exact ⟨by close_wf, by simp, rfl⟩
    · exact ⟨by close_wf, by simp, rfl⟩
    · exact ⟨by close_wf, by simp, rfl⟩
    · have ht_rng : 22 ≤ target ∧ target + 1 ≤ 79 := by rcases htdir with rfl | rfl | rfl | rfl <;> omega
      refine ⟨?_, by simp only [setSlot_apply]; rw [ite_eq_right (by omega), ite_eq_right (by omega)], rfl⟩
      by_cases hc4 : cli = 4
      · subst hc4; have ht68 : 70 ≤ target := by rcases htdir with rfl | rfl | rfl | rfl <;> omega
        exact spqrStoreWF_congr (fs1 := fs) (fun k hk => by dsimp only; rw [setSlot_apply, ite_eq_right (by omega), setSlot_apply, ite_eq_right (by omega)]) rfl rfl rfl hwf
      · exact spqrStoreWF_upd_dirs hwf
          (fun k hk => by simp only [setSlot_apply]; rw [ite_eq_right (by omega), ite_eq_right (by omega)])
          (by simp only [setSlot_apply, ite_eq_right (by omega : (19 : Nat) ≠ target), ite_eq_right (by omega : (19 : Nat) ≠ target + 1)]; exact h19)
          (fun b hb => by
            obtain ⟨hb0, hb1, hb2, hb4⟩ := hdirs b hb
            have hb6 : b % 6 = 2 := by
              rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            have hmod : target % 6 = 4 ∨ target % 6 = 0 := by
              rcases htdir with rfl | rfl | rfl | rfl <;> omega
            rcases hmod with hm4 | hm0
            · by_cases h : b + 2 = target <;>
              · simp (discharger := omega) only [setSlot_apply, h, ↓reduceIte, ite_eq_right, ite_eq_left]
                first | exact ⟨hb0, hb1, hbnd, hb4⟩ | exact ⟨hb0, hb1, hb2, hb4⟩
            · by_cases h : b + 4 = target <;>
              · simp (discharger := omega) only [setSlot_apply, h, ↓reduceIte, ite_eq_right, ite_eq_left]
                first | exact ⟨hb0, hb1, hb2, hbnd⟩ | exact ⟨hb0, hb1, hb2, hb4⟩)
  · omega

private theorem applyRepBytesStore_wf {topEnd target p2 val : Nat} {fs : FlatStore}
    (hwf : SpqrStoreWF topEnd fs) (hbnd : p2 + val ≤ topEnd) :
    SpqrStoreWF topEnd (applyRepBytesStore target p2 val fs) ∧
    (applyRepBytesStore target p2 val fs).slots 81 = fs.slots 81 ∧
    listCost (applyRepBytesStore target p2 val fs) = listCost fs + 1 + val := by
  obtain ⟨h1, h23, h4, h5, h6, h7, h8, h10, h11, h12, h13, h15, h16, h17, h18, h19,
    hdirs, h80, h81, h81_0, h82, h83, h84, h85, h87, h89, h91, h93,
    hmb3, hmb4, hmb5, h95, henc0, h96, hepts, hepolys, h99, hdec0, h100, h101, hdpts, h103⟩ := hwf
  unfold applyRepBytesStore
  split_ifs <;>
  · refine ⟨⟨h1, h23, h4, h5, h6, h7, h8, h10, h11, h12, h13, h15, h16, h17, h18, h19,
      hdirs, h80, h81, h81_0, h82, h83, h84, h85, h87, h89, h91, h93,
      hmb3, hmb4, hmb5, h95, henc0, h96, ?_, ?_, h99, hdec0, h100, h101, ?_, h103⟩, rfl,
      by simp only [listCost, List.length_cons, List.map_cons, List.sum_cons]; omega⟩
    all_goals first
      | assumption
      | (intro r hr; rcases List.mem_cons.mp hr with rfl | hm; exact hbnd; first | exact hepts r hm | exact hepolys r hm | exact hdpts r hm)

private theorem spqrDispatchSchema_spec (topEnd p1 tag wt : Nat) (s0 : SpqrMState)
    (hctx : s0.ctx ≤ 13)
    (hside : CtxSideInv s0.ctx s0.curLinkIdx (s0.slots 81) s0.msgStk) :
    match schemaOf s0.ctx s0.curLinkIdx (s0.slots 81) tag with
    | .skip =>
      spqrDispatchSchema topEnd p1 tag wt s0 =
        if wt = 4 then spqrMFail topEnd s0
        else if s0.msgDepth + s0.grpDepth = 100 then spqrMFail topEnd s0
        else spqrSkipNonEnd topEnd p1 tag wt s0
    | .scalar m tgt =>
      (m = 4 ∨ m = 5 ∨ m = 6) ∧
      ValidArmed s0.ctx s0.curLinkIdx (s0.slots 81) m tgt s0.nextVarTag ∧
      spqrDispatchSchema topEnd p1 tag wt s0 =
        if wt = 0 then { s0 with mode := m, target := tgt } else spqrMFail topEnd s0
    | .bytes tgt =>
      ValidArmed s0.ctx s0.curLinkIdx (s0.slots 81) 7 tgt s0.nextVarTag ∧
      spqrDispatchSchema topEnd p1 tag wt s0 =
        if wt = 2 then { s0 with mode := 7, target := tgt } else spqrMFail topEnd s0
    | .repBytes tgt =>
      ValidArmed s0.ctx s0.curLinkIdx (s0.slots 81) 8 tgt s0.nextVarTag ∧
      spqrDispatchSchema topEnd p1 tag wt s0 =
        if wt = 2 then { s0 with mode := 8, target := tgt } else spqrMFail topEnd s0
    | .subMsg nextCtx nv =>
      ∃ nv',
        (nextCtx = 7 → nv' = nv) ∧
        ValidArmed s0.ctx s0.curLinkIdx (s0.slots 81) 3 nextCtx nv' ∧
        spqrDispatchSchema topEnd p1 tag wt s0 =
          if wt = 2 then { s0 with mode := 3, target := nextCtx, nextVarTag := nv' }
          else spqrMFail topEnd s0 := by
  have hcli89 : s0.ctx = 8 ∨ s0.ctx = 9 → s0.curLinkIdx ≤ 4 := fun h => hside.1 (by rcases h with h | h <;> simp [h])
  generalize hsch : schemaOf s0.ctx s0.curLinkIdx (s0.slots 81) tag = act
  unfold schemaOf at hsch; dsimp only at hsch
  rcases (show s0.ctx = 0 ∨ s0.ctx = 1 ∨ s0.ctx = 2 ∨ s0.ctx = 3 ∨ s0.ctx = 4 ∨ s0.ctx = 5 ∨ s0.ctx = 6 ∨
      s0.ctx = 7 ∨ s0.ctx = 8 ∨ s0.ctx = 9 ∨ s0.ctx = 10 ∨ s0.ctx = 11 ∨ s0.ctx = 12 ∨ s0.ctx = 13 by omega)
    with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc <;>
  · rw [hc] at hcli89 hsch ⊢; simp only [Nat.reduceEqDiff, ↓reduceIte] at hsch
    split_ifs at hsch <;>
    · subst hsch; unfold spqrDispatchSchema; rw [hc]
      simp only [*, Nat.reduceEqDiff, ↓reduceIte, and_true, true_and, ValidArmed, ValidParent,
        false_implies, true_or, or_true, false_and, and_false, false_or, or_false]
      try first
        | trivial
        | omega
        | exact ⟨_, rfl⟩
        | exact ⟨tag, fun _ => rfl, by omega, rfl⟩
        | (refine ⟨s0.nextVarTag, fun _ => by simp_all, ?_⟩; split_ifs <;> first | rfl | (exfalso; simp_all))

private theorem spqrEnterSub_parts (p1 val : Nat) (s0 : SpqrMState) :
    let s' := spqrEnterSub p1 val s0
    let (cli1, fs1) := enterSubStore s0.target s0.nextVarTag s0.curLinkIdx (storeOf s0)
    s'.pos = p1 ∧
    s'.curEnd = p1 + val ∧
    s'.ctx = s0.target ∧
    s'.msgDepth = s0.msgDepth + 1 ∧
    s'.msgStk = (s0.ctx, s0.curEnd) :: s0.msgStk ∧
    s'.grpDepth = s0.grpDepth ∧
    s'.grpStk = s0.grpStk ∧
    s'.mode = s0.mode ∧
    s'.shift = s0.shift ∧
    s'.acc = s0.acc ∧
    s'.err = s0.err ∧
    s'.curLinkIdx = cli1 ∧
    storeOf s' = fs1 := by
  unfold spqrEnterSub enterSubStore storeOf
  dsimp only
  by_cases h1 : s0.target = 1; · simp [h1]
  by_cases h2 : s0.target = 2; · simp [h2]
  by_cases h3 : s0.target = 3; · simp [h3]
  by_cases h4 : s0.target = 4; · simp [h4]
  by_cases h5 : s0.target = 5; · simp [h5]
  by_cases h6 : s0.target = 6; · simp [h6]
  by_cases h7 : s0.target = 7
  · by_cases hv : s0.slots 81 = s0.nextVarTag <;> simp [h7, hv]
  by_cases h8 : s0.target = 8; · simp [h8]
  by_cases h9 : s0.target = 9; · simp [h9]
  by_cases h10 : s0.target = 10; · simp [h10]
  by_cases h11 : s0.target = 11; · simp [h11]
  by_cases h12 : s0.target = 12; · simp [h12]
  simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

private theorem spqrMFail_spec (bs : Bytes) {topEnd : Nat} {s : SpqrMState}
    (hgrp : s.grpDepth = s.grpStk.length ∧ s.grpDepth ≤ 100 ∧ ∀ g ∈ s.grpStk, g < 2 ^ 32)
    (hstore : SpqrStoreWF topEnd (storeOf s))
    (hcost : listCost (storeOf s) ≤ topEnd) :
    SpqrMInv topEnd (spqrMFail topEnd s) ∧
    spqrMMeasure topEnd (spqrMFail topEnd s) = 0 ∧
    evalSpqrM bs (spqrMFail topEnd s) = none := by
  refine ⟨⟨⟨le_rfl, le_rfl⟩, ⟨rfl, fun h => by simp [spqrMFail] at h⟩,
    fun h => by simp [spqrMFail] at h,
    ⟨hgrp.1, by dsimp only [spqrMFail]; omega, hgrp.2.2⟩,
    ⟨by dsimp only [spqrMFail]; decide, fun h => by simp [spqrMFail] at h⟩,
    ⟨0, by decide, rfl, fun _ => rfl⟩,
    by dsimp only [spqrMFail]; norm_num,
    ⟨by dsimp only [spqrMFail]; decide, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩,
    hstore, hcost⟩,
    by simp [spqrMMeasure, spqrMFail],
    by simp [evalSpqrM, spqrMFail]⟩

private theorem runWithGroups_start_eq (bs : Bytes) (s : SpqrMState)
    (he : s.curEnd ≤ bs.length) (hpos : s.pos < s.curEnd)
    (hgrp : s.grpDepth = s.grpStk.length ∧ s.msgDepth + s.grpDepth ≤ 100 ∧
      ∀ g ∈ s.grpStk, g < 2 ^ 32) :
    runWithGroups bs s.msgDepth s.grpStk s.pos s.msgStk s.ctx s.curLinkIdx s.curEnd (storeOf s) =
      match decodeKeyFrom 0 0#64 (subSlice bs s.pos s.curEnd) with
      | none => none
      | some ((tagBV, wt), rest) => dispatchKeyM bs s (s.curEnd - rest.length) tagBV wt := by
  have hdk_eq : decodeKeyFrom 0 0#64 (subSlice bs s.pos s.curEnd) =
      (decodeKey (subSlice bs s.pos s.curEnd)).toOption := by
    rw [decodeKey_toOption]; rfl
  rw [hdk_eq]
  unfold runWithGroups dispatchKeyM
  cases hgs : s.grpStk with
  | nil =>
    dsimp only
    cases hms : s.msgStk with
    | nil =>
      dsimp only [runMsgStk, flatCtx]
      rw [flatLoopOn_step (flatCtx (ctxRank s.ctx) bs) bs (storeOf s) he hpos]
      cases (decodeKey (subSlice bs s.pos s.curEnd)).toOption with
      | none => rfl
      | some pr =>
        rcases pr with ⟨⟨tagBV, wt⟩, rest⟩
        dsimp only
        cases flatFieldStep (flatCtx (ctxRank s.ctx) bs) bs s.ctx s.curLinkIdx
            (s.curEnd - rest.length) s.curEnd tagBV wt (storeOf s) <;> rfl
    | cons pf ms =>
      rcases pf with ⟨pCtx, pEnd⟩
      dsimp only [runMsgStk, flatCtx]
      rw [flatLoopOn_step (flatCtx (ctxRank s.ctx) bs) bs (storeOf s) he hpos]
      cases (decodeKey (subSlice bs s.pos s.curEnd)).toOption with
      | none => rfl
      | some pr =>
        rcases pr with ⟨⟨tagBV, wt⟩, rest⟩
        dsimp only
        cases flatFieldStep (flatCtx (ctxRank s.ctx) bs) bs s.ctx s.curLinkIdx
            (s.curEnd - rest.length) s.curEnd tagBV wt (storeOf s) <;> rfl
  | cons g gs =>
    have hg_lt : g < 2 ^ 32 := hgrp.2.2 g (by simp [hgs])
    have hgd_eq : s.grpDepth = (g :: gs).length := by rw [hgrp.1, hgs]
    dsimp only
    rw [← hgd_eq]
    set d := 100 - (s.msgDepth + s.grpDepth)
    rw [skipGroupLoop_unroll d (BitVec.ofNat 32 g) (subSlice bs s.pos s.curEnd)]
    cases hdk : (decodeKey (subSlice bs s.pos s.curEnd)).toOption with
    | none => rfl
    | some pr =>
      rcases pr with ⟨⟨tagBV, wt⟩, rest⟩
      obtain ⟨_, hp1_le, hrest_eq, _, _⟩ := decodeKey_slice he (Nat.le_of_lt hpos) hdk
      dsimp only
      by_cases hend : (wt == .endGroup) = true
      · rw [ite_eq_left hend, ite_eq_left hend]
        by_cases hteq : tagBV.toNat = g
        · have hbne : (tagBV != BitVec.ofNat 32 g) = false := by
            rw [bne_eq_false_iff_eq]
            apply BitVec.eq_of_toNat_eq
            rw [hteq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hg_lt]
          simp [hteq, hbne]
        · have hbne : (tagBV != BitVec.ofNat 32 g) = true := by
            rw [bne_iff_ne]
            intro heq
            apply hteq
            rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hg_lt]
          simp [hteq, hbne]
      · rw [ite_eq_right hend, ite_eq_right hend]
        set p1 := s.curEnd - rest.length
        rw [hrest_eq]
        change (match
            match (skipField wt tagBV (subSlice bs p1 s.curEnd) d).toOption
            with
            | none => none
            | some rest' =>
              (skipGroupLoop (skipFieldAux d) rest'.length (BitVec.ofNat 32 g) rest').toOption
          with
          | none => none
          | some r2 => runWithGroups bs s.msgDepth gs (s.curEnd - r2.length) s.msgStk s.ctx
              s.curLinkIdx s.curEnd (storeOf s)) = _
        cases hsf : (skipField wt tagBV (subSlice bs p1 s.curEnd) d).toOption
        with
        | none => rfl
        | some rest' =>
          obtain ⟨_, _, hrest'_eq⟩ := skipField_slice he hp1_le hsf
          set p2 := s.curEnd - rest'.length
          dsimp only [runWithGroups]
          rw [← hgd_eq, ← hrest'_eq]

private theorem wt_of64_val {wtN : Nat} (h : wtN ≤ 5) :
    WireType.ofU64? (BitVec.ofNat 64 wtN) = some (match wtN with
      | 0 => .varint | 1 => .SixtyFourBit | 2 => .lengthDelimited
      | 3 => .startGroup | 4 => .endGroup | _ => .ThirtyTwoBit) := by
  rcases (show wtN = 0 ∨ wtN = 1 ∨ wtN = 2 ∨ wtN = 3 ∨ wtN = 4 ∨ wtN = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem inv_of_reset {n : Nat} {s' : SpqrMState}
    (hp : s'.pos ≤ s'.curEnd) (he : s'.curEnd ≤ n)
    (hstk : s'.msgDepth = s'.msgStk.length ∧ (s'.err = 0 → CtxStackWF n s'.ctx s'.curEnd s'.msgStk))
    (hside : s'.err = 0 → CtxSideInv s'.ctx s'.curLinkIdx (s'.slots 81) s'.msgStk)
    (hgrp : s'.grpDepth = s'.grpStk.length ∧ s'.msgDepth + s'.grpDepth ≤ 100 ∧ ∀ g ∈ s'.grpStk, g < 2 ^ 32)
    (hm : s'.mode ≤ 8)
    (harm : 3 ≤ s'.mode → s'.grpDepth = 0 ∧ ValidArmed s'.ctx s'.curLinkIdx (s'.slots 81) s'.mode s'.target s'.nextVarTag)
    (hsh : s'.shift = 0) (hac : s'.acc = 0) (her : s'.err = 0)
    (hst : SpqrStoreWF n (storeOf s')) (hcost : listCost (storeOf s') ≤ s'.pos) :
    SpqrMInv n s' :=
  ⟨⟨hp, he⟩, hstk, hside, hgrp, ⟨hm, fun _ h3 => harm h3⟩,
    ⟨0, by decide, hsh, fun _ => hac⟩, by rw [hac]; norm_num,
    ⟨by rw [her]; exact Nat.zero_le 1, fun h => absurd her h⟩, hst, hcost⟩

private theorem inv_pos_mode {n p m t nv : Nat} {s : SpqrMState}
    (hinv : SpqrMInv n s) (herr0 : s.err = 0)
    (hpos_le : s.pos ≤ p) (hp_le : p ≤ s.curEnd) (hm : m ≤ 8)
    (harm : 3 ≤ m → s.grpDepth = 0 ∧ ValidArmed s.ctx s.curLinkIdx (s.slots 81) m t nv) :
    SpqrMInv n { s with pos := p, acc := 0, shift := 0, mode := m, target := t, nextVarTag := nv } :=
  inv_of_reset hp_le hinv.pos_le.2 hinv.stk_wf hinv.side_wf hinv.grp_wf
    hm harm rfl rfl herr0 hinv.store_wf (le_trans hinv.cost_le hpos_le)

private theorem inv_pos_idle {n p m : Nat} {s : SpqrMState}
    (hinv : SpqrMInv n s) (herr0 : s.err = 0)
    (hpos_le : s.pos ≤ p) (hp_le : p ≤ s.curEnd) (hm : m ≤ 2) :
    SpqrMInv n { s with pos := p, acc := 0, shift := 0, mode := m } :=
  inv_of_reset hp_le hinv.pos_le.2 hinv.stk_wf hinv.side_wf hinv.grp_wf
    (by dsimp only; omega) (fun h3 => by dsimp only at h3; omega) rfl rfl herr0 hinv.store_wf (le_trans hinv.cost_le hpos_le)

private theorem spqrSkipNonEnd_step (bs : Bytes) {p1 tag wtN : Nat} {wt : WireType} {s : SpqrMState}
    (hpos_lt : s.pos < p1) (hp1_le : p1 ≤ s.curEnd)
    (hinv : SpqrMInv bs.length s) (herr0 : s.err = 0)
    (htag_lt : tag < 2 ^ 32)
    (hwt_cases : wtN = 0 ∨ wtN = 1 ∨ wtN = 2 ∨ wtN = 3 ∨ wtN = 5)
    (hwt_of : WireType.ofU64? (BitVec.ofNat 64 wtN) = some wt)
    (hd_lt : s.msgDepth + s.grpDepth < 100) :
    let s0 : SpqrMState := { s with pos := p1, acc := 0, shift := 0, mode := 0 }
    let s' := spqrSkipNonEnd bs.length p1 tag wtN s0
    let d := 100 - (s.msgDepth + s.grpDepth)
    SpqrMInv bs.length s' ∧
    spqrMMeasure bs.length s' < spqrMMeasure bs.length s ∧
    evalSpqrM bs s' =
      match (skipField wt (BitVec.ofNat 32 tag) (subSlice bs p1 s.curEnd) d).toOption with
      | none => none
      | some rest' =>
        runWithGroups bs s.msgDepth s.grpStk (s.curEnd - rest'.length) s.msgStk s.ctx
          s.curLinkIdx s.curEnd (storeOf s) := by
  dsimp only
  set s0 : SpqrMState := { s with pos := p1, acc := 0, shift := 0, mode := 0 }
  set d := 100 - (s.msgDepth + s.grpDepth)
  obtain ⟨d', hd'⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have he_le : s.curEnd ≤ bs.length := hinv.pos_le.2
  have hcost_p1 : listCost (storeOf s) ≤ p1 := le_trans hinv.cost_le (Nat.le_of_lt hpos_lt)
  have hfail0 := spqrMFail_spec bs (s := s0)
    ⟨hinv.grp_wf.1, by dsimp only [s0]; omega, hinv.grp_wf.2.2⟩
    hinv.store_wf (le_trans hcost_p1 (le_trans hp1_le he_le))
  have hmeas_pos : 0 < spqrMMeasure bs.length s := by unfold spqrMMeasure; omega
  rcases hwt_cases with rfl | rfl | rfl | rfl | rfl
  · -- wtN = 0 (varint)
    rw [wt_of64_val (by decide)] at hwt_of; cases hwt_of
    dsimp only [spqrSkipNonEnd]; simp only [↓reduceIte]
    refine ⟨by dsimp only [s0]; exact inv_pos_idle hinv herr0 (by omega) hp1_le (by decide),
      by unfold spqrMMeasure; dsimp only [s0]; omega, ?_⟩
    rw [hd']
    simp +decide only [evalSpqrM, s0, herr0, ne_eq, ↓reduceIte,
      Nat.zero_div, skipField, skipFieldAux, skipFieldNonGroup, except_bind_toOption, decodeVarint]
    cases (decodeVarintAux 10 0 0#64 (subSlice bs p1 s.curEnd)).toOption with
    | none => rfl | some pr => rcases pr with ⟨_, _⟩; rfl
  · -- wtN = 1 (64-bit)
    rw [wt_of64_val (by decide)] at hwt_of; cases hwt_of
    dsimp only [spqrSkipNonEnd]; simp +decide only [↓reduceIte]
    rw [hd']
    simp +decide only [skipField, skipFieldAux, ↓reduceIte, skipFieldNonGroup, dropExact_toOption,
      subSlice_length he_le hp1_le]
    by_cases hlt8 : s.curEnd - p1 < 8
    · rw [ite_eq_left hlt8, ite_eq_left hlt8]
      exact ⟨hfail0.1, by rw [hfail0.2.1]; exact hmeas_pos, hfail0.2.2⟩
    · rw [ite_eq_right hlt8, ite_eq_right hlt8]
      refine ⟨by dsimp only [s0]; exact inv_pos_idle hinv herr0 (by omega) (by omega) (by decide),
        by unfold spqrMMeasure; dsimp only [s0]; omega, ?_⟩
      simp only [evalSpqrM, s0, herr0, ne_eq, not_true_eq_false, ↓reduceIte,
        List.length_drop, subSlice_length he_le hp1_le]
      rw [show p1 + 8 = s.curEnd - (s.curEnd - p1 - 8) by omega]; rfl
  · -- wtN = 2 (lengthDelimited)
    rw [wt_of64_val (by decide)] at hwt_of; cases hwt_of
    dsimp only [spqrSkipNonEnd]; simp +decide only [↓reduceIte]
    refine ⟨by dsimp only [s0]; exact inv_pos_idle hinv herr0 (by omega) hp1_le (by decide),
      by unfold spqrMMeasure; dsimp only [s0]; omega, ?_⟩
    rw [hd']
    simp +decide only [evalSpqrM, s0, herr0, ne_eq, ↓reduceIte,
      Nat.zero_div, skipField, skipFieldAux, skipFieldNonGroup, except_bind_toOption]
    cases hdv : (decodeVarint (subSlice bs p1 s.curEnd)).toOption with
    | none => simp [decodeVarint] at hdv; simp [hdv]
    | some pr =>
      rcases pr with ⟨lenBV, rest0⟩
      obtain ⟨_, hp2_le, _⟩ := decodeVarint_slice he_le hp1_le hdv
      have hdv' : (decodeVarintAux 10 0 0#64 (subSlice bs p1 s.curEnd)).toOption =
          some (lenBV, rest0) := hdv
      rw [hdv']; dsimp only [Option.bind, dispatchValM]
      simp +decide only [↓reduceIte, dropExact_toOption]
      rw [← show rest0.length = s.curEnd - (s.curEnd - rest0.length) by omega]
      by_cases hlt : rest0.length < lenBV.toNat
      · simp [hlt]
      · simp only [hlt, ↓reduceIte, List.length_drop]
        rw [show s.curEnd - rest0.length + lenBV.toNat = s.curEnd - (rest0.length - lenBV.toNat) by omega]; rfl
  · -- wtN = 3 (startGroup)
    rw [wt_of64_val (by decide)] at hwt_of; cases hwt_of
    dsimp only [spqrSkipNonEnd]; simp +decide only [↓reduceIte]
    refine ⟨inv_of_reset hp1_le he_le hinv.stk_wf hinv.side_wf
      ⟨by dsimp only [s0]; simp [hinv.grp_wf.1], by dsimp only [s0]; omega,
       fun g hg => by rcases List.mem_cons.mp hg with rfl | hm; exact htag_lt; exact hinv.grp_wf.2.2 g hm⟩
      (by dsimp only [s0]; decide) (fun h3 => by dsimp only [s0] at h3; omega) rfl rfl herr0 hinv.store_wf hcost_p1,
      by unfold spqrMMeasure; dsimp only [s0]; omega, ?_⟩
    rw [hd']
    have hd'_eq : d' = 100 - (s.msgDepth + (tag :: s.grpStk).length) := by
      simp only [List.length_cons, ← hinv.grp_wf.1]; omega
    simp only [evalSpqrM, s0, herr0, ne_eq, not_true_eq_false, ↓reduceIte,
      runWithGroups, skipField, skipFieldAux, beq_self_eq_true, ← hd'_eq]; rfl
  · -- wtN = 5 (32-bit)
    rw [wt_of64_val (by decide)] at hwt_of; cases hwt_of
    dsimp only [spqrSkipNonEnd]; simp +decide only [↓reduceIte]
    rw [hd']
    simp +decide only [skipField, skipFieldAux, ↓reduceIte, skipFieldNonGroup, dropExact_toOption,
      subSlice_length he_le hp1_le]
    by_cases hlt4 : s.curEnd - p1 < 4
    · rw [ite_eq_left hlt4, ite_eq_left hlt4]
      exact ⟨hfail0.1, by rw [hfail0.2.1]; exact hmeas_pos, hfail0.2.2⟩
    · rw [ite_eq_right hlt4, ite_eq_right hlt4]
      refine ⟨by dsimp only [s0]; exact inv_pos_idle hinv herr0 (by omega) (by omega) (by decide),
        by unfold spqrMMeasure; dsimp only [s0]; omega, ?_⟩
      simp only [evalSpqrM, s0, herr0, ne_eq, not_true_eq_false, ↓reduceIte,
        List.length_drop, subSlice_length he_le hp1_le]
      rw [show p1 + 4 = s.curEnd - (s.curEnd - p1 - 4) by omega]; rfl

private theorem wireType_ofU64_some {wtN : Nat}
    (h : wtN = 0 ∨ wtN = 1 ∨ wtN = 2 ∨ wtN = 3 ∨ wtN = 5) :
    ∃ wt, WireType.ofU64? (BitVec.ofNat 64 wtN) = some wt :=
  ⟨_, wt_of64_val (by omega)⟩

private def wtOfNat : Nat → WireType
  | 0 => .varint | 1 => .SixtyFourBit | 2 => .lengthDelimited
  | 3 => .startGroup | 4 => .endGroup | _ => .ThirtyTwoBit

private theorem wt_of64_ne {wtN : Nat} {w0 : WireType} (h5 : wtN ≤ 5) (hne : wtOfNat wtN ≠ w0) :
    ∃ wt, WireType.ofU64? (BitVec.ofNat 64 wtN) = some wt ∧ (wt == w0) = false :=
  ⟨wtOfNat wtN, by
    rcases (show wtN = 0 ∨ wtN = 1 ∨ wtN = 2 ∨ wtN = 3 ∨ wtN = 4 ∨ wtN = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> decide,
   beq_false_of_ne hne⟩

private theorem finishKey_step (bs : Bytes) {p1 key : Nat} {s : SpqrMState}
    (hpos_lt : s.pos < p1) (hp1_le : p1 ≤ s.curEnd) (hkey64 : key < 2 ^ 64)
    (hinv : SpqrMInv bs.length s) (herr0 : s.err = 0) :
    let keyBV := BitVec.ofNat 64 key
    let s' := spqrFinishKey bs.length p1 key s
    SpqrMInv bs.length s' ∧
    spqrMMeasure bs.length s' < spqrMMeasure bs.length s ∧
    evalSpqrM bs s' =
      if keyBV > 0xffffffff#64 then none
      else match WireType.ofU64? (keyBV &&& 0x7#64) with
        | none => none
        | some wt =>
          let tagBV : BitVec 32 := (keyBV >>> 3).truncate 32
          if tagBV < MIN_TAG then none
          else dispatchKeyM bs s p1 tagBV wt := by
  dsimp only
  set keyBV := BitVec.ofNat 64 key
  have hk_nat : keyBV.toNat = key := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkey64]
  set s0 : SpqrMState := { s with pos := p1, acc := 0, shift := 0, mode := 0 }
  have he_le : s.curEnd ≤ bs.length := hinv.pos_le.2
  have hcost_p1 : listCost (storeOf s) ≤ p1 := le_trans hinv.cost_le (Nat.le_of_lt hpos_lt)
  have hfail0 := spqrMFail_spec bs (s := s0)
    ⟨hinv.grp_wf.1, by dsimp only [s0]; have := hinv.grp_wf.2.1; omega, hinv.grp_wf.2.2⟩
    hinv.store_wf (le_trans hcost_p1 (le_trans hp1_le he_le))
  have hmeas_pos : 0 < spqrMMeasure bs.length s := by unfold spqrMMeasure; omega
  unfold spqrFinishKey; dsimp only
  change SpqrMInv bs.length (
    if key < 8 then spqrMFail bs.length s0
    else if 0 < key >>> 32 then spqrMFail bs.length s0
    else
      let wt := key &&& 7; let tag := key >>> 3
      if 5 < wt then spqrMFail bs.length s0
      else if s0.grpDepth = 0 then spqrDispatchSchema bs.length p1 tag wt s0
      else if wt = 4 then
        if tag = s0.grpStk.headD 0 then { s0 with grpDepth := s0.grpDepth - 1, grpStk := s0.grpStk.tail }
        else spqrMFail bs.length s0
      else if s0.msgDepth + s0.grpDepth = 100 then spqrMFail bs.length s0
      else spqrSkipNonEnd bs.length p1 tag wt s0) ∧ _
  have hsh32 : 0 < key >>> 32 ↔ (keyBV > 0xffffffff#64) := by
    simp only [gt_iff_lt, BitVec.lt_def, hk_nat, Nat.shiftRight_eq_div_pow]
    change 0 < key / 4294967296 ↔ 4294967295 < key; omega
  by_cases hk8 : key < 8
  · rw [ite_eq_left hk8]
    refine ⟨hfail0.1, by rw [hfail0.2.1]; exact hmeas_pos, ?_⟩
    rw [hfail0.2.2]
    by_cases hgt : keyBV > 0xffffffff#64
    · simp [hgt]
    · rw [ite_eq_right hgt]
      cases WireType.ofU64? (keyBV &&& 0x7#64) with
      | none => rfl
      | some wt =>
        dsimp only
        rw [ite_eq_left (by
          simp only [MIN_TAG, BitVec.lt_def, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
            hk_nat, Nat.shiftRight_eq_div_pow]
          change (key / 8) % 4294967296 < 1; omega)]
  · rw [ite_eq_right hk8]
    by_cases hk32 : 0 < key >>> 32
    · rw [ite_eq_left hk32, ite_eq_left (hsh32.mp hk32)]
      exact ⟨hfail0.1, by rw [hfail0.2.1]; exact hmeas_pos, hfail0.2.2⟩
    · rw [ite_eq_right hk32, ite_eq_right (mt hsh32.mpr hk32)]
      have hk_u32 : key < 2 ^ 32 := by rw [Nat.shiftRight_eq_div_pow] at hk32; omega
      set wtN := key &&& 7; set tag := key >>> 3
      have htag_lt : tag < 2 ^ 32 := by dsimp only [tag]; rw [Nat.shiftRight_eq_div_pow]; omega
      have htag1 : 1 ≤ tag := by dsimp only [tag]; rw [Nat.shiftRight_eq_div_pow]; omega
      have hw8 : wtN < 8 := by
        dsimp only [wtN]; rw [show (7 : Nat) = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
      have hwt_bv : (keyBV &&& 0x7#64) = BitVec.ofNat 64 wtN := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and, hk_nat, BitVec.toNat_ofNat]
        change key &&& 7 = wtN % 2 ^ 64; rw [Nat.mod_eq_of_lt (by omega)]
      have htag_bv : (keyBV >>> 3).truncate 32 = BitVec.ofNat 32 tag := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hk_nat, BitVec.toNat_ofNat]
      have htag_toNat : (BitVec.ofNat 32 tag).toNat = tag := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htag_lt]
      have hmin_false : ¬ BitVec.ofNat 32 tag < MIN_TAG := by
        simp only [MIN_TAG, BitVec.lt_def, htag_toNat]; change ¬ tag < 1; omega
      rw [hwt_bv, htag_bv]
      by_cases hwt5 : 5 < wtN
      · rw [ite_eq_left hwt5]
        have hwnone : WireType.ofU64? (BitVec.ofNat 64 wtN) = none := by
          rcases (show wtN = 6 ∨ wtN = 7 by omega) with hw | hw <;> { rw [hw]; decide }
        rw [hwnone]; exact ⟨hfail0.1, by rw [hfail0.2.1]; exact hmeas_pos, hfail0.2.2⟩
      · rw [ite_eq_right hwt5]
        have hwt_le5 : wtN ≤ 5 := by omega
        obtain ⟨ctx13, _, _, hd_ctx, hml4⟩ := ctxStackWF_props (hinv.stk_wf.2 herr0)
        by_cases hgd0 : s0.grpDepth = 0
        · rw [ite_eq_left hgd0]
          have hgs_nil : s.grpStk = [] :=
            List.eq_nil_of_length_eq_zero (by rw [← hinv.grp_wf.1]; exact hgd0)
          have hdisp := spqrDispatchSchema_spec bs.length p1 tag wtN s0 ctx13 (hinv.side_wf herr0)
          change _ at hdisp
          have hst_sl : (storeOf s).slots = s.slots := rfl
          cases hsc : schemaOf s.ctx s.curLinkIdx (s.slots 81) tag with
          | skip =>
            rw [hsc] at hdisp; dsimp only at hdisp; rw [hdisp]
            by_cases hwt4 : wtN = 4
            · rw [ite_eq_left hwt4, hwt4, wt_of64_val (by decide)]
              simp only [hmin_false, ↓reduceIte, dispatchKeyM, hgs_nil, flatFieldStep, htag_toNat, hst_sl, hsc]
              have hsf_end : (skipField .endGroup (BitVec.ofNat 32 tag)
                  (subSlice bs p1 s.curEnd) (ctxDepth s.ctx)).toOption = none := by
                cases ctxDepth s.ctx <;> simp [skipField, skipFieldAux, skipFieldNonGroup, Except.toOption]
              rw [hsf_end]; exact ⟨hfail0.1, by rw [hfail0.2.1]; exact hmeas_pos, hfail0.2.2⟩
            · rw [ite_eq_right hwt4]
              have hmd_lt : s.msgDepth + s.grpDepth < 100 := by
                rw [hinv.stk_wf.1, show s.grpDepth = 0 from hgd0]; omega
              rw [ite_eq_right (by dsimp only [s0]; omega : ¬ s0.msgDepth + s0.grpDepth = 100)]
              have hwt_n4 : wtN = 0 ∨ wtN = 1 ∨ wtN = 2 ∨ wtN = 3 ∨ wtN = 5 := by omega
              obtain ⟨wt, hwt_some⟩ := wireType_ofU64_some hwt_n4
              obtain ⟨hinv', hmeas', heval'⟩ :=
                spqrSkipNonEnd_step bs hpos_lt hp1_le hinv herr0 htag_lt hwt_n4 hwt_some hmd_lt
              refine ⟨hinv', hmeas', ?_⟩
              rw [hwt_some]; dsimp only; rw [ite_eq_right hmin_false]
              simp only [dispatchKeyM, hgs_nil, flatFieldStep, htag_toNat, hst_sl, hsc]
              rw [heval', show 100 - (s.msgDepth + s.grpDepth) = ctxDepth s.ctx by
                rw [show s.grpDepth = 0 from hgd0, Nat.add_zero, hinv.stk_wf.1, hd_ctx]]
              cases hsf : (skipField wt (BitVec.ofNat 32 tag) (subSlice bs p1 s.curEnd)
                  (ctxDepth s.ctx)).toOption with
              | none => rfl
              | some rest' =>
                obtain ⟨hp1_p2, _, _⟩ := skipField_slice he_le hp1_le hsf
                simp [hp1_p2, hgs_nil, runWithGroups]
          | scalar mode tgt =>
            rw [hsc] at hdisp; obtain ⟨hm_bounds, harm, hdisp_eq⟩ := hdisp; rw [hdisp_eq]
            by_cases hwt0 : wtN = 0
            · rw [ite_eq_left hwt0, hwt0, wt_of64_val (by decide)]
              simp only [hmin_false, ↓reduceIte, dispatchKeyM, hgs_nil, flatFieldStep, htag_toNat, hst_sl, hsc, beq_self_eq_true]
              refine ⟨by dsimp only [s0]; exact inv_pos_mode hinv herr0 (by omega) hp1_le (by omega) (fun _ => ⟨hgd0, harm⟩),
                by unfold spqrMMeasure; dsimp only [s0]; omega, ?_⟩
              have hm_ne0 : mode ≠ 0 := by omega
              have hm_ne1 : mode ≠ 1 := by omega
              simp +decide only [evalSpqrM, s0, herr0, ne_eq, ↓reduceIte,
                hm_ne0, Nat.zero_div, decodeVarint]
              cases hdv : (decodeVarintAux 10 0 0#64 (subSlice bs p1 s.curEnd)).toOption with
              | none => rfl
              | some pr =>
                rcases pr with ⟨valBV, rest'⟩
                obtain ⟨hp1_p2, _, _⟩ := decodeVarint_slice he_le hp1_le hdv
                dsimp only [dispatchValM, s0, storeOf]
                rw [ite_eq_right hm_ne1, ite_eq_left hm_bounds, ite_eq_left hp1_p2]
            · rw [ite_eq_right hwt0]
              obtain ⟨wt, hws, hwf⟩ := wt_of64_ne hwt_le5 (w0 := .varint) (by rcases (show wtN = 1 ∨ wtN = 2 ∨ wtN = 3 ∨ wtN = 4 ∨ wtN = 5 by omega) with h | h | h | h | h <;> rw [h] <;> decide)
              refine ⟨hfail0.1, by rw [hfail0.2.1]; exact hmeas_pos, ?_⟩
              rw [hfail0.2.2, hws]; simp [hmin_false, dispatchKeyM, hgs_nil, flatFieldStep, htag_toNat, hst_sl, hsc, hwf]
          | bytes tgt =>
            rw [hsc] at hdisp; obtain ⟨harm, hdisp_eq⟩ := hdisp; rw [hdisp_eq]
            by_cases hwt2 : wtN = 2
            · rw [ite_eq_left hwt2, hwt2, wt_of64_val (by decide)]
              simp only [hmin_false, ↓reduceIte, dispatchKeyM, hgs_nil, flatFieldStep, htag_toNat, hst_sl, hsc, beq_self_eq_true]
              refine ⟨by dsimp only [s0]; exact inv_pos_mode hinv herr0 (by omega) hp1_le (by decide) (fun _ => ⟨hgd0, harm⟩),
                by unfold spqrMMeasure; dsimp only [s0]; omega, ?_⟩
              simp +decide only [evalSpqrM, s0, herr0, ne_eq, ↓reduceIte, Nat.zero_div, decodeVarint]
              cases hdv : (decodeVarintAux 10 0 0#64 (subSlice bs p1 s.curEnd)).toOption with
              | none => rfl
              | some pr =>
                rcases pr with ⟨lenBV, rest'⟩
                obtain ⟨hp1_p2, _, _⟩ := decodeVarint_slice he_le hp1_le hdv
                dsimp only [dispatchValM]; simp +decide only [↓reduceIte, hp1_p2, true_and]
                by_cases hlt : s.curEnd - (s.curEnd - rest'.length) < lenBV.toNat
                · rw [ite_eq_left hlt, ite_eq_right (by omega)]
                · rw [ite_eq_right hlt, ite_eq_left (by omega)]; rfl
            · rw [ite_eq_right hwt2]
              obtain ⟨wt, hws, hwf⟩ := wt_of64_ne hwt_le5 (w0 := .lengthDelimited) (by rcases (show wtN = 0 ∨ wtN = 1 ∨ wtN = 3 ∨ wtN = 4 ∨ wtN = 5 by omega) with h | h | h | h | h <;> rw [h] <;> decide)
              refine ⟨hfail0.1, by rw [hfail0.2.1]; exact hmeas_pos, ?_⟩
              rw [hfail0.2.2, hws]; simp [hmin_false, dispatchKeyM, hgs_nil, flatFieldStep, htag_toNat, hst_sl, hsc, hwf]
          | repBytes tgt =>
            rw [hsc] at hdisp; obtain ⟨harm, hdisp_eq⟩ := hdisp; rw [hdisp_eq]
            by_cases hwt2 : wtN = 2
            · rw [ite_eq_left hwt2, hwt2, wt_of64_val (by decide)]
              simp only [hmin_false, ↓reduceIte, dispatchKeyM, hgs_nil, flatFieldStep, htag_toNat, hst_sl, hsc, beq_self_eq_true]
              refine ⟨by dsimp only [s0]; exact inv_pos_mode hinv herr0 (by omega) hp1_le (by decide) (fun _ => ⟨hgd0, harm⟩),
                by unfold spqrMMeasure; dsimp only [s0]; omega, ?_⟩
              simp +decide only [evalSpqrM, s0, herr0, ne_eq, ↓reduceIte, Nat.zero_div, decodeVarint]
              cases hdv : (decodeVarintAux 10 0 0#64 (subSlice bs p1 s.curEnd)).toOption with
              | none => rfl
              | some pr =>
                rcases pr with ⟨lenBV, rest'⟩
                obtain ⟨hp1_p2, _, _⟩ := decodeVarint_slice he_le hp1_le hdv
                dsimp only [dispatchValM]; simp +decide only [↓reduceIte, hp1_p2, true_and]
                by_cases hlt : s.curEnd - (s.curEnd - rest'.length) < lenBV.toNat
                · rw [ite_eq_left hlt, ite_eq_right (by omega)]
                · rw [ite_eq_right hlt, ite_eq_left (by omega)]; rfl
            · rw [ite_eq_right hwt2]
              obtain ⟨wt, hws, hwf⟩ := wt_of64_ne hwt_le5 (w0 := .lengthDelimited) (by rcases (show wtN = 0 ∨ wtN = 1 ∨ wtN = 3 ∨ wtN = 4 ∨ wtN = 5 by omega) with h | h | h | h | h <;> rw [h] <;> decide)
              refine ⟨hfail0.1, by rw [hfail0.2.1]; exact hmeas_pos, ?_⟩
              rw [hfail0.2.2, hws]; simp [hmin_false, dispatchKeyM, hgs_nil, flatFieldStep, htag_toNat, hst_sl, hsc, hwf]
          | subMsg nextCtx nv =>
            rw [hsc] at hdisp; obtain ⟨nv', hnv7, harm, hdisp_eq⟩ := hdisp; rw [hdisp_eq]
            have hrk_sub : ctxRank nextCtx + 1 = ctxRank s.ctx := by
              rcases harm with ⟨_, hp, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
              · exact (validParent_rank hp).1
              all_goals omega
            by_cases hwt2 : wtN = 2
            · rw [ite_eq_left hwt2, hwt2, wt_of64_val (by decide)]
              simp only [hmin_false, ↓reduceIte, dispatchKeyM, hgs_nil, flatFieldStep, htag_toNat, hst_sl, hsc, beq_self_eq_true]
              refine ⟨by dsimp only [s0]; exact inv_pos_mode hinv herr0 (by omega) hp1_le (by decide) (fun _ => ⟨hgd0, harm⟩),
                by unfold spqrMMeasure; dsimp only [s0]; omega, ?_⟩
              simp +decide only [evalSpqrM, s0, herr0, ne_eq, ↓reduceIte, Nat.zero_div, decodeVarint]
              cases hdv : (decodeVarintAux 10 0 0#64 (subSlice bs p1 s.curEnd)).toOption with
              | none => rfl
              | some pr =>
                rcases pr with ⟨lenBV, rest'⟩
                obtain ⟨hp1_p2, _, _⟩ := decodeVarint_slice he_le hp1_le hdv
                dsimp only [dispatchValM]; simp +decide only [↓reduceIte, hp1_p2, true_and]
                by_cases hlt : s.curEnd - (s.curEnd - rest'.length) < lenBV.toNat
                · rw [ite_eq_left hlt, ite_eq_right (by omega)]
                · rw [ite_eq_right hlt, ite_eq_left (by omega)]
                  change runMsgStk bs ((s.ctx, s.curEnd) :: s.msgStk) nextCtx
                    (enterSubStore nextCtx nv' s.curLinkIdx (storeOf s)).1
                    (s.curEnd - rest'.length) (s.curEnd - rest'.length + lenBV.toNat)
                    (enterSubStore nextCtx nv' s.curLinkIdx (storeOf s)).2 = _
                  rw [enterSubStore_nv_irrel hnv7]; dsimp only [runMsgStk]; rw [hrk_sub]
                  cases flatCtx (ctxRank s.ctx) bs nextCtx
                    (enterSubStore nextCtx nv s.curLinkIdx (storeOf s)).1
                    (s.curEnd - rest'.length) (s.curEnd - rest'.length + lenBV.toNat)
                    (enterSubStore nextCtx nv s.curLinkIdx (storeOf s)).2 <;> rfl
            · rw [ite_eq_right hwt2]
              obtain ⟨wt, hws, hwf⟩ := wt_of64_ne hwt_le5 (w0 := .lengthDelimited) (by rcases (show wtN = 0 ∨ wtN = 1 ∨ wtN = 3 ∨ wtN = 4 ∨ wtN = 5 by omega) with h | h | h | h | h <;> rw [h] <;> decide)
              refine ⟨hfail0.1, by rw [hfail0.2.1]; exact hmeas_pos, ?_⟩
              rw [hfail0.2.2, hws]; simp [hmin_false, dispatchKeyM, hgs_nil, flatFieldStep, htag_toNat, hst_sl, hsc, hwf]
        · rw [ite_eq_right hgd0]
          obtain ⟨g, gs, hgs⟩ : ∃ g gs, s.grpStk = g :: gs := by
            cases hst : s.grpStk with
            | nil => have := hinv.grp_wf.1; simp [hst] at this; exact absurd this hgd0
            | cons g gs => exact ⟨g, gs, rfl⟩
          by_cases hwt4 : wtN = 4
          · rw [ite_eq_left hwt4, hwt4, wt_of64_val (by decide)]
            dsimp only [s0] at hfail0; rw [hgs] at hfail0
            simp only [hmin_false, ↓reduceIte, dispatchKeyM, s0, hgs, List.headD_cons, List.tail_cons,
              beq_self_eq_true, htag_toNat]
            by_cases htg : tag = g
            · rw [ite_eq_left htg, ite_eq_left htg]
              have hlen_gs : s.grpDepth = gs.length + 1 := by
                have h1 := hinv.grp_wf.1; rw [hgs, List.length_cons] at h1; exact h1
              refine ⟨inv_of_reset hp1_le he_le hinv.stk_wf hinv.side_wf
                ⟨by dsimp only; omega, by dsimp only; have := hinv.grp_wf.2.1; omega,
                  fun x hx => hinv.grp_wf.2.2 x (by dsimp only at hx; simp [hgs, hx])⟩
                (by dsimp only; decide) (fun h3 => by dsimp only at h3; omega) rfl rfl herr0 hinv.store_wf hcost_p1,
                by unfold spqrMMeasure; dsimp only; omega, ?_⟩
              simp [evalSpqrM, herr0, storeOf]
            · rw [ite_eq_right htg, ite_eq_right htg]
              exact ⟨hfail0.1, by rw [hfail0.2.1]; exact hmeas_pos, hfail0.2.2⟩
          · rw [ite_eq_right hwt4]
            have hwt_n4 : wtN = 0 ∨ wtN = 1 ∨ wtN = 2 ∨ wtN = 3 ∨ wtN = 5 := by omega
            obtain ⟨wt, hwt_some, hend_false⟩ := wt_of64_ne hwt_le5 (w0 := .endGroup)
              (by rcases hwt_n4 with h | h | h | h | h <;> rw [h] <;> decide)
            by_cases hd100 : s0.msgDepth + s0.grpDepth = 100
            · rw [ite_eq_left hd100]
              refine ⟨hfail0.1, by rw [hfail0.2.1]; exact hmeas_pos, ?_⟩
              rw [hfail0.2.2, hwt_some]; dsimp only; rw [ite_eq_right hmin_false]
              have hd0_skip : 100 - (s.msgDepth + s.grpDepth) = 0 := by dsimp only [s0] at hd100; omega
              simp [dispatchKeyM, hgs, hend_false, hd0_skip, skipField, skipFieldAux, Except.toOption]
            · rw [ite_eq_right hd100]
              have hd_lt : s.msgDepth + s.grpDepth < 100 := by
                dsimp only [s0] at hd100; have := hinv.grp_wf.2.1; omega
              obtain ⟨hinv', hmeas', heval'⟩ :=
                spqrSkipNonEnd_step bs hpos_lt hp1_le hinv herr0 htag_lt hwt_n4 hwt_some hd_lt
              refine ⟨hinv', hmeas', ?_⟩
              rw [hwt_some]; dsimp only; rw [ite_eq_right hmin_false]
              simp only [dispatchKeyM, hgs, hend_false, Bool.false_eq_true, ↓reduceIte]
              rw [← hgs]; exact heval'

private theorem finishVal_step (bs : Bytes) {p1 val : Nat} {s : SpqrMState}
    (hpos_lt : s.pos < p1) (hp1_le : p1 ≤ s.curEnd) (hval64 : val < 2 ^ 64)
    (hinv : SpqrMInv bs.length s) (herr0 : s.err = 0) (hm_ne0 : s.mode ≠ 0) :
    let s' := spqrFinishVal bs.length p1 val s
    SpqrMInv bs.length s' ∧
    spqrMMeasure bs.length s' < spqrMMeasure bs.length s ∧
    evalSpqrM bs s' = dispatchValM bs s p1 (BitVec.ofNat 64 val) := by
  dsimp only
  have hv_nat : (BitVec.ofNat 64 val).toNat = val := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hval64]
  have he_le : s.curEnd ≤ bs.length := hinv.pos_le.2
  have hcost_lt : listCost (storeOf s) < p1 := Nat.lt_of_le_of_lt hinv.cost_le hpos_lt
  have hcost_p1 : listCost (storeOf s) ≤ p1 := Nat.le_of_lt hcost_lt
  set s0 : SpqrMState := { s with pos := p1, acc := 0, shift := 0, mode := 0 }
  have hfail0 := spqrMFail_spec bs (s := s0)
    ⟨hinv.grp_wf.1, by dsimp only [s0]; have := hinv.grp_wf.2.1; omega, hinv.grp_wf.2.2⟩
    hinv.store_wf (le_trans hcost_p1 (le_trans hp1_le he_le))
  have hmeas_pos : 0 < spqrMMeasure bs.length s := by unfold spqrMMeasure; omega
  have hm_cases : s.mode = 1 ∨ s.mode = 2 ∨ s.mode = 3 ∨ (s.mode = 4 ∨ s.mode = 5 ∨ s.mode = 6) ∨
      s.mode = 7 ∨ s.mode = 8 := by have := hinv.mode_wf.1; omega
  unfold spqrFinishVal dispatchValM; rw [hv_nat]
  change SpqrMInv bs.length (
    if s.mode = 1 then s0
    else if s.mode = 4 then { s0 with slots := setSlot s0.slots s.target (val % 2 ^ 32) }
    else if s.mode = 5 then { s0 with slots := setSlot s0.slots s.target val }
    else if s.mode = 6 then { s0 with slots := setSlot s0.slots s.target (if val = 0 then 0 else 1) }
    else if s0.curEnd - p1 < val then spqrMFail bs.length s0
    else if s.mode = 2 then { s0 with pos := p1 + val }
    else if s.mode = 3 then spqrEnterSub p1 val s0
    else if s.mode = 7 then
      { s0 with pos := p1 + val, slots := setSlot (setSlot s0.slots s.target p1) (s.target + 1) val }
    else
      let sl : SliceRef := ⟨p1, val⟩
      if s.target = 0 then { s0 with pos := p1 + val, encPtsRev := sl :: s0.encPtsRev }
      else if s.target = 1 then { s0 with pos := p1 + val, encPolysRev := sl :: s0.encPolysRev }
      else { s0 with pos := p1 + val, decPtsRev := sl :: s0.decPtsRev }) ∧ _
  change _ at *
  rcases hm_cases with hm | hm | hm | hm456 | hm | hm
  · -- mode = 1
    simp only [hm, ↓reduceIte]
    exact ⟨by dsimp only [s0]; exact inv_pos_idle hinv herr0 (by omega) hp1_le (by decide),
      by unfold spqrMMeasure; dsimp only [s0]; omega,
      by simp [evalSpqrM, herr0, storeOf]⟩
  · -- mode = 2
    simp +decide only [hm, or_self, ↓reduceIte]
    by_cases hlt : s.curEnd - p1 < val
    · rw [ite_eq_left hlt, ite_eq_left hlt]
      exact ⟨hfail0.1, by rw [hfail0.2.1]; exact hmeas_pos, hfail0.2.2⟩
    · rw [ite_eq_right hlt, ite_eq_right hlt]
      refine ⟨by dsimp only [s0]; exact inv_pos_idle hinv herr0 (by omega) (by omega) (by decide),
        by unfold spqrMMeasure; dsimp only [s0]; omega, ?_⟩
      simp [evalSpqrM, s0, herr0, storeOf]
  · -- mode = 3 (enter submessage)
    obtain ⟨hgd0, harm⟩ := hinv.mode_wf.2 herr0 (by omega)
    have hgs_nil : s.grpStk = [] := List.eq_nil_of_length_eq_zero (by rw [← hinv.grp_wf.1]; exact hgd0)
    have harm3 : ValidParent s.ctx s.target ∧
        (s.target = 7 → 1 ≤ s.nextVarTag ∧ s.nextVarTag ≤ 11) ∧
        (s.target = 11 → v1EncTag (s.slots 81) ≠ 0) ∧
        (s.target = 12 → v1DecTag (s.slots 81) ≠ 0) := by
      rcases harm with ⟨_, hrest⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact hrest
      all_goals omega
    simp +decide only [hm, or_self, ↓reduceIte]
    by_cases hlt : s.curEnd - p1 < val
    · rw [ite_eq_left hlt, ite_eq_left hlt]
      exact ⟨hfail0.1, by rw [hfail0.2.1]; exact hmeas_pos, hfail0.2.2⟩
    · rw [ite_eq_right hlt, ite_eq_right hlt]
      obtain ⟨hp_e, hce_e, hctx_e, hmd_e, hms_e, hgd_e, hgs_e, hmo_e, hsh_e, hac_e,
        her_e, hcli_e, hst_e⟩ := spqrEnterSub_parts p1 val s0
      obtain ⟨hwf1, hlc1, hside1⟩ :=
        enterSubStore_wf hinv.store_wf hcost_p1 (hinv.side_wf herr0) harm3
      have hml4 := (ctxStackWF_props (hinv.stk_wf.2 herr0)).2.2.2.2
      refine ⟨inv_of_reset (by rw [hp_e, hce_e]; omega) (by rw [hce_e]; omega)
        ⟨by rw [hmd_e, hms_e, List.length_cons]; dsimp only [s0]; rw [hinv.stk_wf.1],
         fun _ => by rw [hctx_e, hce_e, hms_e]; exact ⟨harm3.1, by dsimp only [s0]; omega, hinv.stk_wf.2 herr0⟩⟩
        (fun _ => by
          have hsl81 : (spqrEnterSub p1 val s0).slots 81 = _ := congrArg (fun f => f.slots 81) hst_e
          rw [hctx_e, hcli_e, hms_e, hsl81]; exact hside1)
        ⟨by rw [hgd_e, hgs_e]; exact hinv.grp_wf.1,
         by rw [hmd_e, hgd_e]; dsimp only [s0]; rw [hgd0, hinv.stk_wf.1]; omega,
         by rw [hgs_e]; exact hinv.grp_wf.2.2⟩
        (by rw [hmo_e]; dsimp only [s0]; decide) (fun h3 => by rw [hmo_e] at h3; dsimp only [s0] at h3; omega)
        hsh_e hac_e (by rw [her_e]; exact herr0) (by rw [hst_e]; exact hwf1)
        (by rw [hst_e, hp_e]; exact hlc1),
        by unfold spqrMMeasure; rw [hp_e, hmd_e]; dsimp only [s0]; omega, ?_⟩
      unfold evalSpqrM
      rw [her_e, hmo_e, hsh_e, hgs_e, hms_e, hctx_e, hcli_e, hp_e, hce_e, hst_e]
      dsimp only [s0, storeOf]
      simp only [herr0, ne_eq, not_true_eq_false, ↓reduceIte, hgs_nil, runWithGroups]
      rfl
  · -- mode = 4, 5, 6 (scalar)
    obtain ⟨hgd0, harm⟩ := hinv.mode_wf.2 herr0 (by omega)
    have hgs_nil : s.grpStk = [] := List.eq_nil_of_length_eq_zero (by rw [← hinv.grp_wf.1]; exact hgd0)
    obtain ⟨hwf1, hsl81, hlc1⟩ := applyScalarStore_wf hinv.store_wf hval64 hm456 harm
    rcases hm456 with hm | hm | hm <;>
    · simp +decide only [hm, true_or, or_true, ↓reduceIte]
      let sv := if s.mode = 4 then val % 2 ^ 32 else if s.mode = 5 then val else if val = 0 then 0 else 1
      have hst_eq : storeOf { s0 with slots := setSlot s0.slots s.target sv } =
          applyScalarStore s.mode s.target val (storeOf s) := by simp [sv, hm, applyScalarStore, storeOf, s0]
      have h81 : setSlot s.slots s.target sv 81 = s.slots 81 := by simpa [sv, hm, applyScalarStore, storeOf] using hsl81
      have hinv_s : SpqrMInv bs.length { s0 with slots := setSlot s0.slots s.target sv } :=
        inv_of_reset hp1_le he_le hinv.stk_wf
          (fun _ => by dsimp only [s0]; rw [h81]; exact hinv.side_wf herr0)
          hinv.grp_wf (by dsimp only [s0]; decide) (fun h3 => by dsimp only [s0] at h3; omega)
          rfl rfl herr0 (by rw [hst_eq]; exact hwf1) (by rw [hst_eq, hlc1]; exact hcost_p1)
      refine ⟨by simp only [sv, hm, ↓reduceIte] at hinv_s; exact hinv_s,
        by unfold spqrMMeasure; dsimp only [s0]; omega,
        by simp only [evalSpqrM, herr0, ne_eq, not_true_eq_false, ↓reduceIte, hgs_nil,
          runWithGroups, applyScalarStore, storeOf,
          show (5 : Nat) ≠ 4 by decide, show (6 : Nat) ≠ 4 by decide, show (6 : Nat) ≠ 5 by decide]⟩
  · -- mode = 7
    obtain ⟨hgd0, harm⟩ := hinv.mode_wf.2 herr0 (by omega)
    have hgs_nil : s.grpStk = [] := List.eq_nil_of_length_eq_zero (by rw [← hinv.grp_wf.1]; exact hgd0)
    simp +decide only [hm, or_self, ↓reduceIte]
    by_cases hlt : s.curEnd - p1 < val
    · rw [ite_eq_left hlt, ite_eq_left hlt]
      exact ⟨hfail0.1, by rw [hfail0.2.1]; exact hmeas_pos, hfail0.2.2⟩
    · rw [ite_eq_right hlt, ite_eq_right hlt]
      obtain ⟨hwf1, hsl81, hlc1⟩ :=
        applyBytesStore_wf (p2 := p1) (val := val) hinv.store_wf (by omega) (by rw [← hm]; exact harm)
      set s_b : SpqrMState :=
        { s0 with pos := p1 + val, slots := setSlot (setSlot s0.slots s.target p1) (s.target + 1) val }
      have hst_eq : storeOf s_b = applyBytesStore s.target p1 val (storeOf s) := rfl
      refine ⟨inv_of_reset (by dsimp only [s_b, s0]; omega) he_le hinv.stk_wf
        (fun _ => by dsimp only [s_b, s0]; rw [show setSlot (setSlot s.slots s.target p1) (s.target + 1) val 81 = s.slots 81 by simpa [applyBytesStore, storeOf] using hsl81]; exact hinv.side_wf herr0)
        hinv.grp_wf (by dsimp only [s_b, s0]; decide) (fun h3 => by dsimp only [s_b, s0] at h3; omega)
        rfl rfl herr0 (by rw [hst_eq]; exact hwf1) (by rw [hst_eq, hlc1]; change listCost (storeOf s) ≤ p1 + val; omega),
        by unfold spqrMMeasure; change 6 * (bs.length - (p1 + val)) + s.msgDepth < _; omega, ?_⟩
      simp [evalSpqrM, s_b, s0, herr0, hgs_nil, runWithGroups, applyBytesStore, storeOf]
  · -- mode = 8
    obtain ⟨hgd0, _⟩ := hinv.mode_wf.2 herr0 (by omega)
    have hgs_nil : s.grpStk = [] := List.eq_nil_of_length_eq_zero (by rw [← hinv.grp_wf.1]; exact hgd0)
    simp +decide only [hm, or_self, ↓reduceIte]
    by_cases hlt : s.curEnd - p1 < val
    · rw [ite_eq_left hlt, ite_eq_left hlt]
      exact ⟨hfail0.1, by rw [hfail0.2.1]; exact hmeas_pos, hfail0.2.2⟩
    · rw [ite_eq_right hlt, ite_eq_right hlt]
      obtain ⟨hwf1, _, hlc1⟩ :=
        applyRepBytesStore_wf (target := s.target) (p2 := p1) (val := val) hinv.store_wf (by omega)
      set s_rep : SpqrMState :=
        if s.target = 0 then { s0 with pos := p1 + val, encPtsRev := ⟨p1, val⟩ :: s0.encPtsRev }
        else if s.target = 1 then { s0 with pos := p1 + val, encPolysRev := ⟨p1, val⟩ :: s0.encPolysRev }
        else { s0 with pos := p1 + val, decPtsRev := ⟨p1, val⟩ :: s0.decPtsRev }
      have hrep_parts : s_rep.pos = p1 + val ∧ s_rep.curEnd = s.curEnd ∧ s_rep.ctx = s.ctx ∧
          s_rep.msgDepth = s.msgDepth ∧ s_rep.msgStk = s.msgStk ∧
          s_rep.grpDepth = s.grpDepth ∧ s_rep.grpStk = s.grpStk ∧
          s_rep.mode = 0 ∧ s_rep.shift = 0 ∧ s_rep.acc = 0 ∧ s_rep.err = s.err ∧
          s_rep.curLinkIdx = s.curLinkIdx ∧ s_rep.slots = s.slots ∧
          storeOf s_rep = applyRepBytesStore s.target p1 val (storeOf s) := by
        dsimp only [s_rep, applyRepBytesStore, storeOf, s0]
        split_ifs <;> simp
      obtain ⟨hp_r, hce_r, hctx_r, hmd_r, hms_r, hgd_r, hgs_r, hmo_r, hsh_r, hac_r,
        her_r, hcli_r, hsl_r, hst_r⟩ := hrep_parts
      refine ⟨inv_of_reset (by rw [hp_r, hce_r]; omega) (by rw [hce_r]; exact he_le)
        (by rw [hmd_r, hms_r, her_r, hctx_r, hce_r]; exact hinv.stk_wf)
        (by rw [her_r, hctx_r, hcli_r, hsl_r, hms_r]; exact hinv.side_wf)
        (by rw [hgd_r, hgs_r, hmd_r]; exact hinv.grp_wf)
        (by rw [hmo_r]; decide) (fun h3 => by rw [hmo_r] at h3; omega)
        hsh_r hac_r (by rw [her_r]; exact herr0) (by rw [hst_r]; exact hwf1)
        (by rw [hst_r, hlc1, hp_r]; omega),
        by unfold spqrMMeasure; rw [hp_r, hmd_r]; omega, ?_⟩
      unfold evalSpqrM
      rw [her_r, hmo_r, hsh_r, hmd_r, hgs_r, hp_r, hms_r, hctx_r, hcli_r, hce_r, hst_r]
      simp [herr0, hgs_nil, runWithGroups]

private theorem evalSpqrM_at_end_bad (bs : Bytes) {s : SpqrMState}
    (hinv : SpqrMInv bs.length s) (hend : s.pos = s.curEnd)
    (hbad : s.err ≠ 0 ∨ s.shift ≠ 0 ∨ s.mode ≠ 0 ∨ s.grpDepth ≠ 0) :
    evalSpqrM bs s = none := by
  unfold evalSpqrM
  by_cases herr : s.err ≠ 0
  · simp [herr]
  · simp only [herr, ↓reduceIte]
    have hnil : subSlice bs s.pos s.curEnd = [] := subSlice_nil bs (by omega)
    obtain ⟨vi, hvi9, _, _⟩ := hinv.shf_wf
    obtain ⟨f, hf⟩ : ∃ f, 10 - s.shift / 7 = f + 1 := ⟨9 - s.shift / 7, by omega⟩
    by_cases hm0 : s.mode = 0
    · rw [ite_eq_left hm0]
      by_cases hs0 : s.shift = 0
      · rw [ite_eq_left hs0]
        have hgd : s.grpDepth ≠ 0 := by rcases hbad with h | h | h | h <;> omega
        cases hgs : s.grpStk with
        | nil => have := hinv.grp_wf.1; simp [hgs] at this; exact absurd this hgd
        | cons g gs => dsimp only [runWithGroups]; rw [hnil]; simp [skipGroupLoop, Except.toOption]
      · rw [ite_eq_right hs0, hnil]; unfold decodeKeyFrom; rw [hf]; simp [decodeVarintAux, Except.toOption]
    · rw [ite_eq_right hm0, hnil, hf]; simp [decodeVarintAux, Except.toOption]

private theorem spqrMStep_preserves (bs : Bytes) {s : SpqrMState}
    (hinv : SpqrMInv bs.length s)
    (hact : s.pos < s.curEnd ∨ 0 < s.msgDepth) :
    let s' := spqrMStep bs bs.length s
    SpqrMInv bs.length s' ∧
    spqrMMeasure bs.length s' < spqrMMeasure bs.length s ∧
    evalSpqrM bs s' = evalSpqrM bs s := by
  dsimp only
  have herr0 : s.err = 0 := by
    by_contra hne; obtain ⟨hp, hce, hmd, _⟩ := hinv.err_wf.2 hne; omega
  have he_le : s.curEnd ≤ bs.length := hinv.pos_le.2
  by_cases hpos : s.pos < s.curEnd
  · obtain ⟨vi, hvi9, hsh_vi, hvi0_acc⟩ := hinv.shf_wf
    have hdiv7 : s.shift / 7 = vi := by rw [hsh_vi]; omega
    set b8 := bs.getD s.pos 0#8; set p1 := s.pos + 1; set tl := subSlice bs p1 s.curEnd
    have hslice_cons : subSlice bs s.pos s.curEnd = b8 :: tl := subSlice_cons he_le hpos
    have hp1_le : p1 ≤ s.curEnd := by omega
    have htl_len : s.curEnd - tl.length = p1 := by rw [subSlice_length he_le hp1_le]; omega
    have hfail_cur := spqrMFail_spec bs
      ⟨hinv.grp_wf.1, by have := hinv.grp_wf.2.1; omega, hinv.grp_wf.2.2⟩
      hinv.store_wf (le_trans hinv.cost_le (le_trans hinv.pos_le.1 he_le))
    have hmeas_pos : 0 < spqrMMeasure bs.length s := by unfold spqrMMeasure; omega
    have heval_rhs : evalSpqrM bs s =
        if s.mode = 0 then
          match decodeKeyFrom vi (BitVec.ofNat 64 s.acc) (b8 :: tl) with
          | none => none
          | some ((tagBV, wt), rest) => dispatchKeyM bs s (s.curEnd - rest.length) tagBV wt
        else
          match (decodeVarintAux (10 - vi) vi (BitVec.ofNat 64 s.acc) (b8 :: tl)).toOption with
          | none => none
          | some (valBV, rest) => dispatchValM bs s (s.curEnd - rest.length) valBV := by
      unfold evalSpqrM; simp only [herr0, ne_eq, not_true_eq_false, ↓reduceIte, hdiv7]
      by_cases hm0 : s.mode = 0
      · rw [ite_eq_left hm0, ite_eq_left hm0]
        by_cases hs0 : s.shift = 0
        · rw [ite_eq_left hs0]; obtain rfl : vi = 0 := by omega
          rw [hvi0_acc rfl, ← hslice_cons]; exact runWithGroups_start_eq bs s he_le hpos hinv.grp_wf
        · rw [ite_eq_right hs0, hslice_cons]
      · rw [ite_eq_right hm0, ite_eq_right hm0, hslice_cons]
    rw [heval_rhs]; unfold spqrMStep; rw [ite_eq_left hpos]
    change SpqrMInv bs.length (
      if b8.toNat < 128 then
        if s.shift = 0 then
          if s.mode = 0 then spqrFinishKey bs.length p1 b8.toNat s
          else spqrFinishVal bs.length p1 b8.toNat s
        else if s.shift = 63 ∧ 1 < b8.toNat then spqrMFail bs.length s
        else
          let val := s.acc ||| (b8.toNat <<< s.shift)
          if s.mode = 0 then spqrFinishKey bs.length p1 val s
          else spqrFinishVal bs.length p1 val s
      else if s.shift = 63 then spqrMFail bs.length s
      else { s with pos := p1, acc := s.acc ||| ((b8.toNat &&& 127) <<< s.shift),
                    shift := s.shift + 7 }) ∧ _
    have hfin : ∀ val : Nat, val < 2 ^ 64 →
        (decodeVarintAux (10 - vi) vi (BitVec.ofNat 64 s.acc) (b8 :: tl)).toOption =
          some (BitVec.ofNat 64 val, tl) →
        let s' := if s.mode = 0 then spqrFinishKey bs.length p1 val s else spqrFinishVal bs.length p1 val s
        SpqrMInv bs.length s' ∧ spqrMMeasure bs.length s' < spqrMMeasure bs.length s ∧
        evalSpqrM bs s' =
          if s.mode = 0 then
            match decodeKeyFrom vi (BitVec.ofNat 64 s.acc) (b8 :: tl) with
            | none => none
            | some ((tagBV, wt), rest) => dispatchKeyM bs s (s.curEnd - rest.length) tagBV wt
          else
            match (decodeVarintAux (10 - vi) vi (BitVec.ofNat 64 s.acc) (b8 :: tl)).toOption with
            | none => none
            | some (valBV, rest) => dispatchValM bs s (s.curEnd - rest.length) valBV := by
      intro val hval hdv; dsimp only
      by_cases hm0 : s.mode = 0
      · rw [ite_eq_left hm0, ite_eq_left hm0]; unfold decodeKeyFrom; rw [hdv]; dsimp only
        obtain ⟨h1, h2, h3⟩ := finishKey_step bs (p1 := p1) (key := val) (by omega) hp1_le hval hinv herr0
        refine ⟨h1, h2, ?_⟩; rw [h3]
        by_cases hgt : BitVec.ofNat 64 val > 0xffffffff#64
        · rw [ite_eq_left hgt, ite_eq_left hgt]
        · rw [ite_eq_right hgt, ite_eq_right hgt]
          cases WireType.ofU64? (BitVec.ofNat 64 val &&& 0x7#64) with
          | none => rfl
          | some wt => dsimp only; split_ifs <;> simp [htl_len]
      · rw [ite_eq_right hm0, ite_eq_right hm0, hdv]; dsimp only; rw [htl_len]
        exact finishVal_step bs (by omega) hp1_le hval hinv herr0 hm0
    have hdv_step := decodeVarintAux_step hvi9 hinv.acc_lt b8 tl
    by_cases hb128 : b8.toNat < 128
    · rw [ite_eq_left hb128]; rw [ite_eq_left hb128] at hdv_step
      by_cases hs0 : s.shift = 0
      · rw [ite_eq_left hs0]; obtain rfl : vi = 0 := by omega
        rw [ite_eq_right (by omega : ¬ (0 = 9 ∧ 1 < b8.toNat)),
          show s.acc ||| (b8.toNat <<< (0 * 7)) = b8.toNat by rw [hvi0_acc rfl]; simp] at hdv_step
        exact hfin b8.toNat (by omega) hdv_step
      · rw [ite_eq_right hs0]
        by_cases hs63b : s.shift = 63 ∧ 1 < b8.toNat
        · rw [ite_eq_left hs63b]; rw [ite_eq_left (⟨by omega, hs63b.2⟩ : vi = 9 ∧ 1 < b8.toNat)] at hdv_step
          refine ⟨hfail_cur.1, by rw [hfail_cur.2.1]; exact hmeas_pos, ?_⟩
          rw [hfail_cur.2.2]; split_ifs <;> simp [decodeKeyFrom, hdv_step]
        · rw [ite_eq_right hs63b]
          rw [ite_eq_right (by omega : ¬ (vi = 9 ∧ 1 < b8.toNat)), ← hsh_vi] at hdv_step
          have hval_lt : s.acc ||| (b8.toNat <<< s.shift) < 2 ^ 64 := by
            rw [hsh_vi]
            by_cases h9 : vi = 9
            · subst h9; exact (bv64_or_tenth hinv.acc_lt (by omega)).2
            · have h7f : b8.toNat &&& 127 = b8.toNat := by
                rw [show (127 : Nat) = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hb128]
              have := (bv64_or_chunk (vi := vi) (b := b8.toNat) hinv.acc_lt (by omega)).2; rwa [h7f] at this
          exact hfin _ hval_lt hdv_step
    · rw [ite_eq_right hb128]; rw [ite_eq_right hb128] at hdv_step
      by_cases hs63 : s.shift = 63
      · rw [ite_eq_left hs63]; rw [ite_eq_left (by omega : vi = 9)] at hdv_step
        refine ⟨hfail_cur.1, by rw [hfail_cur.2.1]; exact hmeas_pos, ?_⟩
        rw [hfail_cur.2.2]; split_ifs <;> simp [decodeKeyFrom, hdv_step]
      · rw [ite_eq_right hs63]; rw [ite_eq_right (by omega : vi ≠ 9)] at hdv_step
        have hor_lt := (bv64_or_chunk (vi := vi) (b := b8.toNat) hinv.acc_lt (by omega)).2
        rw [← hsh_vi] at hor_lt hdv_step
        refine ⟨⟨⟨hp1_le, he_le⟩, hinv.stk_wf, hinv.side_wf, hinv.grp_wf, hinv.mode_wf,
          ⟨vi + 1, by omega, by dsimp only; omega, fun h => by omega⟩,
          hor_lt, ⟨hinv.err_wf.1, fun h => absurd herr0 h⟩, hinv.store_wf,
          le_trans hinv.cost_le (Nat.le_succ s.pos)⟩,
          by unfold spqrMMeasure; dsimp only; omega, ?_⟩
        unfold evalSpqrM
        simp only [herr0, ne_eq, not_true_eq_false, ↓reduceIte,
          show s.shift + 7 ≠ 0 by omega, show (s.shift + 7) / 7 = vi + 1 by omega]
        by_cases hm0 : s.mode = 0
        · rw [ite_eq_left hm0, ite_eq_left hm0]; unfold decodeKeyFrom; rw [hdv_step]; rfl
        · rw [ite_eq_right hm0, ite_eq_right hm0, hdv_step]; rfl
  · -- Submessage pop
    have hend : s.pos = s.curEnd := by have := hinv.pos_le.1; omega
    have hmd_pos : 0 < s.msgDepth := by rcases hact with h | h; exact absurd h hpos; exact h
    unfold spqrMStep; rw [ite_eq_right hpos]
    by_cases hclean : s.shift = 0 ∧ s.mode = 0 ∧ s.grpDepth = 0
    · rw [ite_eq_left hclean]; obtain ⟨hs0, hm0, hgd0⟩ := hclean
      have hgs_nil : s.grpStk = [] := List.eq_nil_of_length_eq_zero (by rw [← hinv.grp_wf.1]; exact hgd0)
      obtain ⟨⟨pCtx, pEnd⟩, ms, hms⟩ : ∃ pf ms, s.msgStk = pf :: ms := by
        cases hst : s.msgStk with
        | nil => have := hinv.stk_wf.1; simp [hst] at this; omega
        | cons pf ms => exact ⟨pf, ms, rfl⟩
      have hstk_wf := hinv.stk_wf.2 herr0; rw [hms] at hstk_wf
      obtain ⟨hp_edge, hce_pe, hwf_ms⟩ := hstk_wf
      have hpe_top : pEnd ≤ bs.length := (ctxStackWF_props hwf_ms).2.1
      have hside_cur := hinv.side_wf herr0; rw [hms] at hside_cur
      have hside_pop : CtxSideInv pCtx s.curLinkIdx (s.slots 81) ms := by
        refine ⟨fun h => hside_cur.1 ?_, fun h => hside_cur.2 ?_⟩
        · rcases h with rfl | rfl | rfl | ⟨e, he⟩
          · exact Or.inr (Or.inr (Or.inr ⟨pEnd, by simp⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨pEnd, by rcases hp_edge with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨pEnd, by rcases hp_edge with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨e, List.mem_cons_of_mem _ he⟩))
        · rcases h with rfl | rfl | rfl | rfl | rfl | ⟨e, he⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨pEnd, by simp⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rcases hp_edge with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h13⟩ <;> omega)))))
          · rcases hp_edge with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
          · rcases hp_edge with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
          · rcases hp_edge with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e, List.mem_cons_of_mem _ he⟩))))
      dsimp only; simp only [hms, List.headD_cons, List.tail_cons, ite_eq_left hpe_top]
      change SpqrMInv bs.length
        { s with ctx := pCtx, curEnd := pEnd, msgDepth := s.msgDepth - 1, msgStk := ms } ∧ _
      have hlen_ms : s.msgDepth = ms.length + 1 := by
        have h1 := hinv.stk_wf.1; rw [hms, List.length_cons] at h1; exact h1
      refine ⟨⟨⟨by dsimp only; omega, hpe_top⟩, ⟨by dsimp only; omega, fun _ => hwf_ms⟩,
        fun _ => hside_pop, ⟨hinv.grp_wf.1, by have := hinv.grp_wf.2.1; dsimp only; omega, hinv.grp_wf.2.2⟩,
        ⟨by dsimp only; rw [hm0]; decide, fun _ h3 => by dsimp only at h3; rw [hm0] at h3; omega⟩,
        hinv.shf_wf, hinv.acc_lt, ⟨hinv.err_wf.1, fun h => absurd herr0 h⟩, hinv.store_wf, hinv.cost_le⟩,
        by unfold spqrMMeasure; dsimp only; omega, ?_⟩
      simp only [evalSpqrM, herr0, ne_eq, not_true_eq_false, ↓reduceIte, hm0, hs0,
        hgs_nil, runWithGroups, hms, runMsgStk, hend, flatCtx,
        flatLoopOn_done _ _ _ _ _ _ _ (Nat.lt_irrefl _)]; rfl
    · rw [ite_eq_right hclean]
      have hfail := spqrMFail_spec bs
        ⟨hinv.grp_wf.1, by have := hinv.grp_wf.2.1; omega, hinv.grp_wf.2.2⟩
        hinv.store_wf (le_trans hinv.cost_le (le_trans hinv.pos_le.1 he_le))
      have hbad : s.err ≠ 0 ∨ s.shift ≠ 0 ∨ s.mode ≠ 0 ∨ s.grpDepth ≠ 0 := by omega
      exact ⟨hfail.1, by rw [hfail.2.1]; unfold spqrMMeasure; omega,
        by rw [hfail.2.2, evalSpqrM_at_end_bad bs hinv hend hbad]⟩

private theorem spqrMRunAux_spec (bs : Bytes) :
    ∀ (fuel : Nat) (s : SpqrMState),
      SpqrMInv bs.length s →
      spqrMMeasure bs.length s ≤ fuel →
      let sf := spqrMRunAux bs bs.length fuel s
      SpqrMInv bs.length sf ∧
      sf.pos = sf.curEnd ∧
      sf.msgDepth = 0 ∧
      evalSpqrM bs sf = evalSpqrM bs s
  | 0, s, hinv, hmeas => by
    dsimp only [spqrMRunAux]
    have hnact : ¬ (s.pos < s.curEnd ∨ 0 < s.msgDepth) := by
      unfold spqrMMeasure at hmeas
      have := hinv.pos_le.2
      omega
    exact ⟨hinv, by have := hinv.pos_le.1; omega, by omega, rfl⟩
  | fuel + 1, s, hinv, hmeas => by
    dsimp only [spqrMRunAux]
    by_cases hact : s.pos < s.curEnd ∨ 0 < s.msgDepth
    · rw [ite_eq_left hact]
      obtain ⟨hinv1, hlt1, heval1⟩ := spqrMStep_preserves bs hinv hact
      obtain ⟨hinv2, hend2, hmd2, heval2⟩ :=
        spqrMRunAux_spec bs fuel (spqrMStep bs bs.length s) hinv1 (by omega)
      exact ⟨hinv2, hend2, hmd2, heval2.trans heval1⟩
    · rw [ite_eq_right hact]
      exact ⟨hinv, by have := hinv.pos_le.1; omega, by omega, rfl⟩

private theorem spqrMInit_inv (n : Nat) : SpqrMInv n (spqrMInit n) := by
  dsimp only [spqrMInit]
  refine ⟨⟨Nat.zero_le _, le_rfl⟩, ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩,
    fun _ => ⟨fun h => by simp at h, fun h => by simp at h⟩,
    ⟨rfl, Nat.zero_le 100, fun _ h => by simp at h⟩,
    ⟨Nat.zero_le 8, fun _ h3 => by dsimp only at h3; omega⟩,
    ⟨0, by decide, rfl, fun _ => rfl⟩,
    by norm_num,
    ⟨Nat.zero_le 1, fun h => absurd rfl h⟩,
    ?_, by simp [storeOf, listCost]⟩
  unfold SpqrStoreWF
  dsimp only [storeOf]
  exact ⟨by decide, by omega, by norm_num, by norm_num, by decide, by norm_num, by norm_num,
    by decide, by norm_num, by norm_num, by omega, by norm_num, by decide, by norm_num,
    by norm_num, by decide,
    fun _ _ => ⟨by decide, by norm_num, by omega, by omega⟩,
    by decide, by decide, fun _ => ⟨rfl, rfl, rfl⟩, by decide, by norm_num,
    by decide, by omega, by omega, by omega, by omega, by omega,
    fun _ => rfl, fun _ => rfl, fun _ => rfl,
    by decide, fun _ => rfl, by norm_num,
    fun _ h => by simp at h, fun _ h => by simp at h,
    by decide, fun _ => rfl, by norm_num, by norm_num,
    fun _ h => by simp at h, by decide⟩

theorem spqrMDecode_eq_flatCtx (bs : Bytes) :
    spqrMDecode bs = ((flatCtx 5 bs 0 0 0 bs.length {}).map Prod.snd).map FlatStore.toFlat ∧
    (∀ st, spqrMDecode bs = some st → st.Valid bs.length) := by
  have hmeas0 : spqrMMeasure bs.length (spqrMInit bs.length) ≤ 6 * bs.length := by
    simp [spqrMMeasure, spqrMInit]
  obtain ⟨hinv, hend, hmd0, heval⟩ :=
    spqrMRunAux_spec bs (6 * bs.length) (spqrMInit bs.length) (spqrMInit_inv bs.length) hmeas0
  set sf := spqrMRunAux bs bs.length (6 * bs.length) (spqrMInit bs.length)
  have hinit_eval : evalSpqrM bs (spqrMInit bs.length) =
      (flatCtx 5 bs 0 0 0 bs.length {}).map Prod.snd := by
    rfl
  rw [hinit_eval] at heval
  have hms_nil : sf.msgStk = [] :=
    List.eq_nil_of_length_eq_zero (by rw [← hinv.stk_wf.1]; exact hmd0)
  have hdec_eq : spqrMDecode bs =
      if sf.err = 0 ∧ sf.shift = 0 ∧ sf.mode = 0 ∧ sf.grpDepth = 0 ∧ sf.msgDepth = 0 ∧
        sf.pos = bs.length then some (storeOf sf).toFlat else none := rfl
  rw [hdec_eq]
  by_cases hok : sf.err = 0 ∧ sf.shift = 0 ∧ sf.mode = 0 ∧ sf.grpDepth = 0
  · obtain ⟨herr0, hs0, hm0, hgd0⟩ := hok
    have hstk0 := hinv.stk_wf.2 herr0
    rw [hms_nil] at hstk0
    obtain ⟨hctx0, hce_n⟩ := hstk0
    have hpos_n : sf.pos = bs.length := by omega
    have hcond : sf.err = 0 ∧ sf.shift = 0 ∧ sf.mode = 0 ∧ sf.grpDepth = 0 ∧
        sf.msgDepth = 0 ∧ sf.pos = bs.length := ⟨herr0, hs0, hm0, hgd0, hmd0, hpos_n⟩
    rw [ite_eq_left hcond]
    have hgs_nil : sf.grpStk = [] :=
      List.eq_nil_of_length_eq_zero (by rw [← hinv.grp_wf.1]; exact hgd0)
    have hsf_eval : evalSpqrM bs sf = some (storeOf sf) := by
      simp [evalSpqrM, herr0, hm0, hs0, hgs_nil, runWithGroups, hms_nil, runMsgStk,
        hctx0, hpos_n, hce_n, flatCtx, flatLoopOn_done _ _ _ _ _ _ _ (Nat.lt_irrefl _)]
    rw [hsf_eval] at heval
    refine ⟨by rw [← heval]; rfl, fun st hst => ?_⟩
    injection hst with hst'
    rw [← hst']
    exact toFlat_valid_of_storeWF hinv.store_wf (by rw [← hpos_n]; exact hinv.cost_le)
  · have hcond_f : ¬ (sf.err = 0 ∧ sf.shift = 0 ∧ sf.mode = 0 ∧ sf.grpDepth = 0 ∧
        sf.msgDepth = 0 ∧ sf.pos = bs.length) := fun h => hok ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    rw [ite_eq_right hcond_f]
    have hbad : sf.err ≠ 0 ∨ sf.shift ≠ 0 ∨ sf.mode ≠ 0 ∨ sf.grpDepth ≠ 0 := by
      by_cases h1 : sf.err = 0
      · by_cases h2 : sf.shift = 0
        · by_cases h3 : sf.mode = 0
          · by_cases h4 : sf.grpDepth = 0
            · exact absurd ⟨h1, h2, h3, h4⟩ hok
            · exact Or.inr (Or.inr (Or.inr h4))
          · exact Or.inr (Or.inr (Or.inl h3))
        · exact Or.inr (Or.inl h2)
      · exact Or.inl h1
    have hsf_none : evalSpqrM bs sf = none := evalSpqrM_at_end_bad bs hinv hend hbad
    rw [hsf_none] at heval
    exact ⟨by rw [← heval]; rfl, fun _ h => by cases h⟩

end StageA

/-! ## 4. Stage B: Equivalence of `flatCtx` with `LibsignalSpqrV1.Proto` & `spqrSplitEval` -/

section StageB

private theorem tag_beq_iff {tagBV : BitVec 32} {k : Nat} (hk : k < 2 ^ 32) :
    (tagBV == BitVec.ofNat 32 k) = true ↔ tagBV.toNat = k := by
  rw [beq_iff_eq]
  constructor
  · intro h; rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
  · intro h; apply BitVec.eq_of_toNat_eq; rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]

private theorem bv32_mod_eq_truncate (v : BitVec 64) :
    BitVec.ofNat 32 (v.toNat % 2 ^ 32) = v.truncate 32 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofNat, BitVec.toNat_setWidth]

private theorem bool_slot_eq_bne (v : BitVec 64) :
    decide ((if v.toNat = 0 then (0 : Nat) else 1) = 1) = (v != 0#64) := by
  by_cases h0 : v.toNat = 0
  · have hv0 : v = 0#64 := BitVec.eq_of_toNat_eq (by simpa using h0)
    subst hv0; rfl
  · have hv0 : (v != 0#64) = true := by
      rw [bne_iff_ne]; intro heq; subst heq; exact h0 rfl
    rw [ite_eq_right h0, hv0]; decide

private theorem sliceRef_zero_bytes (bs : Bytes) (p : Nat) :
    ({ pos := p, len := 0 } : SliceRef).bytes bs = [] := by
  simp [SliceRef.bytes]

private theorem encodeBytesField_nil (tag : BitVec 32) :
    encodeBytesField tag [] = [] := rfl

private theorem encodeMessage_comp_id {M : Type} (f : M → Bytes) (tag : BitVec 32) (m : M) :
    encodeMessage f tag m = encodeMessage id tag (f m) := rfl

private theorem encodeOptMessage_eq_if {M : Type} (f : M → Bytes) (tag : BitVec 32)
    (p : Nat) (m : M) :
    encodeOptMessage f tag (if p = 1 then some m else none) =
      if p = 1 then encodeMessage id tag (f m) else [] := by
  by_cases hp : p = 1 <;> simp [hp, encodeOptMessage, encodeMessage]

/-! ### 4.1 Length-monotonicity (`mf_len_le`) for all `Proto` field and message mergers -/

private theorem checkWireType_toOption (e a : WireType) :
    (checkWireType e a).toOption = if a == e then some () else none := by
  unfold checkWireType
  by_cases h : e == a
  · rw [beq_iff_eq] at h; subst h; simp [Except.toOption]
  · have hne : (e != a) = true := by simpa [bne_iff_ne, beq_iff_eq] using h
    have hae : (a == e) = false := by
      rw [beq_eq_false_iff_ne]; intro heq; subst heq; simp at h
    simp [hne, hae, Except.toOption]

private theorem mergeUint32_toOption (wt : WireType) (s : Bytes) :
    (mergeUint32 wt s).toOption =
      if wt == .varint then
        match (decodeVarint s).toOption with
        | none => none
        | some (v, r) => some (v.truncate 32, r)
      else none := by
  unfold mergeUint32
  rw [except_bind_toOption, checkWireType_toOption]
  by_cases hw : (wt == .varint) = true
  · simp only [hw, ↓reduceIte, Option.bind, except_bind_toOption]
    cases (decodeVarint s).toOption with
    | none => rfl
    | some pr => rcases pr with ⟨_, _⟩; rfl
  · simp [hw]

private theorem mergeInt32_eq_mergeUint32 : @mergeInt32 = @mergeUint32 := rfl

private theorem mergeUint64_toOption (wt : WireType) (s : Bytes) :
    (mergeUint64 wt s).toOption =
      if wt == .varint then (decodeVarint s).toOption else none := by
  unfold mergeUint64
  rw [except_bind_toOption, checkWireType_toOption]
  by_cases hw : (wt == .varint) = true <;> simp [hw]

private theorem mergeBool_toOption (wt : WireType) (s : Bytes) :
    (mergeBool wt s).toOption =
      if wt == .varint then
        match (decodeVarint s).toOption with
        | none => none
        | some (v, r) => some (v != 0#64, r)
      else none := by
  unfold mergeBool
  rw [except_bind_toOption, checkWireType_toOption]
  by_cases hw : (wt == .varint) = true
  · simp only [hw, ↓reduceIte, Option.bind, except_bind_toOption]
    cases (decodeVarint s).toOption with
    | none => rfl
    | some pr => rcases pr with ⟨_, _⟩; rfl
  · simp [hw]

private theorem mergeBytes_toOption (wt : WireType) (s : Bytes) :
    (mergeBytes wt s).toOption =
      if wt == .lengthDelimited then
        match (decodeVarint s).toOption with
        | none => none
        | some (lenBV, r0) =>
          if r0.length < lenBV.toNat then none
          else some (r0.take lenBV.toNat, r0.drop lenBV.toNat)
      else none := by
  unfold mergeBytes
  rw [except_bind_toOption, checkWireType_toOption]
  by_cases hw : (wt == .lengthDelimited) = true
  · simp only [hw, ↓reduceIte, Option.bind, except_bind_toOption]
    cases (decodeVarint s).toOption with
    | none => rfl
    | some pr =>
      rcases pr with ⟨lenBV, r0⟩
      dsimp only [Option.bind]
      exact takeExact_toOption lenBV.toNat r0
  · simp [hw]

private theorem mergeRepeatedBytes_toOption (wt : WireType) (vals : List Bytes) (s : Bytes) :
    (mergeRepeatedBytes wt vals s).toOption =
      match (mergeBytes wt s).toOption with
      | none => none
      | some (b, r) => some (vals ++ [b], r) := by
  unfold mergeRepeatedBytes
  rw [except_bind_toOption]
  cases (mergeBytes wt s).toOption with
  | none => rfl
  | some pr => rcases pr with ⟨_, _⟩; rfl

private theorem mergeMessage_toOption {M : Type}
    (mf : M → BitVec 32 → WireType → Bytes → Nat → Except DecodeErr (M × Bytes))
    (wt : WireType) (m0 : M) (s : Bytes) (d : Nat) :
    (mergeMessage mf wt m0 s d).toOption =
      if wt == .lengthDelimited then
        match d with
        | 0 => none
        | d' + 1 =>
          match (decodeVarint s).toOption with
          | none => none
          | some (lenBV, r0) =>
            if r0.length < lenBV.toNat then none
            else
              let sub := r0.take lenBV.toNat
              match (mergeFieldsLoop mf sub.length m0 sub d').toOption with
              | none => none
              | some m' => some (m', r0.drop lenBV.toNat)
      else none := by
  unfold mergeMessage
  rw [except_bind_toOption, checkWireType_toOption]
  by_cases hw : (wt == .lengthDelimited) = true
  · simp only [hw, ↓reduceIte, Option.bind]
    cases d with
    | zero => rfl
    | succ d' =>
      rw [except_bind_toOption]
      cases (decodeVarint s).toOption with
      | none => rfl
      | some pr =>
        rcases pr with ⟨lenBV, r0⟩
        dsimp only [Option.bind]
        rw [except_bind_toOption, takeExact_toOption]
        by_cases hlt : r0.length < lenBV.toNat
        · simp [hlt]
        · simp only [hlt, ↓reduceIte, Option.bind, except_bind_toOption]
          cases (mergeFieldsLoop mf (r0.take lenBV.toNat).length m0 (r0.take lenBV.toNat) d').toOption
            <;> rfl
  · simp [hw]

private theorem mergeUint32_len_le {wt : WireType} {b r : Bytes} {v : BitVec 32}
    (h : (mergeUint32 wt b).toOption = some (v, r)) : r.length ≤ b.length := by
  rw [mergeUint32_toOption] at h
  split_ifs at h with hw
  cases hdv : (decodeVarint b).toOption with
  | none => simp [hdv] at h
  | some pr =>
    rcases pr with ⟨_, r0⟩
    rw [hdv] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]; exact Nat.le_of_lt (decodeVarint_length_lt hdv)

private theorem mergeUint64_len_le {wt : WireType} {b r : Bytes} {v : BitVec 64}
    (h : (mergeUint64 wt b).toOption = some (v, r)) : r.length ≤ b.length := by
  rw [mergeUint64_toOption] at h
  split_ifs at h with hw
  exact Nat.le_of_lt (decodeVarint_length_lt h)

private theorem mergeBool_len_le {wt : WireType} {b r : Bytes} {v : Bool}
    (h : (mergeBool wt b).toOption = some (v, r)) : r.length ≤ b.length := by
  rw [mergeBool_toOption] at h
  split_ifs at h with hw
  cases hdv : (decodeVarint b).toOption with
  | none => simp [hdv] at h
  | some pr =>
    rcases pr with ⟨_, r0⟩
    rw [hdv] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]; exact Nat.le_of_lt (decodeVarint_length_lt hdv)

private theorem mergeBytes_len_le {wt : WireType} {b v r : Bytes}
    (h : (mergeBytes wt b).toOption = some (v, r)) : r.length ≤ b.length := by
  rw [mergeBytes_toOption] at h
  split_ifs at h with hw
  cases hdv : (decodeVarint b).toOption with
  | none => simp [hdv] at h
  | some pr =>
    rcases pr with ⟨lenBV, r0⟩
    rw [hdv] at h; dsimp only at h
    split_ifs at h with hlt
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    have h1 := decodeVarint_length_lt hdv
    rw [← h.2, List.length_drop]; omega

private theorem mergeRepeatedBytes_len_le {wt : WireType} {vals v : List Bytes} {b r : Bytes}
    (h : (mergeRepeatedBytes wt vals b).toOption = some (v, r)) : r.length ≤ b.length := by
  rw [mergeRepeatedBytes_toOption] at h
  cases hmb : (mergeBytes wt b).toOption with
  | none => simp [hmb] at h
  | some pr =>
    rcases pr with ⟨_, r0⟩
    rw [hmb] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]; exact mergeBytes_len_le hmb

private theorem mergeMessage_len_le {M : Type}
    {mf : M → BitVec 32 → WireType → Bytes → Nat → Except DecodeErr (M × Bytes)}
    {wt : WireType} {m0 m' : M} {b r : Bytes} {d : Nat}
    (h : (mergeMessage mf wt m0 b d).toOption = some (m', r)) : r.length ≤ b.length := by
  rw [mergeMessage_toOption] at h
  split_ifs at h with hw
  cases d with
  | zero => simp at h
  | succ d' =>
    dsimp only at h
    cases hdv : (decodeVarint b).toOption with
    | none => simp [hdv] at h
    | some pr =>
      rcases pr with ⟨lenBV, r0⟩
      rw [hdv] at h; dsimp only at h
      set sub := r0.take lenBV.toNat
      by_cases hlt : r0.length < lenBV.toNat
      · simp [hlt] at h
      · rw [ite_eq_right hlt] at h
        cases hm : (mergeFieldsLoop mf sub.length m0 sub d').toOption with
        | none => rw [hm] at h; cases h
        | some mv =>
          rw [hm] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
          have h1 := decodeVarint_length_lt hdv
          rw [← h.2, List.length_drop]; omega

private theorem mf_bind_len_le {A M : Type} {x : Except DecodeErr (A × Bytes)}
    {k : A × Bytes → Except DecodeErr (M × Bytes)} {m' : M} {b r : Bytes}
    (h : (x >>= k).toOption = some (m', r))
    (hlen : ∀ a r0, x.toOption = some (a, r0) → r0.length ≤ b.length)
    (hk : ∀ a r0, ∃ m1, k (a, r0) = .ok (m1, r0)) :
    r.length ≤ b.length := by
  rw [except_bind_toOption] at h
  cases hx : x.toOption with
  | none => simp [hx] at h
  | some pr =>
    rcases pr with ⟨a, r0⟩
    obtain ⟨m1, hm1⟩ := hk a r0
    rw [hx, Option.bind_some, hm1] at h
    simp only [Except.toOption, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]; exact hlen a r0 hx

private theorem skip_bind_len_le {M : Type} {wt : WireType} {tag : BitVec 32}
    {b r : Bytes} {d : Nat} {m m' : M}
    (h : (skipField wt tag b d >>= fun bs' => .ok (m, bs')).toOption = some (m', r)) :
    r.length ≤ b.length := by
  rw [except_bind_toOption] at h
  cases hx : (skipField wt tag b d).toOption with
  | none => simp [hx] at h
  | some r0 =>
    rw [hx] at h
    simp only [Option.bind, Except.toOption, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]; exact skipField_length_le hx

private theorem mergeOptMessage_toOption {M : Type} [Inhabited M]
    (mf : M → BitVec 32 → WireType → Bytes → Nat → Except DecodeErr (M × Bytes))
    (wt : WireType) (opt : Option M) (s : Bytes) (d : Nat) :
    (mergeOptMessage mf wt opt s d).toOption =
      ((mergeMessage mf wt (opt.getD default) s d).toOption).map (fun (m', r) => (some m', r)) := by
  unfold mergeOptMessage
  rw [except_bind_toOption]
  cases (mergeMessage mf wt (opt.getD default) s d).toOption with
  | none => rfl
  | some pr => rcases pr with ⟨_, _⟩; rfl

private theorem mergeRepeatedMessage_toOption {M : Type} [Inhabited M]
    (mf : M → BitVec 32 → WireType → Bytes → Nat → Except DecodeErr (M × Bytes))
    (wt : WireType) (ms : List M) (s : Bytes) (d : Nat) :
    (mergeRepeatedMessage mf wt ms s d).toOption =
      ((mergeMessage mf wt default s d).toOption).map (fun (m', r) => (ms ++ [m'], r)) := by
  unfold mergeRepeatedMessage
  rw [except_bind_toOption]
  cases (mergeMessage mf wt default s d).toOption with
  | none => rfl
  | some pr => rcases pr with ⟨_, _⟩; rfl

private theorem mergeOptMessage_len_le {M : Type} [Inhabited M]
    {mf : M → BitVec 32 → WireType → Bytes → Nat → Except DecodeErr (M × Bytes)}
    {wt : WireType} {opt opt' : Option M} {b r : Bytes} {d : Nat}
    (h : (mergeOptMessage mf wt opt b d).toOption = some (opt', r)) : r.length ≤ b.length := by
  rw [mergeOptMessage_toOption, Option.map_eq_some_iff] at h
  obtain ⟨⟨_, r0⟩, hm, heq⟩ := h
  simp only [Prod.mk.injEq] at heq
  rw [← heq.2]; exact mergeMessage_len_le hm

private theorem mergeRepeatedMessage_len_le {M : Type} [Inhabited M]
    {mf : M → BitVec 32 → WireType → Bytes → Nat → Except DecodeErr (M × Bytes)}
    {wt : WireType} {ms ms' : List M} {b r : Bytes} {d : Nat}
    (h : (mergeRepeatedMessage mf wt ms b d).toOption = some (ms', r)) : r.length ≤ b.length := by
  rw [mergeRepeatedMessage_toOption, Option.map_eq_some_iff] at h
  obtain ⟨⟨_, r0⟩, hm, heq⟩ := h
  simp only [Prod.mk.injEq] at heq
  rw [← heq.2]; exact mergeMessage_len_le hm

/-! ### 4.2 Generic Loop-Equivalence Engine & Single-Field Step Combinators -/

private theorem flatLoopOn_equiv {M : Type}
    (sub : Nat → Nat → Nat → Nat → FlatStore → Option (Nat × FlatStore))
    (bs : Bytes) (ctx d : Nat)
    (mf : M → BitVec 32 → WireType → Bytes → Nat → Except DecodeErr (M × Bytes))
    (hmf : ∀ m t wt b d m' r, (mf m t wt b d).toOption = some (m', r) → r.length ≤ b.length)
    (Rel : Nat → FlatStore → M → Prop)
    (hstep : ∀ (c p1 curEnd : Nat) (tagBV : BitVec 32) (wt : WireType)
        (fs : FlatStore) (m : M),
      curEnd ≤ bs.length → p1 ≤ curEnd → 1 ≤ tagBV.toNat → tagBV.toNat < 2 ^ 29 →
      Rel c fs m →
      (flatFieldStep sub bs ctx c p1 curEnd tagBV wt fs = none ↔
        (mf m tagBV wt (subSlice bs p1 curEnd) d).toOption = none) ∧
      (∀ p2 c' fs',
        flatFieldStep sub bs ctx c p1 curEnd tagBV wt fs = some (p2, c', fs') →
        ∃ m', (mf m tagBV wt (subSlice bs p1 curEnd) d).toOption =
                some (m', subSlice bs p2 curEnd) ∧
              p2 ≤ curEnd ∧ Rel c' fs' m')) :
    ∀ (rem pos curEnd c : Nat) (fs : FlatStore) (m : M),
      curEnd - pos ≤ rem → curEnd ≤ bs.length → pos ≤ curEnd → Rel c fs m →
      (flatLoopOn sub bs ctx c pos curEnd fs = none ↔
        (mergeFieldsLoop mf (subSlice bs pos curEnd).length m
          (subSlice bs pos curEnd) d).toOption = none) ∧
      (∀ c' fs', flatLoopOn sub bs ctx c pos curEnd fs = some (c', fs') →
        ∃ m', (mergeFieldsLoop mf (subSlice bs pos curEnd).length m
                (subSlice bs pos curEnd) d).toOption = some m' ∧ Rel c' fs' m')
  | 0, pos, curEnd, c, fs, m, hrem, _, hpos_le, hrel => by
    have hnlt : ¬ pos < curEnd := by omega
    have hnil : subSlice bs pos curEnd = [] := subSlice_nil bs (by omega)
    rw [flatLoopOn_done sub bs ctx c pos curEnd fs hnlt, hnil]
    simp only [List.length_nil, mergeFieldsLoop, Except.toOption, Option.some.injEq, Prod.mk.injEq]
    exact ⟨by simp, fun c' fs' ⟨hc, hfs⟩ => ⟨m, rfl, by rw [← hc, ← hfs]; exact hrel⟩⟩
  | rem + 1, pos, curEnd, c, fs, m, hrem, he, hpos_le, hrel => by
    by_cases hpos : pos < curEnd
    · rw [flatLoopOn_step sub bs fs he hpos]
      have hcons := subSlice_cons he hpos
      have hunroll :
          (mergeFieldsLoop mf (subSlice bs pos curEnd).length m
            (subSlice bs pos curEnd) d).toOption =
            match (decodeKey (subSlice bs pos curEnd)).toOption with
            | none => none
            | some ((tag, wt), rest) =>
              match (mf m tag wt rest d).toOption with
              | none => none
              | some (m', rest') => (mergeFieldsLoop mf rest'.length m' rest' d).toOption := by
        conv_lhs => rw [hcons]
        rw [mergeFieldsLoop_unroll mf hmf m (bs.getD pos 0#8) (subSlice bs (pos + 1) curEnd) d,
          ← hcons]
      rw [hunroll]
      cases hdk : (decodeKey (subSlice bs pos curEnd)).toOption with
      | none =>
        exact ⟨by simp, fun _ _ h => by cases h⟩
      | some pr =>
        rcases pr with ⟨⟨tagBV, wt⟩, rest⟩
        obtain ⟨hp1_gt, hp1_le, hrest_eq, htag1, htag29⟩ := decodeKey_slice he hpos_le hdk
        set p1 := curEnd - rest.length
        have hp1_def : curEnd - rest.length = p1 := rfl
        dsimp only
        rw [hp1_def, hrest_eq]
        obtain ⟨hst_none, hst_some⟩ := hstep c p1 curEnd tagBV wt fs m he hp1_le htag1 htag29 hrel
        cases hfs : flatFieldStep sub bs ctx c p1 curEnd tagBV wt fs with
        | none =>
          have hmf_none := hst_none.mp hfs
          rw [hmf_none]
          exact ⟨by simp, fun _ _ h => by cases h⟩
        | some res =>
          rcases res with ⟨p2, c', fs'⟩
          have hp2_gt : pos < p2 := flatFieldStep_pos_gt hp1_gt hfs
          obtain ⟨m', hmf_some, hp2_le, hrel'⟩ := hst_some p2 c' fs' hfs
          rw [hmf_some]; dsimp only
          exact flatLoopOn_equiv sub bs ctx d mf hmf Rel hstep rem p2 curEnd c' fs' m'
            (by omega) he hp2_le hrel'
    · have hnil : subSlice bs pos curEnd = [] := subSlice_nil bs (by omega)
      rw [flatLoopOn_done sub bs ctx c pos curEnd fs hpos, hnil]
      simp only [List.length_nil, mergeFieldsLoop, Except.toOption, Option.some.injEq, Prod.mk.injEq]
      exact ⟨by simp, fun c' fs' ⟨hc, hfs⟩ => ⟨m, rfl, by rw [← hc, ← hfs]; exact hrel⟩⟩

private theorem mergeFieldsLoop_sim {A B : Type}
    (mfA : A → BitVec 32 → WireType → Bytes → Nat → Except DecodeErr (A × Bytes))
    (hmfA : ∀ a t wt s d a' r, (mfA a t wt s d).toOption = some (a', r) → r.length ≤ s.length)
    (mfB : B → BitVec 32 → WireType → Bytes → Nat → Except DecodeErr (B × Bytes))
    (hmfB : ∀ b t wt s d b' r, (mfB b t wt s d).toOption = some (b', r) → r.length ≤ s.length)
    (R : A → B → Prop)
    (hstep : ∀ a b t wt s d, R a b →
      ((mfA a t wt s d).toOption = none ↔ (mfB b t wt s d).toOption = none) ∧
      (∀ a' r, (mfA a t wt s d).toOption = some (a', r) →
        ∃ b', (mfB b t wt s d).toOption = some (b', r) ∧ R a' b')) :
    ∀ (rem : Nat) (s : Bytes), s.length ≤ rem →
      ∀ (a : A) (b : B) (d : Nat), R a b →
        ((mergeFieldsLoop mfA s.length a s d).toOption = none ↔
          (mergeFieldsLoop mfB s.length b s d).toOption = none) ∧
        (∀ a', (mergeFieldsLoop mfA s.length a s d).toOption = some a' →
          ∃ b', (mergeFieldsLoop mfB s.length b s d).toOption = some b' ∧ R a' b')
  | 0, s, hs, a, b, d, hr => by
    have hs0 : s = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hs0
    simp only [List.length_nil, mergeFieldsLoop, Except.toOption, Option.some.injEq]
    exact ⟨by simp, fun a' ha => ⟨b, rfl, by rw [← ha]; exact hr⟩⟩
  | rem + 1, [], _, a, b, d, hr => by
    simp only [List.length_nil, mergeFieldsLoop, Except.toOption, Option.some.injEq]
    exact ⟨by simp, fun a' ha => ⟨b, rfl, by rw [← ha]; exact hr⟩⟩
  | rem + 1, x :: tl, hs, a, b, d, hr => by
    rw [mergeFieldsLoop_unroll mfA hmfA a x tl d, mergeFieldsLoop_unroll mfB hmfB b x tl d]
    cases hdk : (decodeKey (x :: tl)).toOption with
    | none => exact ⟨by simp, fun _ h => by cases h⟩
    | some pr =>
      rcases pr with ⟨⟨t, wt⟩, rest⟩
      have hr_lt := decodeKey_length_lt hdk
      dsimp only
      obtain ⟨hnone, hsome⟩ := hstep a b t wt rest d hr
      cases hma : (mfA a t wt rest d).toOption with
      | none =>
        rw [hnone.mp hma]
        exact ⟨by simp, fun _ h => by cases h⟩
      | some pa =>
        rcases pa with ⟨a', rest'⟩
        have hr'_le := hmfA a t wt rest d a' rest' hma
        obtain ⟨b', hmb, hr'⟩ := hsome a' rest' hma
        rw [hmb]; dsimp only
        exact mergeFieldsLoop_sim mfA hmfA mfB hmfB R hstep rem rest'
          (by simp at hs hr_lt; omega) a' b' d hr'

private abbrev SameLists (a b : FlatStore) : Prop :=
  a.encPtsRev = b.encPtsRev ∧ a.encPolysRev = b.encPolysRev ∧ a.decPtsRev = b.decPtsRev

private theorem SameLists.refl (a : FlatStore) : SameLists a a := ⟨rfl, rfl, rfl⟩
private theorem SameLists.trans {a b c : FlatStore} (h1 : SameLists a b) (h2 : SameLists b c) :
    SameLists a c := ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩

private abbrev StepEquiv {M : Type} (bs : Bytes) (curEnd : Nat)
    (Rel : Nat → FlatStore → M → Prop)
    (lhs : Option (Nat × Nat × FlatStore)) (rhs : Option (M × Bytes)) : Prop :=
  (lhs = none ↔ rhs = none) ∧
  (∀ p2 c' fs', lhs = some (p2, c', fs') →
    ∃ m', rhs = some (m', subSlice bs p2 curEnd) ∧ p2 ≤ curEnd ∧ Rel c' fs' m')

private abbrev LoopEquiv {M : Type} (bs : Bytes) (pos curEnd : Nat)
    (mf : M → BitVec 32 → WireType → Bytes → Nat → Except DecodeErr (M × Bytes))
    (d : Nat) (m0 : M) (Post : Nat → FlatStore → M → Prop)
    (lhs : Option (Nat × FlatStore)) : Prop :=
  (lhs = none ↔ (mergeFieldsLoop mf (subSlice bs pos curEnd).length m0 (subSlice bs pos curEnd) d).toOption = none) ∧
  (∀ cli' fs', lhs = some (cli', fs') →
    ∃ m', (mergeFieldsLoop mf (subSlice bs pos curEnd).length m0 (subSlice bs pos curEnd) d).toOption = some m' ∧ Post cli' fs' m')

private theorem step_skip {M : Type} {bs : Bytes} {c p1 curEnd d : Nat}
    {tagBV : BitVec 32} {wt : WireType} {fs : FlatStore} {m : M}
    {Rel : Nat → FlatStore → M → Prop}
    (he : curEnd ≤ bs.length) (hp1 : p1 ≤ curEnd) (hrel : Rel c fs m) :
    StepEquiv bs curEnd Rel
      (match (skipField wt tagBV (subSlice bs p1 curEnd) d).toOption with
       | none => none
       | some rest' => let p2 := curEnd - rest'.length; if p1 ≤ p2 then some (p2, c, fs) else none)
      (skipField wt tagBV (subSlice bs p1 curEnd) d >>= fun bs' => .ok (m, bs')).toOption := by
  rw [except_bind_toOption]
  cases hsf : (skipField wt tagBV (subSlice bs p1 curEnd) d).toOption with
  | none => exact ⟨by simp, fun _ _ _ h => by cases h⟩
  | some rest' =>
    obtain ⟨hp1_p2, hp2_le, hrest_eq⟩ := skipField_slice he hp1 hsf
    dsimp only [StepEquiv, Option.bind]; rw [ite_eq_left hp1_p2]
    simp only [Except.toOption, Option.some.injEq, Prod.mk.injEq]
    exact ⟨by simp, fun p2 c' fs' ⟨hp, hc, hfs⟩ =>
      ⟨m, ⟨rfl, by rw [← hp, ← hrest_eq]⟩, by rw [← hp]; exact hp2_le, by rw [← hc, ← hfs]; exact hrel⟩⟩

private theorem step_scalar {X M : Type} {bs : Bytes} {mode c tgt p1 curEnd : Nat}
    {wt : WireType} {fs : FlatStore}
    (mfX : WireType → Bytes → Except DecodeErr (X × Bytes))
    (decX : BitVec 64 → X) (upd : X → M) {Rel : Nat → FlatStore → M → Prop}
    (he : curEnd ≤ bs.length) (hp1 : p1 ≤ curEnd)
    (hmfX : (mfX wt (subSlice bs p1 curEnd)).toOption =
      if wt == .varint then
        match (decodeVarint (subSlice bs p1 curEnd)).toOption with
        | none => none | some (v, r) => some (decX v, r)
      else none)
    (hrel : ∀ valBV : BitVec 64, Rel c (applyScalarStore mode tgt valBV.toNat fs) (upd (decX valBV))) :
    StepEquiv bs curEnd Rel
      (if wt == .varint then
        match (decodeVarint (subSlice bs p1 curEnd)).toOption with
        | none => none
        | some (valBV, rest') =>
          if p1 < curEnd - rest'.length then some (curEnd - rest'.length, c, applyScalarStore mode tgt valBV.toNat fs) else none
       else none)
      (mfX wt (subSlice bs p1 curEnd) >>= fun x => .ok (upd x.1, x.2)).toOption := by
  rw [except_bind_toOption, hmfX]
  by_cases hw : (wt == .varint) = true
  · simp only [hw, ↓reduceIte]
    cases hdv : (decodeVarint (subSlice bs p1 curEnd)).toOption with
    | none => exact ⟨by simp, fun _ _ _ h => by cases h⟩
    | some pr =>
      rcases pr with ⟨valBV, rest'⟩
      obtain ⟨hp1_p2, hp2_le, hrest_eq⟩ := decodeVarint_slice he hp1 hdv
      dsimp only [StepEquiv, Option.bind]; rw [ite_eq_left hp1_p2]
      simp only [Except.toOption, Option.some.injEq, Prod.mk.injEq]
      exact ⟨by simp, fun p2 c' fs' ⟨hp, hc, hfs⟩ =>
        ⟨upd (decX valBV), ⟨rfl, by rw [← hp, ← hrest_eq]⟩, by rw [← hp]; exact hp2_le, by rw [← hc, ← hfs]; exact hrel valBV⟩⟩
  · simp only [hw, Bool.false_eq_true, ↓reduceIte, Option.bind]; exact ⟨by simp, fun _ _ _ h => by cases h⟩

private theorem step_u32 {M : Type} {bs : Bytes} {c tgt p1 curEnd : Nat} {wt : WireType} {fs : FlatStore}
    (upd : BitVec 32 → M) {Rel : Nat → FlatStore → M → Prop} (he : curEnd ≤ bs.length) (hp1 : p1 ≤ curEnd)
    (hrel : ∀ valBV : BitVec 64, Rel c { fs with slots := setSlot fs.slots tgt (valBV.toNat % 2 ^ 32) } (upd (valBV.truncate 32))) :
    StepEquiv bs curEnd Rel
      (if wt == .varint then match (decodeVarint (subSlice bs p1 curEnd)).toOption with
        | none => none | some (valBV, rest') => if p1 < curEnd - rest'.length then some (curEnd - rest'.length, c, applyScalarStore 4 tgt valBV.toNat fs) else none
       else none)
      (mergeUint32 wt (subSlice bs p1 curEnd) >>= fun x => .ok (upd x.1, x.2)).toOption :=
  step_scalar mergeUint32 (·.truncate 32) upd he hp1 (mergeUint32_toOption wt _) hrel

private theorem step_u64 {M : Type} {bs : Bytes} {c tgt p1 curEnd : Nat} {wt : WireType} {fs : FlatStore}
    (upd : BitVec 64 → M) {Rel : Nat → FlatStore → M → Prop} (he : curEnd ≤ bs.length) (hp1 : p1 ≤ curEnd)
    (hrel : ∀ valBV : BitVec 64, Rel c { fs with slots := setSlot fs.slots tgt valBV.toNat } (upd valBV)) :
    StepEquiv bs curEnd Rel
      (if wt == .varint then match (decodeVarint (subSlice bs p1 curEnd)).toOption with
        | none => none | some (valBV, rest') => if p1 < curEnd - rest'.length then some (curEnd - rest'.length, c, applyScalarStore 5 tgt valBV.toNat fs) else none
       else none)
      (mergeUint64 wt (subSlice bs p1 curEnd) >>= fun x => .ok (upd x.1, x.2)).toOption :=
  step_scalar mergeUint64 id upd he hp1 (by rw [mergeUint64_toOption]; split_ifs <;> cases (decodeVarint (subSlice bs p1 curEnd)).toOption <;> rfl) hrel

private theorem step_bool {M : Type} {bs : Bytes} {c tgt p1 curEnd : Nat} {wt : WireType} {fs : FlatStore}
    (upd : Bool → M) {Rel : Nat → FlatStore → M → Prop} (he : curEnd ≤ bs.length) (hp1 : p1 ≤ curEnd)
    (hrel : ∀ valBV : BitVec 64, Rel c { fs with slots := setSlot fs.slots tgt (if valBV.toNat = 0 then 0 else 1) } (upd (valBV != 0#64))) :
    StepEquiv bs curEnd Rel
      (if wt == .varint then match (decodeVarint (subSlice bs p1 curEnd)).toOption with
        | none => none | some (valBV, rest') => if p1 < curEnd - rest'.length then some (curEnd - rest'.length, c, applyScalarStore 6 tgt valBV.toNat fs) else none
       else none)
      (mergeBool wt (subSlice bs p1 curEnd) >>= fun x => .ok (upd x.1, x.2)).toOption :=
  step_scalar mergeBool (· != 0#64) upd he hp1 (mergeBool_toOption wt _) hrel

private theorem step_lenSlice {X M : Type} {bs : Bytes} {c p1 curEnd : Nat} {wt : WireType} {fs : FlatStore}
    (mfX : WireType → Bytes → Except DecodeErr (X × Bytes))
    (appFS : Nat → Nat → FlatStore → FlatStore) (mkX : Bytes → X) (upd : X → M)
    {Rel : Nat → FlatStore → M → Prop} (he : curEnd ≤ bs.length) (hp1 : p1 ≤ curEnd)
    (hmfX : (mfX wt (subSlice bs p1 curEnd)).toOption =
      match (mergeBytes wt (subSlice bs p1 curEnd)).toOption with
      | none => none | some (b, r) => some (mkX b, r))
    (hrel : ∀ p0 val : Nat, p0 + val ≤ bs.length → Rel c (appFS p0 val fs) (upd (mkX ((⟨p0, val⟩ : SliceRef).bytes bs)))) :
    StepEquiv bs curEnd Rel
      (if wt == .lengthDelimited then match (decodeVarint (subSlice bs p1 curEnd)).toOption with
        | none => none | some (lenBV, rest') =>
          if p1 < curEnd - rest'.length ∧ lenBV.toNat ≤ curEnd - (curEnd - rest'.length) then
            some (curEnd - rest'.length + lenBV.toNat, c, appFS (curEnd - rest'.length) lenBV.toNat fs) else none
       else none)
      (mfX wt (subSlice bs p1 curEnd) >>= fun x => .ok (upd x.1, x.2)).toOption := by
  rw [except_bind_toOption, hmfX, mergeBytes_toOption]
  by_cases hw : (wt == .lengthDelimited) = true
  · simp only [hw, ↓reduceIte]
    cases hdv : (decodeVarint (subSlice bs p1 curEnd)).toOption with
    | none => exact ⟨by simp, fun _ _ _ h => by cases h⟩
    | some pr =>
      rcases pr with ⟨lenBV, r0⟩
      obtain ⟨hp1_p0, hp0_le, hr0_eq⟩ := decodeVarint_slice he hp1 hdv
      set p0 := curEnd - r0.length
      have hr0_len : r0.length = curEnd - p0 := by rw [hr0_eq, subSlice_length he hp0_le]
      dsimp only
      by_cases hlt : curEnd - p0 < lenBV.toNat
      · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; exact ⟨by simp, fun _ _ _ h => by cases h⟩
      · rw [ite_eq_left ⟨hp1_p0, by omega⟩, ite_eq_right (by omega)]
        dsimp only [StepEquiv, Option.bind]
        have htake : r0.take lenBV.toNat = (⟨p0, lenBV.toNat⟩ : SliceRef).bytes bs := by rw [hr0_eq, subSlice_take_bytes he (by omega)]; rfl
        have hdrop : r0.drop lenBV.toNat = subSlice bs (p0 + lenBV.toNat) curEnd := by rw [hr0_eq, subSlice_drop]
        simp only [Except.toOption, Option.some.injEq, Prod.mk.injEq]
        exact ⟨by simp, fun p2 c' fs' ⟨hp, hc, hfs⟩ =>
          ⟨upd (mkX ((⟨p0, lenBV.toNat⟩ : SliceRef).bytes bs)), ⟨by rw [htake], by rw [← hp, hdrop]⟩,
            by omega, by rw [← hc, ← hfs]; exact hrel p0 lenBV.toNat (by omega)⟩⟩
  · simp only [hw, Bool.false_eq_true, ↓reduceIte, Option.bind]; exact ⟨by simp, fun _ _ _ h => by cases h⟩

private theorem step_bytes {M : Type} {bs : Bytes} {c tgt p1 curEnd : Nat} {wt : WireType} {fs : FlatStore}
    (upd : Bytes → M) {Rel : Nat → FlatStore → M → Prop} (he : curEnd ≤ bs.length) (hp1 : p1 ≤ curEnd)
    (hrel : ∀ p0 val : Nat, p0 + val ≤ bs.length → Rel c (applyBytesStore tgt p0 val fs) (upd ((⟨p0, val⟩ : SliceRef).bytes bs))) :
    StepEquiv bs curEnd Rel
      (if wt == .lengthDelimited then match (decodeVarint (subSlice bs p1 curEnd)).toOption with
        | none => none | some (lenBV, rest') =>
          if p1 < curEnd - rest'.length ∧ lenBV.toNat ≤ curEnd - (curEnd - rest'.length) then
            some (curEnd - rest'.length + lenBV.toNat, c, applyBytesStore tgt (curEnd - rest'.length) lenBV.toNat fs) else none
       else none)
      (mergeBytes wt (subSlice bs p1 curEnd) >>= fun x => .ok (upd x.1, x.2)).toOption :=
  step_lenSlice mergeBytes (applyBytesStore tgt) id upd he hp1 (by cases (mergeBytes wt _).toOption <;> rfl) hrel

private theorem step_repBytes {M : Type} {bs : Bytes} {c tgt p1 curEnd : Nat} {wt : WireType}
    {fs : FlatStore} {vals : List Bytes} (upd : List Bytes → M) {Rel : Nat → FlatStore → M → Prop}
    (he : curEnd ≤ bs.length) (hp1 : p1 ≤ curEnd)
    (hrel : ∀ p0 val : Nat, p0 + val ≤ bs.length →
      Rel c (applyRepBytesStore tgt p0 val fs) (upd (vals ++ [((⟨p0, val⟩ : SliceRef).bytes bs)]))) :
    StepEquiv bs curEnd Rel
      (if wt == .lengthDelimited then match (decodeVarint (subSlice bs p1 curEnd)).toOption with
        | none => none | some (lenBV, rest') =>
          if p1 < curEnd - rest'.length ∧ lenBV.toNat ≤ curEnd - (curEnd - rest'.length) then
            some (curEnd - rest'.length + lenBV.toNat, c, applyRepBytesStore tgt (curEnd - rest'.length) lenBV.toNat fs) else none
       else none)
      (mergeRepeatedBytes wt vals (subSlice bs p1 curEnd) >>= fun x => .ok (upd x.1, x.2)).toOption :=
  step_lenSlice (fun wt s => mergeRepeatedBytes wt vals s) (applyRepBytesStore tgt) (fun b => vals ++ [b]) upd
    he hp1 (mergeRepeatedBytes_toOption wt vals _) hrel

private theorem step_subMsg {C M : Type}
    (sub : Nat → Nat → Nat → Nat → FlatStore → Option (Nat × FlatStore))
    {bs : Bytes} {nextCtx nv c p1 curEnd childD : Nat} {wt : WireType} {fs : FlatStore}
    (childMf : C → BitVec 32 → WireType → Bytes → Nat → Except DecodeErr (C × Bytes))
    (m0 : C) (upd : C → M) {Rel : Nat → FlatStore → M → Prop}
    (he : curEnd ≤ bs.length) (hp1 : p1 ≤ curEnd)
    (hchild : ∀ p0 val : Nat, p0 + val ≤ curEnd →
      let (cli1, fs1) := enterSubStore nextCtx nv c fs
      LoopEquiv bs p0 (p0 + val) childMf childD m0 (fun cli2 fs2 v => Rel cli2 fs2 (upd v))
        (sub nextCtx cli1 p0 (p0 + val) fs1)) :
    StepEquiv bs curEnd Rel
      (if wt == .lengthDelimited then match (decodeVarint (subSlice bs p1 curEnd)).toOption with
        | none => none | some (lenBV, rest') =>
          if p1 < curEnd - rest'.length ∧ lenBV.toNat ≤ curEnd - (curEnd - rest'.length) then
            match sub nextCtx (enterSubStore nextCtx nv c fs).1 (curEnd - rest'.length) (curEnd - rest'.length + lenBV.toNat) (enterSubStore nextCtx nv c fs).2 with
            | none => none | some (cli2, fs2) => some (curEnd - rest'.length + lenBV.toNat, cli2, fs2)
          else none
       else none)
      ((mergeMessage childMf wt m0 (subSlice bs p1 curEnd) (childD + 1)).toOption.map (fun x => (upd x.1, x.2))) := by
  rw [mergeMessage_toOption]
  by_cases hw : (wt == .lengthDelimited) = true
  · simp only [hw, ↓reduceIte]
    cases hdv : (decodeVarint (subSlice bs p1 curEnd)).toOption with
    | none => simp only [Option.map_none]; exact ⟨by simp, fun _ _ _ h => by cases h⟩
    | some pr =>
      rcases pr with ⟨lenBV, r0⟩
      obtain ⟨hp1_p0, hp0_le, hr0_eq⟩ := decodeVarint_slice he hp1 hdv
      set p0 := curEnd - r0.length
      have hr0_len : r0.length = curEnd - p0 := by rw [hr0_eq, subSlice_length he hp0_le]
      dsimp only
      by_cases hlt : curEnd - p0 < lenBV.toNat
      · rw [ite_eq_right (by omega), ite_eq_left (by omega), Option.map_none]; exact ⟨by simp, fun _ _ _ h => by cases h⟩
      · rw [ite_eq_left ⟨hp1_p0, by omega⟩, ite_eq_right (by omega)]
        rw [show r0.take lenBV.toNat = subSlice bs p0 (p0 + lenBV.toNat) by rw [hr0_eq, subSlice_take_sub (by omega)],
          show r0.drop lenBV.toNat = subSlice bs (p0 + lenBV.toNat) curEnd by rw [hr0_eq, subSlice_drop]]
        obtain ⟨hc_none, hc_some⟩ := hchild p0 lenBV.toNat (by omega)
        cases hsub : sub nextCtx (enterSubStore nextCtx nv c fs).1 p0 (p0 + lenBV.toNat) (enterSubStore nextCtx nv c fs).2 with
        | none => rw [hc_none.mp hsub]; simp only [Option.map_none]; exact ⟨by simp, fun _ _ _ h => by cases h⟩
        | some res =>
          rcases res with ⟨cli2, fs2⟩
          obtain ⟨v, hmv, hrel2⟩ := hc_some cli2 fs2 hsub
          dsimp only [StepEquiv]
          rw [hmv]; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
          exact ⟨by simp, fun p2 c' fs' ⟨hp, hc, hfs⟩ => ⟨upd v, ⟨rfl, by rw [← hp]⟩, by omega, by rw [← hc, ← hfs]; exact hrel2⟩⟩
  · simp only [hw, Bool.false_eq_true, ↓reduceIte, Option.map_none]; exact ⟨by simp, fun _ _ _ h => by cases h⟩

/-! ### 4.3 Bottom-Up Equivalence for Leaf & Rank-1/2 Contexts (`ctx = 4, 5, 13, 11, 12, 8, 9, 10`) -/

private theorem tag_beq_eq {tagBV : BitVec 32} {n : Nat} (hn : n < 2 ^ 32) :
    (tagBV == BitVec.ofNat 32 n) = decide (tagBV.toNat = n) :=
  Bool.eq_iff_iff.mpr (by rw [tag_beq_iff hn, decide_eq_true_iff])

private theorem tag_beq_lit {tagBV : BitVec 32} :
    ((tagBV == 1#32) = decide (tagBV.toNat = 1)) ∧
    ((tagBV == 2#32) = decide (tagBV.toNat = 2)) ∧
    ((tagBV == 3#32) = decide (tagBV.toNat = 3)) ∧
    ((tagBV == 4#32) = decide (tagBV.toNat = 4)) ∧
    ((tagBV == 5#32) = decide (tagBV.toNat = 5)) ∧
    ((tagBV == 6#32) = decide (tagBV.toNat = 6)) :=
  ⟨tag_beq_eq (by decide), tag_beq_eq (by decide), tag_beq_eq (by decide),
   tag_beq_eq (by decide), tag_beq_eq (by decide), tag_beq_eq (by decide)⟩

local macro "close_mf_len" h:ident : tactic =>
  `(tactic| (
    revert $h; split_ifs <;> intro h <;>
      first
      | exact skip_bind_len_le h
      | exact mf_bind_len_le h (fun _ _ => mergeUint32_len_le) (fun _ _ => ⟨_, rfl⟩)
      | exact mf_bind_len_le h (fun _ _ => mergeUint64_len_le) (fun _ _ => ⟨_, rfl⟩)
      | exact mf_bind_len_le h (fun _ _ => mergeBool_len_le) (fun _ _ => ⟨_, rfl⟩)
      | exact mf_bind_len_le h (fun _ _ => mergeBytes_len_le) (fun _ _ => ⟨_, rfl⟩)
      | exact mf_bind_len_le h (fun _ _ => mergeRepeatedBytes_len_le) (fun _ _ => ⟨_, rfl⟩)
      | exact mf_bind_len_le h (fun _ _ => mergeOptMessage_len_le) (fun _ _ => ⟨_, rfl⟩)
      | exact mf_bind_len_le h (fun _ _ => mergeRepeatedMessage_len_le) (fun _ _ => ⟨_, rfl⟩)
      | exact mf_bind_len_le h (fun _ _ => mergeMessage_len_le) (fun _ _ => ⟨_, rfl⟩)
      | (rw [mergeInt32_eq_mergeUint32] at h;
         exact mf_bind_len_le h (fun _ _ => mergeUint32_len_le) (fun _ _ => ⟨_, rfl⟩))))

private theorem flatCtx_params (bs : Bytes) {rk ctx s1 s2 cli pos curEnd : Nat}
    (fs0 : FlatStore) (m0 : ChainParamsPB)
    (hctx : (ctx = 4 ∧ s1 = 7 ∧ s2 = 8) ∨ (ctx = 5 ∧ s1 = 17 ∧ s2 = 18))
    (he : curEnd ≤ bs.length) (hpos : pos ≤ curEnd)
    (hm0 : m0 = { maxJump := BitVec.ofNat 32 (fs0.slots s1), maxOooKeys := BitVec.ofNat 32 (fs0.slots s2) }) :
    LoopEquiv bs pos curEnd ChainParamsPB.mergeField (ctxDepth ctx) m0
      (fun cli' fs' m' => cli' = cli ∧
        m' = { maxJump := BitVec.ofNat 32 (fs'.slots s1), maxOooKeys := BitVec.ofNat 32 (fs'.slots s2) } ∧
        SameLists fs' fs0 ∧ ∀ k, k ≠ s1 → k ≠ s2 → fs'.slots k = fs0.slots k)
      (flatCtx (rk + 1) bs ctx cli pos curEnd fs0) := by
  dsimp only [flatCtx]
  set Rel : Nat → FlatStore → ChainParamsPB → Prop := fun c fs m =>
    c = cli ∧ m = { maxJump := BitVec.ofNat 32 (fs.slots s1), maxOooKeys := BitVec.ofNat 32 (fs.slots s2) } ∧
    SameLists fs fs0 ∧ ∀ k, k ≠ s1 → k ≠ s2 → fs.slots k = fs0.slots k
  exact flatLoopOn_equiv (flatCtx rk bs) bs ctx (ctxDepth ctx) ChainParamsPB.mergeField
    (fun m t wt b d m' r h => by unfold ChainParamsPB.mergeField at h; close_mf_len h) Rel
    (fun c p1 ce tagBV wt fs m hce hp1 _ _ hrel => by
      have ⟨hc, hm_eq, hsl, hout⟩ := hrel
      have hs12 : s1 ≠ s2 := by rcases hctx with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> decide
      have hsc : schemaOf ctx c (fs.slots 81) tagBV.toNat =
          if tagBV.toNat = 1 then .scalar 4 s1 else if tagBV.toNat = 2 then .scalar 4 s2 else .skip := by
        rcases hctx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> rfl
      unfold ChainParamsPB.mergeField; simp only [tag_beq_lit, decide_eq_true_eq]
      split_ifs <;> (have hscv := hsc; (conv at hscv => rhs; simp +decide only [*, ↓reduceIte]); unfold flatFieldStep; rw [hscv]; dsimp only)
      · refine step_u32 (fun v => { m with maxJump := v }) (Rel := Rel) hce hp1 ?_; intro _; exact
          ⟨hc, by rw [hm_eq]; dsimp only; simp only [setSlot_apply, ↓reduceIte, hs12.symm, bv32_mod_eq_truncate], hsl,
           fun k hk1 hk2 => by simp only [setSlot_apply, hk1, ↓reduceIte]; exact hout k hk1 hk2⟩
      · refine step_u32 (fun v => { m with maxOooKeys := v }) (Rel := Rel) hce hp1 ?_; intro _; exact
          ⟨hc, by rw [hm_eq]; dsimp only; simp only [setSlot_apply, ↓reduceIte, hs12, bv32_mod_eq_truncate], hsl,
           fun k hk1 hk2 => by simp only [setSlot_apply, hk2, ↓reduceIte]; exact hout k hk1 hk2⟩
      · exact step_skip hce hp1 hrel)
    (curEnd - pos) pos curEnd cli fs0 m0 le_rfl he hpos ⟨rfl, hm0, .refl _, fun _ _ _ => rfl⟩

private theorem flatCtx_auth (bs : Bytes) {cli pos curEnd : Nat}
    (fs0 : FlatStore) (m0 : ProtoAuthenticator)
    (he : curEnd ≤ bs.length) (hpos : pos ≤ curEnd)
    (hm0 : m0 = { rootKey := ({ pos := fs0.slots 85, len := fs0.slots 86 } : SliceRef).bytes bs
                  macKey := ({ pos := fs0.slots 87, len := fs0.slots 88 } : SliceRef).bytes bs }) :
    LoopEquiv bs pos curEnd ProtoAuthenticator.mergeField 96 m0
      (fun cli' fs' m' => cli' = cli ∧
        m' = { rootKey := ({ pos := fs'.slots 85, len := fs'.slots 86 } : SliceRef).bytes bs
               macKey := ({ pos := fs'.slots 87, len := fs'.slots 88 } : SliceRef).bytes bs } ∧
        SameLists fs' fs0 ∧ ∀ k, (k < 85 ∨ 88 < k) → fs'.slots k = fs0.slots k)
      (flatCtx 1 bs 13 cli pos curEnd fs0) := by
  dsimp only [flatCtx]
  set Rel : Nat → FlatStore → ProtoAuthenticator → Prop := fun c fs m =>
    c = cli ∧ m = { rootKey := ({ pos := fs.slots 85, len := fs.slots 86 } : SliceRef).bytes bs
                    macKey := ({ pos := fs.slots 87, len := fs.slots 88 } : SliceRef).bytes bs } ∧
    SameLists fs fs0 ∧ ∀ k, (k < 85 ∨ 88 < k) → fs.slots k = fs0.slots k
  exact flatLoopOn_equiv (flatCtx 0 bs) bs 13 96 ProtoAuthenticator.mergeField
    (fun m t wt b d m' r h => by unfold ProtoAuthenticator.mergeField at h; close_mf_len h) Rel
    (fun c p1 ce tagBV wt fs m hce hp1 _ _ hrel => by
      have ⟨hc, hm_eq, hsl, hout⟩ := hrel
      have hsc : schemaOf 13 c (fs.slots 81) tagBV.toNat =
          if tagBV.toNat = 1 then .bytes 85 else if tagBV.toNat = 2 then .bytes 87 else .skip := rfl
      unfold ProtoAuthenticator.mergeField; simp only [tag_beq_lit, decide_eq_true_eq]
      split_ifs <;> (have hscv := hsc; (conv at hscv => rhs; simp +decide only [*, ↓reduceIte]); unfold flatFieldStep; rw [hscv, show ctxDepth 13 = 96 from rfl]; dsimp only)
      · refine step_bytes (fun v => { m with rootKey := v }) (Rel := Rel) hce hp1 ?_; intro _ _ _; exact
          ⟨hc, by rw [hm_eq]; dsimp only [applyBytesStore]; simp +decide only [setSlot_apply, ↓reduceIte], hsl,
           fun k hk => by dsimp only [applyBytesStore]; simp (discharger := omega) only [setSlot_apply, ite_eq_right]; exact hout k hk⟩
      · refine step_bytes (fun v => { m with macKey := v }) (Rel := Rel) hce hp1 ?_; intro _ _ _; exact
          ⟨hc, by rw [hm_eq]; dsimp only [applyBytesStore]; simp +decide only [setSlot_apply, ↓reduceIte], hsl,
           fun k hk => by dsimp only [applyBytesStore]; simp (discharger := omega) only [setSlot_apply, ite_eq_right]; exact hout k hk⟩
      · exact step_skip hce hp1 hrel)
    (curEnd - pos) pos curEnd cli fs0 m0 le_rfl he hpos ⟨rfl, hm0, .refl _, fun _ _ => rfl⟩

private theorem flatCtx_polyEnc (bs : Bytes) {cli pos curEnd : Nat}
    (fs0 : FlatStore) (m0 : PolynomialEncoder)
    (he : curEnd ≤ bs.length) (hpos : pos ≤ curEnd)
    (hm0 : m0 = { idx := BitVec.ofNat 32 (fs0.slots 96), pts := fs0.encPtsRev.reverse.map (·.bytes bs)
                  polys := fs0.encPolysRev.reverse.map (·.bytes bs) }) :
    LoopEquiv bs pos curEnd PolynomialEncoder.mergeField 97 m0
      (fun cli' fs' m' => cli' = cli ∧
        m' = { idx := BitVec.ofNat 32 (fs'.slots 96), pts := fs'.encPtsRev.reverse.map (·.bytes bs)
               polys := fs'.encPolysRev.reverse.map (·.bytes bs) } ∧
        fs'.decPtsRev = fs0.decPtsRev ∧ ∀ k, k ≠ 96 → fs'.slots k = fs0.slots k)
      (flatCtx 2 bs 11 cli pos curEnd fs0) := by
  dsimp only [flatCtx]
  set Rel : Nat → FlatStore → PolynomialEncoder → Prop := fun c fs m =>
    c = cli ∧ m = { idx := BitVec.ofNat 32 (fs.slots 96), pts := fs.encPtsRev.reverse.map (·.bytes bs)
                    polys := fs.encPolysRev.reverse.map (·.bytes bs) } ∧
    fs.decPtsRev = fs0.decPtsRev ∧ ∀ k, k ≠ 96 → fs.slots k = fs0.slots k
  exact flatLoopOn_equiv (flatCtx 1 bs) bs 11 97 PolynomialEncoder.mergeField
    (fun m t wt b d m' r h => by unfold PolynomialEncoder.mergeField at h; close_mf_len h) Rel
    (fun c p1 ce tagBV wt fs m hce hp1 _ _ hrel => by
      have ⟨hc, hm_eq, hd1, hout⟩ := hrel
      have hsc : schemaOf 11 c (fs.slots 81) tagBV.toNat =
          if tagBV.toNat = 1 then .scalar 4 96 else if tagBV.toNat = 2 then .repBytes 0
          else if tagBV.toNat = 3 then .repBytes 1 else .skip := rfl
      unfold PolynomialEncoder.mergeField; simp only [tag_beq_lit, decide_eq_true_eq]
      split_ifs <;> (have hscv := hsc; (conv at hscv => rhs; simp +decide only [*, ↓reduceIte]); unfold flatFieldStep; rw [hscv, show ctxDepth 11 = 97 from rfl]; dsimp only)
      · refine step_u32 (fun v => { m with idx := v }) (Rel := Rel) hce hp1 ?_; intro _; exact
          ⟨hc, by rw [hm_eq]; dsimp only; simp only [setSlot_apply, ↓reduceIte, bv32_mod_eq_truncate], hd1,
           fun k hk => by simp only [setSlot_apply, hk, ↓reduceIte]; exact hout k hk⟩
      · refine step_repBytes (fun v => { m with pts := v }) (Rel := Rel) hce hp1 ?_; intro _ _ _; exact
          ⟨hc, by rw [hm_eq]; dsimp only [applyRepBytesStore]; simp [List.reverse_cons], hd1, hout⟩
      · refine step_repBytes (fun v => { m with polys := v }) (Rel := Rel) hce hp1 ?_; intro _ _ _; exact
          ⟨hc, by rw [hm_eq]; dsimp only [applyRepBytesStore]; simp [List.reverse_cons], hd1, hout⟩
      · exact step_skip hce hp1 hrel)
    (curEnd - pos) pos curEnd cli fs0 m0 le_rfl he hpos ⟨rfl, hm0, rfl, fun _ _ => rfl⟩

private theorem flatCtx_polyDec (bs : Bytes) {cli pos curEnd : Nat}
    (fs0 : FlatStore) (m0 : PolynomialDecoder)
    (he : curEnd ≤ bs.length) (hpos : pos ≤ curEnd)
    (hm0 : m0 = { ptsNeeded := BitVec.ofNat 32 (fs0.slots 100), polys := BitVec.ofNat 32 (fs0.slots 101)
                  pts := fs0.decPtsRev.reverse.map (·.bytes bs), isComplete := decide (fs0.slots 103 = 1) }) :
    LoopEquiv bs pos curEnd PolynomialDecoder.mergeField 97 m0
      (fun cli' fs' m' => cli' = cli ∧
        m' = { ptsNeeded := BitVec.ofNat 32 (fs'.slots 100), polys := BitVec.ofNat 32 (fs'.slots 101)
               pts := fs'.decPtsRev.reverse.map (·.bytes bs), isComplete := decide (fs'.slots 103 = 1) } ∧
        fs'.encPtsRev = fs0.encPtsRev ∧ fs'.encPolysRev = fs0.encPolysRev ∧
        ∀ k, k ≠ 100 → k ≠ 101 → k ≠ 103 → fs'.slots k = fs0.slots k)
      (flatCtx 2 bs 12 cli pos curEnd fs0) := by
  dsimp only [flatCtx]
  set Rel : Nat → FlatStore → PolynomialDecoder → Prop := fun c fs m =>
    c = cli ∧ m = { ptsNeeded := BitVec.ofNat 32 (fs.slots 100), polys := BitVec.ofNat 32 (fs.slots 101)
                    pts := fs.decPtsRev.reverse.map (·.bytes bs), isComplete := decide (fs.slots 103 = 1) } ∧
    fs.encPtsRev = fs0.encPtsRev ∧ fs.encPolysRev = fs0.encPolysRev ∧
    ∀ k, k ≠ 100 → k ≠ 101 → k ≠ 103 → fs.slots k = fs0.slots k
  exact flatLoopOn_equiv (flatCtx 1 bs) bs 12 97 PolynomialDecoder.mergeField
    (fun m t wt b d m' r h => by unfold PolynomialDecoder.mergeField at h; close_mf_len h) Rel
    (fun c p1 ce tagBV wt fs m hce hp1 _ _ hrel => by
      have ⟨hc, hm_eq, he1, he2, hout⟩ := hrel
      have hsc : schemaOf 12 c (fs.slots 81) tagBV.toNat =
          if tagBV.toNat = 1 then .scalar 4 100 else if tagBV.toNat = 2 then .scalar 4 101
          else if tagBV.toNat = 3 then .repBytes 2 else if tagBV.toNat = 4 then .scalar 6 103 else .skip := rfl
      unfold PolynomialDecoder.mergeField; simp only [tag_beq_lit, decide_eq_true_eq]
      split_ifs <;> (have hscv := hsc; (conv at hscv => rhs; simp +decide only [*, ↓reduceIte]); unfold flatFieldStep; rw [hscv, show ctxDepth 12 = 97 from rfl]; dsimp only)
      · refine step_u32 (fun v => { m with ptsNeeded := v }) (Rel := Rel) hce hp1 ?_; intro _; exact
          ⟨hc, by rw [hm_eq]; dsimp only; simp +decide only [setSlot_apply, ↓reduceIte, bv32_mod_eq_truncate],
           he1, he2, fun k h1 h2 h3 => by simp [setSlot_apply, h1]; exact hout k h1 h2 h3⟩
      · refine step_u32 (fun v => { m with polys := v }) (Rel := Rel) hce hp1 ?_; intro _; exact
          ⟨hc, by rw [hm_eq]; dsimp only; simp +decide only [setSlot_apply, ↓reduceIte, bv32_mod_eq_truncate],
           he1, he2, fun k h1 h2 h3 => by simp [setSlot_apply, h2]; exact hout k h1 h2 h3⟩
      · refine step_repBytes (fun v => { m with pts := v }) (Rel := Rel) hce hp1 ?_; intro _ _ _; exact
          ⟨hc, by rw [hm_eq]; dsimp only [applyRepBytesStore]; simp [List.reverse_cons], he1, he2, hout⟩
      · refine step_bool (fun v => { m with isComplete := v }) (Rel := Rel) hce hp1 ?_; intro _; exact
          ⟨hc, by rw [hm_eq]; dsimp only; simp +decide only [setSlot_apply, ↓reduceIte, bool_slot_eq_bne],
           he1, he2, fun k h1 h2 h3 => by simp [setSlot_apply, h3]; exact hout k h1 h2 h3⟩
      · exact step_skip hce hp1 hrel)
    (curEnd - pos) pos curEnd cli fs0 m0 le_rfl he hpos ⟨rfl, hm0, rfl, rfl, fun _ _ _ _ => rfl⟩

private theorem flatCtx_dir (bs : Bytes) {ctx base cli pos curEnd : Nat}
    (fs0 : FlatStore) (m0 : EpochDirectionPB)
    (hctx : (ctx = 8 ∧ base = 20 + 12 * cli) ∨ (ctx = 9 ∧ base = 26 + 12 * cli))
    (he : curEnd ≤ bs.length) (hpos : pos ≤ curEnd)
    (hm0 : m0 = { ctr := BitVec.ofNat 32 (fs0.slots (base + 1))
                  next := ({ pos := fs0.slots (base + 2), len := fs0.slots (base + 3) } : SliceRef).bytes bs
                  prev := ({ pos := fs0.slots (base + 4), len := fs0.slots (base + 5) } : SliceRef).bytes bs }) :
    LoopEquiv bs pos curEnd EpochDirectionPB.mergeField 97 m0
      (fun cli' fs' m' => cli' = cli ∧
        m' = { ctr := BitVec.ofNat 32 (fs'.slots (base + 1))
               next := ({ pos := fs'.slots (base + 2), len := fs'.slots (base + 3) } : SliceRef).bytes bs
               prev := ({ pos := fs'.slots (base + 4), len := fs'.slots (base + 5) } : SliceRef).bytes bs } ∧
        SameLists fs' fs0 ∧ ∀ k, (k ≤ base ∨ base + 5 < k) → fs'.slots k = fs0.slots k)
      (flatCtx 2 bs ctx cli pos curEnd fs0) := by
  dsimp only [flatCtx]
  set Rel : Nat → FlatStore → EpochDirectionPB → Prop := fun c fs m =>
    c = cli ∧ m = { ctr := BitVec.ofNat 32 (fs.slots (base + 1))
                    next := ({ pos := fs.slots (base + 2), len := fs.slots (base + 3) } : SliceRef).bytes bs
                    prev := ({ pos := fs.slots (base + 4), len := fs.slots (base + 5) } : SliceRef).bytes bs } ∧
    SameLists fs fs0 ∧ ∀ k, (k ≤ base ∨ base + 5 < k) → fs.slots k = fs0.slots k
  have hd97 : ctxDepth ctx = 97 := by rcases hctx with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
  rw [← hd97]
  exact flatLoopOn_equiv (flatCtx 1 bs) bs ctx (ctxDepth ctx) EpochDirectionPB.mergeField
    (fun m t wt b d m' r h => by unfold EpochDirectionPB.mergeField at h; close_mf_len h) Rel
    (fun c p1 ce tagBV wt fs m hce hp1 _ _ hrel => by
      have ⟨hc, hm_eq, hsl, hout⟩ := hrel
      have hsc : schemaOf ctx c (fs.slots 81) tagBV.toNat =
          if tagBV.toNat = 1 then .scalar 4 (base + 1) else if tagBV.toNat = 2 then .bytes (base + 2)
          else if tagBV.toNat = 3 then .bytes (base + 4) else .skip := by
        rw [hc]; rcases hctx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      unfold EpochDirectionPB.mergeField; simp only [tag_beq_lit, decide_eq_true_eq]
      split_ifs <;> (have hscv := hsc; (conv at hscv => rhs; simp +decide only [*, ↓reduceIte]); unfold flatFieldStep; rw [hscv]; dsimp only)
      · refine step_u32 (fun v => { m with ctr := v }) (Rel := Rel) hce hp1 ?_; intro _; exact
          ⟨hc, by rw [hm_eq]; dsimp only; simp (discharger := omega) only [setSlot_apply, ↓reduceIte, ite_eq_right, bv32_mod_eq_truncate], hsl,
           fun k hk => by dsimp only; rw [setSlot_apply, ite_eq_right (by omega)]; exact hout k hk⟩
      · refine step_bytes (fun v => { m with next := v }) (Rel := Rel) hce hp1 ?_; intro _ _ _; exact
          ⟨hc, by rw [hm_eq]; dsimp only [applyBytesStore]; simp (discharger := omega) only [setSlot_apply, ↓reduceIte, ite_eq_right], hsl,
           fun k hk => by dsimp only [applyBytesStore]; simp (discharger := omega) only [setSlot_apply, ite_eq_right]; exact hout k hk⟩
      · refine step_bytes (fun v => { m with prev := v }) (Rel := Rel) hce hp1 ?_; intro _ _ _; exact
          ⟨hc, by rw [hm_eq]; dsimp only [applyBytesStore]; simp (discharger := omega) only [setSlot_apply, ↓reduceIte, ite_eq_right], hsl,
           fun k hk => by dsimp only [applyBytesStore]; simp (discharger := omega) only [setSlot_apply, ite_eq_right]; exact hout k hk⟩
      · exact step_skip hce hp1 hrel)
    (curEnd - pos) pos curEnd cli fs0 m0 le_rfl he hpos ⟨rfl, hm0, .refl _, fun _ _ => rfl⟩

/-! ### 4.4 Uniform `GenUC` (`ctx = 10`) & `GenChunked` (`ctx = 7`) Abstractions -/

private structure GenUC where
  epoch : BitVec 64 := 0#64
  auth  : Option ProtoAuthenticator := none
  b3    : Bytes := []
  b4    : Bytes := []
  b5    : Bytes := []
  deriving Inhabited

private def GenUC.mergeField (mb : Nat) (m : GenUC) (tag : BitVec 32) (wt : WireType)
    (bs : Bytes) (depth : Nat) : Except DecodeErr (GenUC × Bytes) := do
  if tag == 1#32 then let (v, bs') ← mergeUint64 wt bs; .ok ({ m with epoch := v }, bs')
  else if tag == 2#32 then
    let (v, bs') ← mergeOptMessage ProtoAuthenticator.mergeField wt m.auth bs depth
    .ok ({ m with auth := v }, bs')
  else if tag == 3#32 && decide (3 ≤ mb) then
    let (v, bs') ← mergeBytes wt bs; .ok ({ m with b3 := v }, bs')
  else if tag == 4#32 && decide (4 ≤ mb) then
    let (v, bs') ← mergeBytes wt bs; .ok ({ m with b4 := v }, bs')
  else if tag == 5#32 && decide (5 ≤ mb) then
    let (v, bs') ← mergeBytes wt bs; .ok ({ m with b5 := v }, bs')
  else let bs' ← skipField wt tag bs depth; .ok (m, bs')

private def GenUC.encodeRaw (m : GenUC) : Bytes :=
  encodeUint64Field 1#32 m.epoch ++
  encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 m.auth ++
  encodeBytesField 3#32 m.b3 ++
  encodeBytesField 4#32 m.b4 ++
  encodeBytesField 5#32 m.b5

private theorem genUC_mf_len_le (mb : Nat) :
    ∀ m t wt b d m' r, (GenUC.mergeField mb m t wt b d).toOption = some (m', r) →
      r.length ≤ b.length := by
  intro m t wt b d m' r h; unfold GenUC.mergeField at h; close_mf_len h

private def genUCOfSlots (bs : Bytes) (sl : Nat → Nat) : GenUC :=
  { epoch := BitVec.ofNat 64 (sl 83)
    auth := if sl 84 = 1 then
      some { rootKey := ({ pos := sl 85, len := sl 86 } : SliceRef).bytes bs
             macKey := ({ pos := sl 87, len := sl 88 } : SliceRef).bytes bs }
      else none
    b3 := ({ pos := sl 89, len := sl 90 } : SliceRef).bytes bs
    b4 := ({ pos := sl 91, len := sl 92 } : SliceRef).bytes bs
    b5 := ({ pos := sl 93, len := sl 94 } : SliceRef).bytes bs }

private theorem genUCOfSlots_congr (bs : Bytes) {sl1 sl2 : Nat → Nat}
    (h : ∀ k, 83 ≤ k → k ≤ 94 → sl1 k = sl2 k) :
    genUCOfSlots bs sl1 = genUCOfSlots bs sl2 := by
  unfold genUCOfSlots
  simp only [h 83 (by decide) (by decide), h 84 (by decide) (by decide), h 85 (by decide) (by decide),
    h 86 (by decide) (by decide), h 87 (by decide) (by decide), h 88 (by decide) (by decide),
    h 89 (by decide) (by decide), h 90 (by decide) (by decide), h 91 (by decide) (by decide),
    h 92 (by decide) (by decide), h 93 (by decide) (by decide), h 94 (by decide) (by decide)]

private theorem optMsg_bind_toOption {C M : Type} [Inhabited C]
    (mf : C → BitVec 32 → WireType → Bytes → Nat → Except DecodeErr (C × Bytes))
    (wt : WireType) (opt : Option C) (s : Bytes) (d : Nat) (upd : Option C → M) :
    (mergeOptMessage mf wt opt s d >>= fun x => .ok (upd x.1, x.2)).toOption =
      (mergeMessage mf wt (opt.getD default) s d).toOption.map (fun x => (upd (some x.1), x.2)) := by
  rw [except_bind_toOption, mergeOptMessage_toOption]
  cases (mergeMessage mf wt (opt.getD default) s d).toOption <;> rfl

private theorem repMsg_bind_toOption {C M : Type} [Inhabited C]
    (mf : C → BitVec 32 → WireType → Bytes → Nat → Except DecodeErr (C × Bytes))
    (wt : WireType) (ms : List C) (s : Bytes) (d : Nat) (upd : List C → M) :
    (mergeRepeatedMessage mf wt ms s d >>= fun x => .ok (upd x.1, x.2)).toOption =
      (mergeMessage mf wt default s d).toOption.map (fun x => (upd (ms ++ [x.1]), x.2)) := by
  rw [except_bind_toOption, mergeRepeatedMessage_toOption]
  cases (mergeMessage mf wt default s d).toOption <;> rfl

private theorem step_optSubMsg {C M : Type} [Inhabited C]
    (sub : Nat → Nat → Nat → Nat → FlatStore → Option (Nat × FlatStore))
    {bs : Bytes} {nextCtx nv c p1 curEnd childD : Nat} {wt : WireType} {fs : FlatStore}
    (childMf : C → BitVec 32 → WireType → Bytes → Nat → Except DecodeErr (C × Bytes))
    (opt : Option C) (upd : Option C → M) {Rel : Nat → FlatStore → M → Prop}
    (he : curEnd ≤ bs.length) (hp1 : p1 ≤ curEnd)
    (hchild : ∀ p0 val : Nat, p0 + val ≤ curEnd →
      let (cli1, fs1) := enterSubStore nextCtx nv c fs
      LoopEquiv bs p0 (p0 + val) childMf childD (opt.getD default) (fun cli2 fs2 v => Rel cli2 fs2 (upd (some v)))
        (sub nextCtx cli1 p0 (p0 + val) fs1)) :
    StepEquiv bs curEnd Rel
      (if wt == .lengthDelimited then match (decodeVarint (subSlice bs p1 curEnd)).toOption with
        | none => none | some (lenBV, rest') =>
          if p1 < curEnd - rest'.length ∧ lenBV.toNat ≤ curEnd - (curEnd - rest'.length) then
            match sub nextCtx (enterSubStore nextCtx nv c fs).1 (curEnd - rest'.length) (curEnd - rest'.length + lenBV.toNat) (enterSubStore nextCtx nv c fs).2 with
            | none => none | some (cli2, fs2) => some (curEnd - rest'.length + lenBV.toNat, cli2, fs2)
          else none
       else none)
      (mergeOptMessage childMf wt opt (subSlice bs p1 curEnd) (childD + 1) >>= fun x => .ok (upd x.1, x.2)).toOption := by
  rw [optMsg_bind_toOption childMf wt opt (subSlice bs p1 curEnd) (childD + 1) upd]
  exact step_subMsg sub childMf (opt.getD default) (fun v => upd (some v)) he hp1 hchild

private theorem step_repSubMsg {C M : Type} [Inhabited C]
    (sub : Nat → Nat → Nat → Nat → FlatStore → Option (Nat × FlatStore))
    {bs : Bytes} {nextCtx nv c p1 curEnd childD : Nat} {wt : WireType} {fs : FlatStore}
    (childMf : C → BitVec 32 → WireType → Bytes → Nat → Except DecodeErr (C × Bytes))
    (ms : List C) (upd : List C → M) {Rel : Nat → FlatStore → M → Prop}
    (he : curEnd ≤ bs.length) (hp1 : p1 ≤ curEnd)
    (hchild : ∀ p0 val : Nat, p0 + val ≤ curEnd →
      let (cli1, fs1) := enterSubStore nextCtx nv c fs
      LoopEquiv bs p0 (p0 + val) childMf childD default (fun cli2 fs2 v => Rel cli2 fs2 (upd (ms ++ [v])))
        (sub nextCtx cli1 p0 (p0 + val) fs1)) :
    StepEquiv bs curEnd Rel
      (if wt == .lengthDelimited then match (decodeVarint (subSlice bs p1 curEnd)).toOption with
        | none => none | some (lenBV, rest') =>
          if p1 < curEnd - rest'.length ∧ lenBV.toNat ≤ curEnd - (curEnd - rest'.length) then
            match sub nextCtx (enterSubStore nextCtx nv c fs).1 (curEnd - rest'.length) (curEnd - rest'.length + lenBV.toNat) (enterSubStore nextCtx nv c fs).2 with
            | none => none | some (cli2, fs2) => some (curEnd - rest'.length + lenBV.toNat, cli2, fs2)
          else none
       else none)
      (mergeRepeatedMessage childMf wt ms (subSlice bs p1 curEnd) (childD + 1) >>= fun x => .ok (upd x.1, x.2)).toOption := by
  rw [repMsg_bind_toOption childMf wt ms (subSlice bs p1 curEnd) (childD + 1) upd]
  exact step_subMsg sub childMf default (fun v => upd (ms ++ [v])) he hp1 hchild

private theorem flatCtx_genUC (bs : Bytes) {cli pos curEnd : Nat}
    (fs0 : FlatStore) (m0 : GenUC) (he : curEnd ≤ bs.length) (hpos : pos ≤ curEnd)
    (h84_z : fs0.slots 84 ≠ 1 → fs0.slots 86 = 0 ∧ fs0.slots 88 = 0) (hm0 : m0 = genUCOfSlots bs fs0.slots) :
    LoopEquiv bs pos curEnd (GenUC.mergeField (v1MaxBytesTag (fs0.slots 81))) 97 m0
      (fun cli' fs' m' => cli' = cli ∧ m' = genUCOfSlots bs fs'.slots ∧
        (fs'.slots 84 ≠ 1 → fs'.slots 86 = 0 ∧ fs'.slots 88 = 0) ∧
        SameLists fs' fs0 ∧ ∀ k, (k < 83 ∨ 94 < k) → fs'.slots k = fs0.slots k)
      (flatCtx 2 bs 10 cli pos curEnd fs0) := by
  dsimp only [flatCtx]; set mb := v1MaxBytesTag (fs0.slots 81)
  set Rel : Nat → FlatStore → GenUC → Prop := fun c fs m =>
    c = cli ∧ m = genUCOfSlots bs fs.slots ∧ (fs.slots 84 ≠ 1 → fs.slots 86 = 0 ∧ fs.slots 88 = 0) ∧
    SameLists fs fs0 ∧ ∀ k, (k < 83 ∨ 94 < k) → fs.slots k = fs0.slots k
  exact flatLoopOn_equiv (flatCtx 1 bs) bs 10 97 (GenUC.mergeField mb) (genUC_mf_len_le mb) Rel
    (fun c p1 ce tagBV wt fs m hce hp1 _ _ hrel => by
      have ⟨hc, hm_eq, hz84, hsl, hout⟩ := hrel
      have h81 : fs.slots 81 = fs0.slots 81 := hout 81 (Or.inl (by decide))
      have hsc : schemaOf 10 c (fs.slots 81) tagBV.toNat =
          if tagBV.toNat = 1 then .scalar 5 83 else if tagBV.toNat = 2 then .subMsg 13 0
          else if tagBV.toNat = 3 ∧ 3 ≤ mb then .bytes 89
          else if tagBV.toNat = 4 ∧ 4 ≤ mb then .bytes 91
          else if tagBV.toNat = 5 ∧ 5 ≤ mb then .bytes 93 else .skip := by
        unfold schemaOf; rw [h81]; simp +decide only [↓reduceIte]; rfl
      unfold GenUC.mergeField; simp only [tag_beq_lit, Bool.and_eq_true, decide_eq_true_eq]
      split_ifs <;> (have hscv := hsc; (conv at hscv => rhs; simp +decide only [*, ↓reduceIte]); unfold flatFieldStep; rw [hscv, show ctxDepth 10 = 97 from rfl]; dsimp only)
      · refine step_u64 (fun v => { m with epoch := v }) (Rel := Rel) hce hp1 ?_; intro _; exact
          ⟨hc, by rw [hm_eq]; unfold genUCOfSlots; dsimp only; simp +decide only [setSlot_apply, ↓reduceIte, BitVec.ofNat_toNat, BitVec.setWidth_eq],
           by dsimp only; simp +decide only [setSlot_apply, ↓reduceIte]; exact hz84,
           hsl, fun k hk => by dsimp only; rw [setSlot_apply, ite_eq_right (by omega)]; exact hout k hk⟩
      · refine step_optSubMsg (flatCtx 1 bs) ProtoAuthenticator.mergeField m.auth
          (fun v => { m with auth := v }) (Rel := Rel) (childD := 96) hce hp1 fun p0 val hp0v => ?_
        set fs1 : FlatStore := { fs with slots := setSlot fs.slots 84 1 }
        have hm0_auth : m.auth.getD default =
            { rootKey := ({ pos := fs1.slots 85, len := fs1.slots 86 } : SliceRef).bytes bs
              macKey := ({ pos := fs1.slots 87, len := fs1.slots 88 } : SliceRef).bytes bs } := by
          rw [hm_eq]; unfold genUCOfSlots; dsimp only [fs1]; simp +decide only [setSlot_apply, ↓reduceIte]
          by_cases h84_1 : fs.slots 84 = 1
          · simp [h84_1]
          · obtain ⟨hz86, hz88⟩ := hz84 h84_1; rw [ite_eq_right h84_1, hz86, hz88, sliceRef_zero_bytes, sliceRef_zero_bytes]; rfl
        obtain ⟨han, has⟩ := flatCtx_auth bs fs1 (m.auth.getD default) (le_trans hp0v hce) (Nat.le_add_right p0 val) hm0_auth
        refine ⟨han, fun cli2 fs2 hsub => ?_⟩
        obtain ⟨v, hmv, rfl, hv_eq, ha_sl, ha_out⟩ := has cli2 fs2 hsub
        have h84_fs2 : fs2.slots 84 = 1 := by rw [ha_out 84 (Or.inl (by decide))]; dsimp only [fs1]; simp
        have uo : ∀ j, (j < 85 ∨ 88 < j) → j ≠ 84 → fs2.slots j = fs.slots j := fun j hj h84 => by
          rw [ha_out j hj]; dsimp only [fs1]; rw [setSlot_apply, ite_eq_right h84]
        refine ⟨v, hmv, hc, by rw [hm_eq]; unfold genUCOfSlots; rw [h84_fs2, ite_eq_left rfl, hv_eq]; simp (discharger := omega) only [uo],
          fun hne => absurd h84_fs2 hne, ha_sl.trans hsl, fun k hk => by rw [uo k (by omega) (by omega)]; exact hout k hk⟩
      · refine step_bytes (fun v => { m with b3 := v }) (Rel := Rel) hce hp1 ?_; intro _ _ _; exact
          ⟨hc, by rw [hm_eq]; unfold genUCOfSlots; dsimp only [applyBytesStore]; simp +decide only [setSlot_apply, ↓reduceIte],
           by dsimp only [applyBytesStore]; simp +decide only [setSlot_apply, ↓reduceIte]; exact hz84,
           hsl, fun k hk => by dsimp only [applyBytesStore]; simp (discharger := omega) only [setSlot_apply, ite_eq_right]; exact hout k hk⟩
      · refine step_bytes (fun v => { m with b4 := v }) (Rel := Rel) hce hp1 ?_; intro _ _ _; exact
          ⟨hc, by rw [hm_eq]; unfold genUCOfSlots; dsimp only [applyBytesStore]; simp +decide only [setSlot_apply, ↓reduceIte],
           by dsimp only [applyBytesStore]; simp +decide only [setSlot_apply, ↓reduceIte]; exact hz84,
           hsl, fun k hk => by dsimp only [applyBytesStore]; simp (discharger := omega) only [setSlot_apply, ite_eq_right]; exact hout k hk⟩
      · refine step_bytes (fun v => { m with b5 := v }) (Rel := Rel) hce hp1 ?_; intro _ _ _; exact
          ⟨hc, by rw [hm_eq]; unfold genUCOfSlots; dsimp only [applyBytesStore]; simp +decide only [setSlot_apply, ↓reduceIte],
           by dsimp only [applyBytesStore]; simp +decide only [setSlot_apply, ↓reduceIte]; exact hz84,
           hsl, fun k hk => by dsimp only [applyBytesStore]; simp (discharger := omega) only [setSlot_apply, ite_eq_right]; exact hout k hk⟩
      · exact step_skip hce hp1 hrel)
    (curEnd - pos) pos curEnd cli fs0 m0 le_rfl he hpos ⟨rfl, hm0, h84_z, .refl _, fun _ _ => rfl⟩

/-! ### 4.5 Mid-Level & Top-Level Contexts (`ctx = 6, 1, 2, 7, 3, 0`) -/

private theorem readDirAt_congr {sl1 sl2 : Nat → Nat} {b : Nat}
    (h : ∀ k, b ≤ k → k ≤ b + 5 → sl1 k = sl2 k) : readDirAt sl1 b = readDirAt sl2 b := by
  unfold readDirAt; simp (discharger := omega) only [h]

private theorem readLinkAt_congr {sl1 sl2 : Nat → Nat} {b : Nat}
    (h : ∀ k, b ≤ k → k ≤ b + 11 → sl1 k = sl2 k) : readLinkAt sl1 b = readLinkAt sl2 b := by
  unfold readLinkAt; rw [readDirAt_congr (fun k h1 h2 => h k h1 (by omega)), readDirAt_congr (fun k h1 h2 => h k (by omega) (by omega))]

private theorem dir_getD_eq (bs : Bytes) {sl : Nat → Nat} {d : Nat}
    (hz : sl d ≠ 1 → sl (d + 1) = 0 ∧ sl (d + 3) = 0 ∧ sl (d + 5) = 0) :
    ((readDirAt sl d).toOptPB bs).getD default =
      { ctr := BitVec.ofNat 32 (setSlot sl d 1 (d + 1))
        next := ({ pos := setSlot sl d 1 (d + 2), len := setSlot sl d 1 (d + 3) } : SliceRef).bytes bs
        prev := ({ pos := setSlot sl d 1 (d + 4), len := setSlot sl d 1 (d + 5) } : SliceRef).bytes bs } := by
  unfold FlatDir.toOptPB readDirAt
  simp (discharger := omega) only [setSlot_apply, ite_eq_right]
  by_cases h1 : sl d = 1
  · rw [ite_eq_left h1]; rfl
  · obtain ⟨z1, z3, z5⟩ := hz h1; rw [ite_eq_right h1, z1, z3, z5, sliceRef_zero_bytes, sliceRef_zero_bytes]; rfl

private theorem flatCtx_link (bs : Bytes) {cli pos curEnd : Nat}
    (fs0 : FlatStore) (m0 : ChainEpochPB) (he : curEnd ≤ bs.length) (hpos : pos ≤ curEnd)
    (hzS0 : fs0.slots (20 + 12 * cli) ≠ 1 → fs0.slots (20 + 12 * cli + 1) = 0 ∧ fs0.slots (20 + 12 * cli + 3) = 0 ∧ fs0.slots (20 + 12 * cli + 5) = 0)
    (hzR0 : fs0.slots (26 + 12 * cli) ≠ 1 → fs0.slots (26 + 12 * cli + 1) = 0 ∧ fs0.slots (26 + 12 * cli + 3) = 0 ∧ fs0.slots (26 + 12 * cli + 5) = 0)
    (hm0 : m0 = (readLinkAt fs0.slots (20 + 12 * cli)).toPB bs) :
    let b := 20 + 12 * cli
    LoopEquiv bs pos curEnd ChainEpochPB.mergeField 98 m0
      (fun cli' fs' m' => cli' = cli ∧ m' = (readLinkAt fs'.slots b).toPB bs ∧
        SameLists fs' fs0 ∧ ∀ k, (k < b ∨ b + 11 < k) → fs'.slots k = fs0.slots k)
      (flatCtx 3 bs 6 cli pos curEnd fs0) := by
  dsimp only [flatCtx]; set b := 20 + 12 * cli; have hb6 : b + 6 = 26 + 12 * cli := by omega
  set Rel : Nat → FlatStore → ChainEpochPB → Prop := fun c fs m =>
    c = cli ∧ m = (readLinkAt fs.slots b).toPB bs ∧
    (fs.slots b ≠ 1 → fs.slots (b + 1) = 0 ∧ fs.slots (b + 3) = 0 ∧ fs.slots (b + 5) = 0) ∧
    (fs.slots (b + 6) ≠ 1 → fs.slots (b + 7) = 0 ∧ fs.slots (b + 9) = 0 ∧ fs.slots (b + 11) = 0) ∧
    SameLists fs fs0 ∧ ∀ k, (k < b ∨ b + 11 < k) → fs.slots k = fs0.slots k
  have hzR0' : fs0.slots (b + 6) ≠ 1 → fs0.slots (b + 7) = 0 ∧ fs0.slots (b + 9) = 0 ∧ fs0.slots (b + 11) = 0 := fun hne => by
    simpa [show 26 + 12 * cli + 1 = b + 7 by omega, show 26 + 12 * cli + 3 = b + 9 by omega,
      show 26 + 12 * cli + 5 = b + 11 by omega] using hzR0 (by rwa [← hb6])
  have hmain := flatLoopOn_equiv (flatCtx 2 bs) bs 6 98 ChainEpochPB.mergeField
    (fun m t wt b d m' r h => by unfold ChainEpochPB.mergeField at h; close_mf_len h) Rel
    (fun c p1 ce tagBV wt fs m hce hp1 _ _ hrel => by
      have ⟨hc, hm_eq, hzS, hzR, hsl, hout⟩ := hrel
      have hsc : schemaOf 6 c (fs.slots 81) tagBV.toNat =
          if tagBV.toNat = 1 then .subMsg 8 0 else if tagBV.toNat = 2 then .subMsg 9 0 else .skip := rfl
      unfold ChainEpochPB.mergeField; simp only [tag_beq_lit, decide_eq_true_eq]
      split_ifs <;> (have hscv := hsc; (conv at hscv => rhs; simp +decide only [*, ↓reduceIte]); unfold flatFieldStep; rw [hscv, show ctxDepth 6 = 98 from rfl]; dsimp only)
      · refine step_optSubMsg (flatCtx 2 bs) EpochDirectionPB.mergeField m.send
          (fun v => { m with send := v }) (Rel := Rel) (childD := 97) hce hp1 fun p0 val hp0v => ?_
        set fs1 : FlatStore := { fs with slots := setSlot fs.slots b 1 }
        rw [show enterSubStore 8 0 c fs = (cli, fs1) by unfold enterSubStore; simp only [hc]; rfl]
        obtain ⟨hdn, hds⟩ := flatCtx_dir bs fs1 (m.send.getD default) (Or.inl ⟨rfl, rfl⟩)
          (le_trans hp0v hce) (Nat.le_add_right p0 val) (by rw [hm_eq]; exact dir_getD_eq bs hzS)
        refine ⟨hdn, fun cli2 fs2 hsub => ?_⟩
        obtain ⟨v, hmv, hc2, hv_eq, hd_sl, hd_out⟩ := hds cli2 fs2 hsub
        have hb_fs2 : fs2.slots b = 1 := by rw [hd_out b (Or.inl le_rfl)]; dsimp only [fs1]; simp
        have uo : ∀ k, b + 5 < k → fs2.slots k = fs.slots k := fun k hk => by
          rw [hd_out k (Or.inr hk)]; dsimp only [fs1]; rw [setSlot_apply, ite_eq_right (by omega)]
        refine ⟨v, hmv, hc2, ?_, fun hne => absurd hb_fs2 hne,
          by simp (discharger := omega) only [uo]; exact hzR, hd_sl.trans hsl,
          fun k hk => by rw [hd_out k (by omega)]; dsimp only [fs1]; rw [setSlot_apply, ite_eq_right (by omega)]; exact hout k hk⟩
        rw [hm_eq]; unfold FlatLink.toPB readLinkAt
        rw [readDirAt_congr (sl1 := fs2.slots) (sl2 := fs.slots) (b := b + 6) (fun k h1 _ => uo k (by omega))]
        unfold FlatDir.toOptPB readDirAt; rw [hb_fs2, ite_eq_left rfl, hv_eq]
      · refine step_optSubMsg (flatCtx 2 bs) EpochDirectionPB.mergeField m.recv
          (fun v => { m with recv := v }) (Rel := Rel) (childD := 97) hce hp1 fun p0 val hp0v => ?_
        set fs1 : FlatStore := { fs with slots := setSlot fs.slots (b + 6) 1 }
        rw [show enterSubStore 9 0 c fs = (cli, fs1) by unfold enterSubStore; simp only [hc, ← hb6]; rfl]
        obtain ⟨hdn, hds⟩ := flatCtx_dir bs fs1 (m.recv.getD default) (Or.inr ⟨rfl, hb6⟩)
          (le_trans hp0v hce) (Nat.le_add_right p0 val) (by rw [hm_eq]; exact dir_getD_eq bs (by simpa [Nat.add_assoc] using hzR))
        refine ⟨hdn, fun cli2 fs2 hsub => ?_⟩
        obtain ⟨v, hmv, hc2, hv_eq, hd_sl, hd_out⟩ := hds cli2 fs2 hsub
        have hb_fs2 : fs2.slots (b + 6) = 1 := by rw [hd_out (b + 6) (Or.inl le_rfl)]; dsimp only [fs1]; simp
        have uo : ∀ k, k < b + 6 → fs2.slots k = fs.slots k := fun k hk => by
          rw [hd_out k (Or.inl (by omega))]; dsimp only [fs1]; rw [setSlot_apply, ite_eq_right (by omega)]
        refine ⟨v, hmv, hc2, ?_, by simp (discharger := omega) only [uo]; exact hzS,
          fun hne => absurd hb_fs2 hne, hd_sl.trans hsl,
          fun k hk => by rw [hd_out k (by omega)]; dsimp only [fs1]; rw [setSlot_apply, ite_eq_right (by omega)]; exact hout k hk⟩
        rw [hm_eq]; unfold FlatLink.toPB readLinkAt
        rw [readDirAt_congr (sl1 := fs2.slots) (sl2 := fs.slots) (fun k _ h2 => uo k (by omega))]
        unfold FlatDir.toOptPB readDirAt; rw [hb_fs2, ite_eq_left rfl, hv_eq]
      · exact step_skip hce hp1 hrel)
    (curEnd - pos) pos curEnd cli fs0 m0 le_rfl he hpos ⟨rfl, hm0, hzS0, hzR0', .refl _, fun _ _ => rfl⟩
  exact ⟨hmain.1, fun cli' fs' h => by obtain ⟨m', hm', hc, hm'_eq, _, _, hsl, hout⟩ := hmain.2 cli' fs' h; exact ⟨m', hm', hc, hm'_eq, hsl, hout⟩⟩

private def vnOfSlots (bs : Bytes) (sl : Nat → Nat) : VersionNegotiationPB :=
  { authKey := ({ pos := sl 2, len := sl 3 } : SliceRef).bytes bs
    direction := BitVec.ofNat 32 (sl 4), minVersion := BitVec.ofNat 32 (sl 5)
    chainParams := if sl 6 = 1 then some { maxJump := BitVec.ofNat 32 (sl 7), maxOooKeys := BitVec.ofNat 32 (sl 8) } else none }

private theorem flatCtx_vn (bs : Bytes) {cli pos curEnd : Nat}
    (fs0 : FlatStore) (m0 : VersionNegotiationPB) (he : curEnd ≤ bs.length) (hpos : pos ≤ curEnd)
    (hz6_0 : fs0.slots 6 ≠ 1 → fs0.slots 7 = 0 ∧ fs0.slots 8 = 0) (hm0 : m0 = vnOfSlots bs fs0.slots) :
    LoopEquiv bs pos curEnd VersionNegotiationPB.mergeField 99 m0
      (fun cli' fs' m' => cli' = cli ∧ m' = vnOfSlots bs fs'.slots ∧
        (fs'.slots 6 ≠ 1 → fs'.slots 7 = 0 ∧ fs'.slots 8 = 0) ∧
        SameLists fs' fs0 ∧ ∀ k, (k < 2 ∨ 8 < k) → fs'.slots k = fs0.slots k)
      (flatCtx 4 bs 1 cli pos curEnd fs0) := by
  dsimp only [flatCtx]
  set Rel : Nat → FlatStore → VersionNegotiationPB → Prop := fun c fs m =>
    c = cli ∧ m = vnOfSlots bs fs.slots ∧ (fs.slots 6 ≠ 1 → fs.slots 7 = 0 ∧ fs.slots 8 = 0) ∧
    SameLists fs fs0 ∧ ∀ k, (k < 2 ∨ 8 < k) → fs.slots k = fs0.slots k
  exact flatLoopOn_equiv (flatCtx 3 bs) bs 1 99 VersionNegotiationPB.mergeField
    (fun m t wt b d m' r h => by unfold VersionNegotiationPB.mergeField at h; close_mf_len h) Rel
    (fun c p1 ce tagBV wt fs m hce hp1 _ _ hrel => by
      have ⟨hc, hm_eq, hz6, hsl, hout⟩ := hrel
      have hsc : schemaOf 1 c (fs.slots 81) tagBV.toNat =
          if tagBV.toNat = 1 then .bytes 2 else if tagBV.toNat = 2 then .scalar 4 4
          else if tagBV.toNat = 3 then .scalar 4 5 else if tagBV.toNat = 4 then .subMsg 4 0 else .skip := rfl
      unfold VersionNegotiationPB.mergeField; simp only [tag_beq_lit, decide_eq_true_eq]
      split_ifs <;> (have hscv := hsc; (conv at hscv => rhs; simp +decide only [*, ↓reduceIte]); unfold flatFieldStep; rw [hscv, show ctxDepth 1 = 99 from rfl]; dsimp only)
      · refine step_bytes (fun v => { m with authKey := v }) (Rel := Rel) hce hp1 ?_; intro _ _ _; exact
          ⟨hc, by rw [hm_eq]; unfold vnOfSlots; dsimp only [applyBytesStore]; simp +decide only [setSlot_apply, ↓reduceIte],
           by dsimp only [applyBytesStore]; simp +decide only [setSlot_apply, ↓reduceIte]; exact hz6,
           hsl, fun k hk => by dsimp only [applyBytesStore]; simp (discharger := omega) only [setSlot_apply, ite_eq_right]; exact hout k hk⟩
      · rw [mergeInt32_eq_mergeUint32]
        refine step_u32 (fun v => { m with direction := v }) (Rel := Rel) hce hp1 ?_; intro _; exact
          ⟨hc, by rw [hm_eq]; unfold vnOfSlots; dsimp only; simp +decide only [setSlot_apply, ↓reduceIte, bv32_mod_eq_truncate],
           by dsimp only; simp +decide only [setSlot_apply, ↓reduceIte]; exact hz6,
           hsl, fun k hk => by dsimp only; rw [setSlot_apply, ite_eq_right (by omega)]; exact hout k hk⟩
      · rw [mergeInt32_eq_mergeUint32]
        refine step_u32 (fun v => { m with minVersion := v }) (Rel := Rel) hce hp1 ?_; intro _; exact
          ⟨hc, by rw [hm_eq]; unfold vnOfSlots; dsimp only; simp +decide only [setSlot_apply, ↓reduceIte, bv32_mod_eq_truncate],
           by dsimp only; simp +decide only [setSlot_apply, ↓reduceIte]; exact hz6,
           hsl, fun k hk => by dsimp only; rw [setSlot_apply, ite_eq_right (by omega)]; exact hout k hk⟩
      · refine step_optSubMsg (flatCtx 3 bs) ChainParamsPB.mergeField m.chainParams
          (fun v => { m with chainParams := v }) (Rel := Rel) (childD := 98) hce hp1 fun p0 val hp0v => ?_
        set fs1 : FlatStore := { fs with slots := setSlot fs.slots 6 1 }
        have hm0_cp : m.chainParams.getD default = { maxJump := BitVec.ofNat 32 (fs1.slots 7), maxOooKeys := BitVec.ofNat 32 (fs1.slots 8) } := by
          rw [hm_eq]; unfold vnOfSlots; dsimp only [fs1]; simp +decide only [setSlot_apply, ↓reduceIte]
          by_cases h6_1 : fs.slots 6 = 1
          · simp [h6_1]
          · obtain ⟨z7, z8⟩ := hz6 h6_1; rw [ite_eq_right h6_1, z7, z8]; rfl
        obtain ⟨hpn, hps⟩ := flatCtx_params (rk := 2) bs fs1 (m.chainParams.getD default)
          (Or.inl ⟨rfl, rfl, rfl⟩) (le_trans hp0v hce) (Nat.le_add_right p0 val) hm0_cp
        refine ⟨hpn, fun cli2 fs2 hsub => ?_⟩
        obtain ⟨v, hmv, rfl, hv_eq, hp_sl, hp_out⟩ := hps cli2 fs2 hsub
        have h6_fs2 : fs2.slots 6 = 1 := by rw [hp_out 6 (by decide) (by decide)]; dsimp only [fs1]; simp
        have uo : ∀ j, j ≠ 6 → j ≠ 7 → j ≠ 8 → fs2.slots j = fs.slots j := fun j h6 h7 h8 => by
          rw [hp_out j h7 h8]; dsimp only [fs1]; rw [setSlot_apply, ite_eq_right h6]
        refine ⟨v, hmv, hc, by rw [hm_eq]; unfold vnOfSlots; rw [h6_fs2, ite_eq_left rfl, hv_eq]; simp (discharger := omega) only [uo],
          fun hne => absurd h6_fs2 hne, hp_sl.trans hsl, fun k hk => by rw [uo k (by omega) (by omega) (by omega)]; exact hout k hk⟩
      · exact step_skip hce hp1 hrel)
    (curEnd - pos) pos curEnd cli fs0 m0 le_rfl he hpos ⟨rfl, hm0, hz6_0, .refl _, fun _ _ => rfl⟩

private def ChainRel (bs : Bytes) (fs : FlatStore) (m : ChainPB) : Prop :=
  m.direction = BitVec.ofNat 32 (fs.slots 11) ∧ m.currentEpoch = BitVec.ofNat 64 (fs.slots 12) ∧
  m.nextRoot = ({ pos := fs.slots 13, len := fs.slots 14 } : SliceRef).bytes bs ∧
  m.sendEpoch = BitVec.ofNat 64 (fs.slots 15) ∧
  m.params = (if fs.slots 16 = 1 then some { maxJump := BitVec.ofNat 32 (fs.slots 17), maxOooKeys := BitVec.ofNat 32 (fs.slots 18) } else none) ∧
  fs.slots 19 = min m.links.length 4 ∧ (fs.toFlat.ch.links4).map (·.toPB bs) = m.links.take 4

private theorem links4_congr {fs1 fs2 : FlatStore} (h19 : fs1.slots 19 = fs2.slots 19)
    (hlk : ∀ k, 20 ≤ k → k ≤ 67 → fs1.slots k = fs2.slots k) : fs1.toFlat.ch.links4 = fs2.toFlat.ch.links4 := by
  unfold FlatStore.toFlat slotsToFlat FlatChain.links4; dsimp only
  rw [h19, readLinkAt_congr (fun k h1 h2 => hlk k h1 (by omega)), readLinkAt_congr (fun k h1 h2 => hlk k (by omega) (by omega)),
    readLinkAt_congr (fun k h1 h2 => hlk k (by omega) (by omega)), readLinkAt_congr (fun k h1 h2 => hlk k (by omega) h2)]

private theorem flatCtx_chain (bs : Bytes) {cli pos curEnd : Nat}
    (fs0 : FlatStore) (m0 : ChainPB) (he : curEnd ≤ bs.length) (hpos : pos ≤ curEnd)
    (hz16_0 : fs0.slots 16 ≠ 1 → fs0.slots 17 = 0 ∧ fs0.slots 18 = 0) (hm0 : ChainRel bs fs0 m0) :
    LoopEquiv bs pos curEnd ChainPB.mergeField 99 m0
      (fun _ fs' m' => ChainRel bs fs' m' ∧ (fs'.slots 16 ≠ 1 → fs'.slots 17 = 0 ∧ fs'.slots 18 = 0) ∧
        SameLists fs' fs0 ∧ ∀ k, (k < 11 ∨ 79 < k) → fs'.slots k = fs0.slots k)
      (flatCtx 4 bs 2 cli pos curEnd fs0) := by
  dsimp only [flatCtx]
  set Rel : Nat → FlatStore → ChainPB → Prop := fun _ fs m =>
    ChainRel bs fs m ∧ (fs.slots 16 ≠ 1 → fs.slots 17 = 0 ∧ fs.slots 18 = 0) ∧
    SameLists fs fs0 ∧ ∀ k, (k < 11 ∨ 79 < k) → fs.slots k = fs0.slots k
  exact flatLoopOn_equiv (flatCtx 3 bs) bs 2 99 ChainPB.mergeField
    (fun m t wt b d m' r h => by unfold ChainPB.mergeField at h; close_mf_len h) Rel
    (fun c p1 ce tagBV wt fs m hce hp1 _ _ hrel => by
      have ⟨⟨hdir, hcur, hnr, hse, hcp, h19, hlk4⟩, hz16, hsl, hout⟩ := hrel
      have hsc : schemaOf 2 c (fs.slots 81) tagBV.toNat =
          if tagBV.toNat = 1 then .scalar 4 11 else if tagBV.toNat = 2 then .scalar 5 12
          else if tagBV.toNat = 3 then .subMsg 6 0 else if tagBV.toNat = 4 then .bytes 13
          else if tagBV.toNat = 5 then .scalar 5 15 else if tagBV.toNat = 6 then .subMsg 5 0 else .skip := rfl
      unfold ChainPB.mergeField; simp only [tag_beq_lit, decide_eq_true_eq]
      split_ifs <;> (have hscv := hsc; (conv at hscv => rhs; simp +decide only [*, ↓reduceIte]); unfold flatFieldStep; rw [hscv, show ctxDepth 2 = 99 from rfl]; dsimp only)
      · rw [mergeInt32_eq_mergeUint32]
        refine step_u32 (fun v => { m with direction := v }) (Rel := Rel) hce hp1 ?_; intro _; exact
          ⟨by unfold ChainRel; dsimp only
              rw [links4_congr (fs2 := fs) (by simp) (fun k h1 _ => by dsimp only; rw [setSlot_apply, ite_eq_right (by omega)])]
              simp +decide only [setSlot_apply, ↓reduceIte, bv32_mod_eq_truncate]; exact ⟨trivial, hcur, hnr, hse, hcp, h19, hlk4⟩,
           by dsimp only; simp +decide only [setSlot_apply, ↓reduceIte]; exact hz16,
           hsl, fun k hk => by dsimp only; rw [setSlot_apply, ite_eq_right (by omega)]; exact hout k hk⟩
      · refine step_u64 (fun v => { m with currentEpoch := v }) (Rel := Rel) hce hp1 ?_; intro _; exact
          ⟨by unfold ChainRel; dsimp only
              rw [links4_congr (fs2 := fs) (by simp) (fun k h1 _ => by dsimp only; rw [setSlot_apply, ite_eq_right (by omega)])]
              simp +decide only [setSlot_apply, ↓reduceIte, BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact ⟨hdir, trivial, hnr, hse, hcp, h19, hlk4⟩,
           by dsimp only; simp +decide only [setSlot_apply, ↓reduceIte]; exact hz16,
           hsl, fun k hk => by dsimp only; rw [setSlot_apply, ite_eq_right (by omega)]; exact hout k hk⟩
      · refine step_repSubMsg (flatCtx 3 bs) ChainEpochPB.mergeField m.links
          (fun v => { m with links := v }) (Rel := Rel) (childD := 98) hce hp1 fun p0 val hp0v => ?_
        set cnt := fs.slots 19; set idx := if cnt < 4 then cnt else 4; set cnt' := if cnt < 4 then cnt + 1 else 4
        set b := 20 + 12 * idx; set sl1 := clearRange (setSlot fs.slots 19 cnt') b 12
        set fs1 : FlatStore := { fs with slots := sl1 }
        have hsl1_clr : ∀ j, j < 12 → fs1.slots (b + j) = 0 := fun j hj => by dsimp only [fs1, sl1, clearRange]; rw [ite_eq_left (by omega)]
        have hzS1 : fs1.slots (20 + 12 * idx) ≠ 1 → fs1.slots (20 + 12 * idx + 1) = 0 ∧ fs1.slots (20 + 12 * idx + 3) = 0 ∧ fs1.slots (20 + 12 * idx + 5) = 0 :=
          fun _ => ⟨hsl1_clr 1 (by decide), hsl1_clr 3 (by decide), hsl1_clr 5 (by decide)⟩
        have hzR1 : fs1.slots (26 + 12 * idx) ≠ 1 → fs1.slots (26 + 12 * idx + 1) = 0 ∧ fs1.slots (26 + 12 * idx + 3) = 0 ∧ fs1.slots (26 + 12 * idx + 5) = 0 := fun _ =>
          ⟨by simpa [show b + 7 = 26 + 12 * idx + 1 by omega] using hsl1_clr 7 (by decide),
           by simpa [show b + 9 = 26 + 12 * idx + 3 by omega] using hsl1_clr 9 (by decide),
           by simpa [show b + 11 = 26 + 12 * idx + 5 by omega] using hsl1_clr 11 (by decide)⟩
        have hm0_lk : (default : ChainEpochPB) = (readLinkAt fs1.slots (20 + 12 * idx)).toPB bs := by
          change ({ send := none, recv := none } : ChainEpochPB) = _
          unfold FlatLink.toPB readLinkAt FlatDir.toOptPB readDirAt; dsimp only
          rw [show 20 + 12 * idx + 6 = b + 6 by omega, show 20 + 12 * idx = b + 0 by omega, hsl1_clr 0 (by decide), hsl1_clr 6 (by decide)]; rfl
        obtain ⟨hln, hls⟩ := flatCtx_link bs fs1 default (le_trans hp0v hce) (Nat.le_add_right p0 val) hzS1 hzR1 hm0_lk
        refine ⟨hln, fun cli2 fs2 hsub => ?_⟩
        obtain ⟨v, hmv, rfl, hv_eq, hl_sl, hl_out⟩ := hls cli2 fs2 hsub
        have uo18 : ∀ k, k ≤ 18 → fs2.slots k = fs.slots k := fun k hk => by
          rw [hl_out k (Or.inl (by omega))]; dsimp only [fs1, sl1, clearRange]; rw [ite_eq_right (by omega), setSlot_apply, ite_eq_right (by omega)]
        have h19_fs2 : fs2.slots 19 = cnt' := by
          rw [hl_out 19 (Or.inl (by omega))]; dsimp only [fs1, sl1, clearRange]; rw [ite_eq_right (by omega), setSlot_apply, ite_eq_left rfl]
        have uo_lk : ∀ k, 20 ≤ k → (k < b ∨ b + 11 < k) → fs2.slots k = fs.slots k := fun k hk20 hkb => by
          rw [hl_out k hkb]; dsimp only [fs1, sl1, clearRange]; rw [ite_eq_right (by omega), setSlot_apply, ite_eq_right (by omega)]
        refine ⟨v, hmv, ?_, by simp (discharger := omega) only [uo18]; exact hz16, hl_sl.trans hsl, fun k hk => by
            rw [hl_out k (by dsimp only [b, idx]; split_ifs <;> omega)]
            dsimp only [fs1, sl1, clearRange]; rw [ite_eq_right (by dsimp only [b, idx]; split_ifs <;> omega), setSlot_apply, ite_eq_right (by omega)]; exact hout k hk⟩
        unfold ChainRel; dsimp only; simp (discharger := omega) only [uo18, h19_fs2]
        refine ⟨hdir, hcur, hnr, hse, hcp, by rw [List.length_append, List.length_singleton]; dsimp only [cnt']; split_ifs <;> omega, ?_⟩
        unfold FlatStore.toFlat slotsToFlat FlatChain.links4 at hlk4 ⊢; dsimp only at hlk4 ⊢; rw [h19_fs2]
        have hlk_at : ∀ i, i < cnt → readLinkAt fs2.slots (20 + 12 * i) = readLinkAt fs.slots (20 + 12 * i) :=
          fun i hi => readLinkAt_congr (fun k h1 h2 => uo_lk k (by omega) (Or.inl (by dsimp only [b, idx]; split_ifs <;> omega)))
        refine List.ext_getElem (by simp only [List.length_map, List.length_take, List.length_append, List.length_cons, List.length_nil]; dsimp only [cnt']; split_ifs <;> omega) fun i hi1 hi2 => ?_
        have hi_lt : i < cnt' := by simp only [List.length_map, List.length_take, List.length_cons, List.length_nil] at hi1; omega
        have hi4 : i < 4 := by dsimp only [cnt'] at hi_lt; split_ifs at hi_lt <;> omega
        by_cases hic : i < cnt
        · have hget : ((List.take cnt [readLinkAt fs.slots 20, readLinkAt fs.slots 32, readLinkAt fs.slots 44, readLinkAt fs.slots 56]).map (·.toPB bs))[i]'(by simp; omega) =
              (m.links.take 4)[i]'(by simp; omega) := by dsimp only [cnt]; simp only [← hlk4]
          simp only [List.getElem_map, List.getElem_take, List.getElem_append_left (by omega : i < m.links.length)] at hget ⊢
          rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
            simpa only [List.getElem_cons_zero, List.getElem_cons_succ, hlk_at _ hic] using hget
        · have hicnt : i = cnt ∧ cnt < 4 := by dsimp only [cnt'] at hi_lt; split_ifs at hi_lt <;> omega
          have hml : m.links.length = i := by omega
          simp only [List.getElem_map, List.getElem_take, List.getElem_append_right (Nat.le_of_eq hml), hml, Nat.sub_self, List.getElem_singleton]
          rw [show 20 + 12 * idx = 20 + 12 * i by dsimp only [idx]; rw [ite_eq_left hicnt.2, hicnt.1]] at hv_eq
          rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
            simpa only [List.getElem_cons_zero, List.getElem_cons_succ] using hv_eq.symm
      · refine step_bytes (fun v => { m with nextRoot := v }) (Rel := Rel) hce hp1 ?_; intro p0 val _; exact
          ⟨by unfold ChainRel; dsimp only [applyBytesStore]
              have hl4 := links4_congr (fs1 := applyBytesStore 13 p0 val fs) (fs2 := fs) (by dsimp only [applyBytesStore]; simp)
                (fun k h1 _ => by dsimp only [applyBytesStore]; simp (discharger := omega) only [setSlot_apply, ite_eq_right])
              dsimp only [applyBytesStore] at hl4; rw [hl4]
              simp +decide only [setSlot_apply, ↓reduceIte]; exact ⟨hdir, hcur, trivial, hse, hcp, h19, hlk4⟩,
           by dsimp only [applyBytesStore]; simp +decide only [setSlot_apply, ↓reduceIte]; exact hz16,
           hsl, fun k hk => by dsimp only [applyBytesStore]; simp (discharger := omega) only [setSlot_apply, ite_eq_right]; exact hout k hk⟩
      · refine step_u64 (fun v => { m with sendEpoch := v }) (Rel := Rel) hce hp1 ?_; intro _; exact
          ⟨by unfold ChainRel; dsimp only
              rw [links4_congr (fs2 := fs) (by simp) (fun k h1 _ => by dsimp only; rw [setSlot_apply, ite_eq_right (by omega)])]
              simp +decide only [setSlot_apply, ↓reduceIte, BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact ⟨hdir, hcur, hnr, trivial, hcp, h19, hlk4⟩,
           by dsimp only; simp +decide only [setSlot_apply, ↓reduceIte]; exact hz16,
           hsl, fun k hk => by dsimp only; rw [setSlot_apply, ite_eq_right (by omega)]; exact hout k hk⟩
      · refine step_optSubMsg (flatCtx 3 bs) ChainParamsPB.mergeField m.params
          (fun v => { m with params := v }) (Rel := Rel) (childD := 98) hce hp1 fun p0 val hp0v => ?_
        set fs1 : FlatStore := { fs with slots := setSlot fs.slots 16 1 }
        have hm0_cp : m.params.getD default = { maxJump := BitVec.ofNat 32 (fs1.slots 17), maxOooKeys := BitVec.ofNat 32 (fs1.slots 18) } := by
          rw [hcp]; dsimp only [fs1]; simp +decide only [setSlot_apply, ↓reduceIte]
          by_cases h16_1 : fs.slots 16 = 1
          · simp [h16_1]
          · obtain ⟨z17, z18⟩ := hz16 h16_1; rw [ite_eq_right h16_1, z17, z18]; rfl
        obtain ⟨hpn, hps⟩ := flatCtx_params (rk := 2) bs fs1 (m.params.getD default)
          (Or.inr ⟨rfl, rfl, rfl⟩) (le_trans hp0v hce) (Nat.le_add_right p0 val) hm0_cp
        refine ⟨hpn, fun cli2 fs2 hsub => ?_⟩
        obtain ⟨v, hmv, rfl, hv_eq, hp_sl, hp_out⟩ := hps cli2 fs2 hsub
        have h16_fs2 : fs2.slots 16 = 1 := by rw [hp_out 16 (by decide) (by decide)]; dsimp only [fs1]; simp
        have uo : ∀ j, j ≠ 16 → j ≠ 17 → j ≠ 18 → fs2.slots j = fs.slots j := fun j h16 h17 h18 => by
          rw [hp_out j h17 h18]; dsimp only [fs1]; rw [setSlot_apply, ite_eq_right h16]
        refine ⟨v, hmv, ?_, fun hne => absurd h16_fs2 hne, hp_sl.trans hsl, fun k hk => by rw [uo k (by omega) (by omega) (by omega)]; exact hout k hk⟩
        unfold ChainRel; dsimp only
        rw [links4_congr (fs1 := fs2) (fs2 := fs) (uo 19 (by decide) (by decide) (by decide)) (fun k h1 _ => uo k (by omega) (by omega) (by omega)),
          h16_fs2, ite_eq_left rfl, hv_eq]; simp (discharger := omega) only [uo]
        exact ⟨hdir, hcur, hnr, hse, trivial, h19, hlk4⟩
      · exact step_skip hce hp1 hrel)
    (curEnd - pos) pos curEnd cli fs0 m0 le_rfl he hpos ⟨hm0, hz16_0, .refl _, fun _ _ => rfl⟩

/-! ### 4.6 `GenChunked` (`ctx = 7`) & 11-Variant `V1State` Equivalence -/

private structure GenChunked where
  uc  : Option GenUC := none
  enc : Option PolynomialEncoder := none
  dec : Option PolynomialDecoder := none
  deriving Inhabited

private def GenChunked.mergeField (vt : Nat) (m : GenChunked) (tag : BitVec 32) (wt : WireType)
    (bs : Bytes) (depth : Nat) : Except DecodeErr (GenChunked × Bytes) := do
  if tag == 1#32 then
    let (v, bs') ← mergeOptMessage (GenUC.mergeField (v1MaxBytesTag vt)) wt m.uc bs depth
    .ok ({ m with uc := v }, bs')
  else if decide (v1EncTag vt ≠ 0) && tag == BitVec.ofNat 32 (v1EncTag vt) then
    let (v, bs') ← mergeOptMessage PolynomialEncoder.mergeField wt m.enc bs depth
    .ok ({ m with enc := v }, bs')
  else if decide (v1DecTag vt ≠ 0) && tag == BitVec.ofNat 32 (v1DecTag vt) then
    let (v, bs') ← mergeOptMessage PolynomialDecoder.mergeField wt m.dec bs depth
    .ok ({ m with dec := v }, bs')
  else let bs' ← skipField wt tag bs depth; .ok (m, bs')

private def GenChunked.encodeRaw (vt : Nat) (m : GenChunked) : Bytes :=
  encodeOptMessage GenUC.encodeRaw 1#32 m.uc ++
  (if v1EncTag vt ≠ 0 then
    encodeOptMessage PolynomialEncoder.encodeRaw (BitVec.ofNat 32 (v1EncTag vt)) m.enc
   else []) ++
  (if v1DecTag vt ≠ 0 then
    encodeOptMessage PolynomialDecoder.encodeRaw (BitVec.ofNat 32 (v1DecTag vt)) m.dec
   else [])

private theorem genChunked_mf_len_le (vt : Nat) :
    ∀ m t wt b d m' r, (GenChunked.mergeField vt m t wt b d).toOption = some (m', r) →
      r.length ≤ b.length := by
  intro m t wt b d m' r h; unfold GenChunked.mergeField at h; close_mf_len h

private theorem v1EncTag_lt (vt : Nat) : v1EncTag vt < 2 ^ 32 := by unfold v1EncTag; split <;> decide
private theorem v1DecTag_lt (vt : Nat) : v1DecTag vt < 2 ^ 32 := by unfold v1DecTag; split <;> decide

private def genChunkedOfStore (bs : Bytes) (fs : FlatStore) : GenChunked :=
  { uc := if fs.slots 82 = 1 then some (genUCOfSlots bs fs.slots) else none
    enc := if fs.slots 95 = 1 then
      some { idx := BitVec.ofNat 32 (fs.slots 96)
             pts := fs.encPtsRev.reverse.map (·.bytes bs)
             polys := fs.encPolysRev.reverse.map (·.bytes bs) }
      else none
    dec := if fs.slots 99 = 1 then
      some { ptsNeeded := BitVec.ofNat 32 (fs.slots 100)
             polys := BitVec.ofNat 32 (fs.slots 101)
             pts := fs.decPtsRev.reverse.map (·.bytes bs)
             isComplete := decide (fs.slots 103 = 1) }
      else none }

private def GenChunkedInv (vt : Nat) (fs : FlatStore) : Prop :=
  fs.slots 81 = vt ∧
  (fs.slots 82 ≠ 1 →
    fs.slots 83 = 0 ∧ fs.slots 84 = 0 ∧ fs.slots 90 = 0 ∧ fs.slots 92 = 0 ∧ fs.slots 94 = 0) ∧
  (fs.slots 84 ≠ 1 → fs.slots 86 = 0 ∧ fs.slots 88 = 0) ∧
  (fs.slots 95 ≠ 1 → fs.slots 96 = 0 ∧ fs.encPtsRev = [] ∧ fs.encPolysRev = []) ∧
  (fs.slots 99 ≠ 1 →
    fs.slots 100 = 0 ∧ fs.slots 101 = 0 ∧ fs.slots 103 = 0 ∧ fs.decPtsRev = []) ∧
  (v1EncTag vt = 0 → fs.slots 95 ≠ 1) ∧
  (v1DecTag vt = 0 → fs.slots 99 ≠ 1)

private theorem genChunked_encodeRaw_eq (bs : Bytes) {vt : Nat} {fs : FlatStore}
    (hvt0 : vt ≠ 0) (hinv : GenChunkedInv vt fs) :
    encodeMessage id (BitVec.ofNat 32 vt)
      (GenChunked.encodeRaw vt (genChunkedOfStore bs fs)) =
      fs.toFlat.v1.encodeRawBytes bs := by
  obtain ⟨h81, _, _, _, _, henc0, hdec0⟩ := hinv
  unfold FlatStore.toFlat slotsToFlat FlatV1.encodeRawBytes GenChunked.encodeRaw
    genChunkedOfStore genUCOfSlots GenUC.encodeRaw ProtoAuthenticator.encodeRaw
    PolynomialEncoder.encodeRaw PolynomialDecoder.encodeRaw
  dsimp only
  rw [h81, ite_eq_right hvt0, encodeOptMessage_eq_if]
  have h1 : (if v1EncTag vt ≠ 0 then
      encodeOptMessage (fun (m : PolynomialEncoder) => encodeUint32Field 1#32 m.idx ++ encodeRepeatedBytes 2#32 m.pts ++
        encodeRepeatedBytes 3#32 m.polys) (BitVec.ofNat 32 (v1EncTag vt))
        (if fs.slots 95 = 1 then some (PolynomialEncoder.mk (BitVec.ofNat 32 (fs.slots 96))
          (fs.encPtsRev.reverse.map (·.bytes bs)) (fs.encPolysRev.reverse.map (·.bytes bs))) else none)
      else []) =
      if fs.slots 95 = 1 then encodeMessage id (BitVec.ofNat 32 (v1EncTag vt))
        (encodeUint32Field 1#32 (BitVec.ofNat 32 (fs.slots 96)) ++
         encodeRepeatedBytes 2#32 (fs.encPtsRev.reverse.map (·.bytes bs)) ++
         encodeRepeatedBytes 3#32 (fs.encPolysRev.reverse.map (·.bytes bs))) else [] := by
    by_cases he : v1EncTag vt = 0
    · rw [ite_eq_right (not_not.mpr he), ite_eq_right (henc0 he)]
    · rw [ite_eq_left he, encodeOptMessage_eq_if]
  have h2 : (if v1DecTag vt ≠ 0 then
      encodeOptMessage (fun (m : PolynomialDecoder) => encodeUint32Field 1#32 m.ptsNeeded ++ encodeUint32Field 2#32 m.polys ++
        encodeRepeatedBytes 3#32 m.pts ++ encodeBoolField 4#32 m.isComplete) (BitVec.ofNat 32 (v1DecTag vt))
        (if fs.slots 99 = 1 then some (PolynomialDecoder.mk (BitVec.ofNat 32 (fs.slots 100))
          (BitVec.ofNat 32 (fs.slots 101)) (fs.decPtsRev.reverse.map (·.bytes bs))
          (decide (fs.slots 103 = 1))) else none)
      else []) =
      if fs.slots 99 = 1 then encodeMessage id (BitVec.ofNat 32 (v1DecTag vt))
        (encodeUint32Field 1#32 (BitVec.ofNat 32 (fs.slots 100)) ++
         encodeUint32Field 2#32 (BitVec.ofNat 32 (fs.slots 101)) ++
         encodeRepeatedBytes 3#32 (fs.decPtsRev.reverse.map (·.bytes bs)) ++
         encodeBoolField 4#32 (decide (fs.slots 103 = 1))) else [] := by
    by_cases hd : v1DecTag vt = 0
    · rw [ite_eq_right (not_not.mpr hd), ite_eq_right (hdec0 hd)]
    · rw [ite_eq_left hd, encodeOptMessage_eq_if]
  rw [h1, h2, encodeOptMessage_eq_if]

private theorem flatCtx_genChunked (bs : Bytes) {vt cli pos curEnd : Nat}
    (fs0 : FlatStore) (m0 : GenChunked) (he : curEnd ≤ bs.length) (hpos : pos ≤ curEnd)
    (hinv0 : GenChunkedInv vt fs0) (hm0 : m0 = genChunkedOfStore bs fs0) :
    LoopEquiv bs pos curEnd (GenChunked.mergeField vt) 98 m0
      (fun cli' fs' m' => cli' = cli ∧ m' = genChunkedOfStore bs fs' ∧ GenChunkedInv vt fs' ∧
        ∀ k, (k < 82 ∨ 103 < k) → fs'.slots k = fs0.slots k)
      (flatCtx 3 bs 7 cli pos curEnd fs0) := by
  dsimp only [flatCtx]
  set Rel : Nat → FlatStore → GenChunked → Prop := fun c fs m =>
    c = cli ∧ m = genChunkedOfStore bs fs ∧ GenChunkedInv vt fs ∧ ∀ k, (k < 82 ∨ 103 < k) → fs.slots k = fs0.slots k
  exact flatLoopOn_equiv (flatCtx 2 bs) bs 7 98 (GenChunked.mergeField vt) (genChunked_mf_len_le vt) Rel
    (fun c p1 ce tagBV wt fs m hce hp1 _ _ hrel => by
      have ⟨hc, hm_eq, ⟨h81, hz82, hz84, hz95, hz99, henc0, hdec0⟩, hout⟩ := hrel
      have hsc : schemaOf 7 c (fs.slots 81) tagBV.toNat =
          if tagBV.toNat = 1 then .subMsg 10 0
          else if v1EncTag vt ≠ 0 ∧ tagBV.toNat = v1EncTag vt then .subMsg 11 0
          else if v1DecTag vt ≠ 0 ∧ tagBV.toNat = v1DecTag vt then .subMsg 12 0 else .skip := by
        unfold schemaOf; rw [h81]; simp +decide only [↓reduceIte]
      unfold GenChunked.mergeField
      simp only [tag_beq_lit, tag_beq_eq (v1EncTag_lt vt), tag_beq_eq (v1DecTag_lt vt), Bool.and_eq_true, decide_eq_true_eq]
      split_ifs with h1 h2 h3 <;> (have hscv := hsc; (try rw [ite_eq_left h1] at hscv); (try rw [ite_eq_right h1] at hscv); (try rw [ite_eq_left h2] at hscv); (try rw [ite_eq_right h2] at hscv); (try rw [ite_eq_left h3] at hscv); (try rw [ite_eq_right h3] at hscv); unfold flatFieldStep; rw [hscv, show ctxDepth 7 = 98 from rfl]; dsimp only)
      · refine step_optSubMsg (flatCtx 2 bs) (GenUC.mergeField (v1MaxBytesTag vt)) m.uc
          (fun v => { m with uc := v }) (Rel := Rel) (childD := 97) hce hp1 fun p0 val hp0v => ?_
        set fs1 : FlatStore := { fs with slots := setSlot fs.slots 82 1 }
        have h81_1 : fs1.slots 81 = vt := by dsimp only [fs1]; simp +decide [setSlot_apply, h81]
        have hm0_uc : m.uc.getD default = genUCOfSlots bs fs1.slots := by
          rw [hm_eq]; unfold genChunkedOfStore genUCOfSlots; dsimp only [fs1]; simp +decide only [setSlot_apply, ↓reduceIte]
          by_cases h82_1 : fs.slots 82 = 1
          · simp [h82_1]
          · obtain ⟨z83, z84, z90, z92, z94⟩ := hz82 h82_1
            rw [ite_eq_right h82_1, z83, z84, ite_eq_right (by decide : (0 : Nat) ≠ 1), z90, z92, z94,
              sliceRef_zero_bytes, sliceRef_zero_bytes, sliceRef_zero_bytes]; rfl
        have huc_res := flatCtx_genUC (cli := c) bs fs1 (m.uc.getD default) (le_trans hp0v hce) (Nat.le_add_right p0 val)
          (by dsimp only [fs1]; simp +decide only [setSlot_apply, ↓reduceIte]; exact hz84) hm0_uc
        rw [h81_1] at huc_res; obtain ⟨hucn, hucs⟩ := huc_res
        refine ⟨hucn, fun cli2 fs2 hsub => ?_⟩
        obtain ⟨v, hmv, rfl, hv_eq, hz84_2, ⟨he1, he2, hd1⟩, hu_out⟩ := hucs cli2 fs2 hsub
        have h82_fs2 : fs2.slots 82 = 1 := by rw [hu_out 82 (Or.inl (by decide))]; dsimp only [fs1]; simp
        have uo : ∀ j, (j < 83 ∨ 94 < j) → j ≠ 82 → fs2.slots j = fs.slots j := fun j hj h82 => by
          rw [hu_out j hj]; dsimp only [fs1]; rw [setSlot_apply, ite_eq_right h82]
        refine ⟨v, hmv, hc,
          by rw [hm_eq]; unfold genChunkedOfStore; rw [h82_fs2, ite_eq_left rfl, hv_eq, he1, he2, hd1]; simp (discharger := omega) only [uo]; rfl,
          ⟨(uo 81 (Or.inl (by decide)) (by decide)).trans h81, fun hne => absurd h82_fs2 hne, hz84_2,
           by simp (discharger := omega) only [uo, he1, he2]; exact hz95,
           by simp (discharger := omega) only [uo, hd1]; exact hz99,
           by rw [uo 95 (Or.inr (by decide)) (by decide)]; exact henc0,
           by rw [uo 99 (Or.inr (by decide)) (by decide)]; exact hdec0⟩,
          fun k hk => by rw [uo k (by omega) (by omega)]; exact hout k hk⟩
      · refine step_optSubMsg (flatCtx 2 bs) PolynomialEncoder.mergeField m.enc
          (fun v => { m with enc := v }) (Rel := Rel) (childD := 97) hce hp1 fun p0 val hp0v => ?_
        set fs1 : FlatStore := { fs with slots := setSlot fs.slots 95 1 }
        have hm0_enc : m.enc.getD default =
            { idx := BitVec.ofNat 32 (fs1.slots 96), pts := fs1.encPtsRev.reverse.map (·.bytes bs), polys := fs1.encPolysRev.reverse.map (·.bytes bs) } := by
          rw [hm_eq]; unfold genChunkedOfStore; dsimp only [fs1]; simp +decide only [setSlot_apply, ↓reduceIte]
          by_cases h95_1 : fs.slots 95 = 1
          · simp [h95_1]
          · obtain ⟨z96, zep, zepy⟩ := hz95 h95_1; rw [ite_eq_right h95_1, z96, zep, zepy]; rfl
        obtain ⟨hen, hes⟩ := flatCtx_polyEnc bs fs1 (m.enc.getD default) (le_trans hp0v hce) (Nat.le_add_right p0 val) hm0_enc
        refine ⟨hen, fun cli2 fs2 hsub => ?_⟩
        obtain ⟨v, hmv, rfl, hv_eq, hd1, he_out⟩ := hes cli2 fs2 hsub
        have h95_fs2 : fs2.slots 95 = 1 := by rw [he_out 95 (by decide)]; dsimp only [fs1]; simp
        have uo : ∀ j, j ≠ 95 → j ≠ 96 → fs2.slots j = fs.slots j := fun j h95 h96 => by
          rw [he_out j h96]; dsimp only [fs1]; rw [setSlot_apply, ite_eq_right h95]
        have huc_slots := genUCOfSlots_congr bs (fun k h1 h2 => uo k (by omega) (by omega))
        refine ⟨v, hmv, hc,
          by rw [hm_eq]; unfold genChunkedOfStore; rw [huc_slots, h95_fs2, ite_eq_left rfl, hv_eq, hd1]; simp (discharger := omega) only [uo]; rfl,
          ⟨(uo 81 (by decide) (by decide)).trans h81,
           by simp (discharger := omega) only [uo]; exact hz82,
           by simp (discharger := omega) only [uo]; exact hz84,
           fun hne => absurd h95_fs2 hne,
           by simp (discharger := omega) only [uo, hd1]; exact hz99,
           fun h0 => absurd h0 h2.1, by rw [uo 99 (by decide) (by decide)]; exact hdec0⟩,
          fun k hk => by rw [uo k (by omega) (by omega)]; exact hout k hk⟩
      · refine step_optSubMsg (flatCtx 2 bs) PolynomialDecoder.mergeField m.dec
          (fun v => { m with dec := v }) (Rel := Rel) (childD := 97) hce hp1 fun p0 val hp0v => ?_
        set fs1 : FlatStore := { fs with slots := setSlot fs.slots 99 1 }
        have hm0_dec : m.dec.getD default =
            { ptsNeeded := BitVec.ofNat 32 (fs1.slots 100), polys := BitVec.ofNat 32 (fs1.slots 101),
              pts := fs1.decPtsRev.reverse.map (·.bytes bs), isComplete := decide (fs1.slots 103 = 1) } := by
          rw [hm_eq]; unfold genChunkedOfStore; dsimp only [fs1]; simp +decide only [setSlot_apply, ↓reduceIte]
          by_cases h99_1 : fs.slots 99 = 1
          · simp [h99_1]
          · obtain ⟨z100, z101, z103, zdp⟩ := hz99 h99_1; rw [ite_eq_right h99_1, z100, z101, z103, zdp]; rfl
        obtain ⟨hdn, hds⟩ := flatCtx_polyDec bs fs1 (m.dec.getD default) (le_trans hp0v hce) (Nat.le_add_right p0 val) hm0_dec
        refine ⟨hdn, fun cli2 fs2 hsub => ?_⟩
        obtain ⟨v, hmv, rfl, hv_eq, he1, he2, hd_out⟩ := hds cli2 fs2 hsub
        have h99_fs2 : fs2.slots 99 = 1 := by rw [hd_out 99 (by decide) (by decide) (by decide)]; dsimp only [fs1]; simp
        have uo : ∀ j, j ≠ 99 → j ≠ 100 → j ≠ 101 → j ≠ 103 → fs2.slots j = fs.slots j := fun j h99 h100 h101 h103 => by
          rw [hd_out j h100 h101 h103]; dsimp only [fs1]; rw [setSlot_apply, ite_eq_right h99]
        have huc_slots := genUCOfSlots_congr bs (fun k h1 h2 => uo k (by omega) (by omega) (by omega) (by omega))
        refine ⟨v, hmv, hc,
          by rw [hm_eq]; unfold genChunkedOfStore; rw [huc_slots, he1, he2, h99_fs2, ite_eq_left rfl, hv_eq]; simp (discharger := omega) only [uo]; rfl,
          ⟨(uo 81 (by decide) (by decide) (by decide) (by decide)).trans h81,
           by simp (discharger := omega) only [uo]; exact hz82,
           by simp (discharger := omega) only [uo]; exact hz84,
           by simp (discharger := omega) only [uo, he1, he2]; exact hz95,
           fun hne => absurd h99_fs2 hne, by rw [uo 95 (by decide) (by decide) (by decide) (by decide)]; exact henc0,
           fun h0 => absurd h0 h3.1⟩,
          fun k hk => by rw [uo k (by omega) (by omega) (by omega) (by omega)]; exact hout k hk⟩
      · exact step_skip hce hp1 hrel)
    (curEnd - pos) pos curEnd cli fs0 m0 le_rfl he hpos ⟨rfl, hm0, hinv0, fun _ _ => rfl⟩

/-! ### 4.7 Generic `Unchunked` / `Chunked` Simulations, `flatCtx_v1` (`ctx = 3`), & Top-Level `flatCtx_top` (`ctx = 0`) -/

private def OptRel {A B : Type} (R : A → B → Prop) : Option A → Option B → Prop
  | none, none => True
  | some a, some b => R a b
  | _, _ => False

private theorem optRel_getD {A B : Type} [Inhabited A] [Inhabited B]
    {R : A → B → Prop} {oa : Option A} {ob : Option B}
    (h0 : R default default) (hr : OptRel R oa ob) :
    R (oa.getD default) (ob.getD default) := by
  cases oa <;> cases ob <;> simp [OptRel] at hr ⊢
  · exact h0
  · exact hr

private theorem optRel_encode {A B : Type} {R : A → B → Prop}
    {encA : A → Bytes} {encB : B → Bytes} (tag : BitVec 32)
    {oa : Option A} {ob : Option B}
    (henc : ∀ a b, R a b → encA a = encB b) (hr : OptRel R oa ob) :
    encodeOptMessage encA tag oa = encodeOptMessage encB tag ob := by
  cases oa <;> cases ob <;> simp [OptRel, encodeOptMessage, encodeMessage] at hr ⊢
  rw [henc _ _ hr]

private structure MsgSim {A B : Type} [Inhabited A] [Inhabited B]
    (mfA : A → BitVec 32 → WireType → Bytes → Nat → Except DecodeErr (A × Bytes))
    (mfB : B → BitVec 32 → WireType → Bytes → Nat → Except DecodeErr (B × Bytes))
    (encA : A → Bytes) (encB : B → Bytes) (R : A → B → Prop) : Prop where
  def_rel : R default default
  enc_eq : ∀ a b, R a b → encA a = encB b
  loop_sim : ∀ (s : Bytes) (a : A) (b : B) (d : Nat), R a b →
    ((mergeFieldsLoop mfA s.length a s d).toOption = none ↔
      (mergeFieldsLoop mfB s.length b s d).toOption = none) ∧
    (∀ a', (mergeFieldsLoop mfA s.length a s d).toOption = some a' →
      ∃ b', (mergeFieldsLoop mfB s.length b s d).toOption = some b' ∧ R a' b')

private theorem sim_bind_same {X A B : Type} (mx : Except DecodeErr (X × Bytes))
    (fA : X → A) (fB : X → B) {R : A → B → Prop}
    (hR : ∀ x, R (fA x) (fB x)) :
    ((mx >>= fun (v, bs') => .ok (fA v, bs')).toOption = none ↔
      (mx >>= fun (v, bs') => .ok (fB v, bs')).toOption = none) ∧
    (∀ a' r, (mx >>= fun (v, bs') => .ok (fA v, bs')).toOption = some (a', r) →
      ∃ b', (mx >>= fun (v, bs') => .ok (fB v, bs')).toOption = some (b', r) ∧ R a' b') := by
  rw [except_bind_toOption, except_bind_toOption]
  cases mx.toOption with
  | none => exact ⟨by simp, fun _ _ h => by cases h⟩
  | some pr =>
    rcases pr with ⟨x, r0⟩
    simp only [Option.bind, Except.toOption, Option.some.injEq, Prod.mk.injEq]
    exact ⟨by simp, fun a' r ⟨ha, hr⟩ => ⟨fB x, ⟨rfl, hr⟩, by rw [← ha]; exact hR x⟩⟩

private theorem sim_skip_same {A B : Type} (wt : WireType) (t : BitVec 32) (s : Bytes) (d : Nat)
    (a : A) (b : B) {R : A → B → Prop} (hr : R a b) :
    ((skipField wt t s d >>= fun bs' => .ok (a, bs')).toOption = none ↔
      (skipField wt t s d >>= fun bs' => .ok (b, bs')).toOption = none) ∧
    (∀ a' r, (skipField wt t s d >>= fun bs' => .ok (a, bs')).toOption = some (a', r) →
      ∃ b', (skipField wt t s d >>= fun bs' => .ok (b, bs')).toOption = some (b', r) ∧ R a' b') := by
  rw [except_bind_toOption, except_bind_toOption]
  cases (skipField wt t s d).toOption with
  | none => exact ⟨by simp, fun _ _ h => by cases h⟩
  | some r0 =>
    simp only [Option.bind, Except.toOption, Option.some.injEq, Prod.mk.injEq]
    exact ⟨by simp, fun a' r ⟨ha, hr0⟩ => ⟨b, ⟨rfl, hr0⟩, by rw [← ha]; exact hr⟩⟩

private theorem sim_optMsg_bind {A B P Q : Type} [Inhabited A] [Inhabited B]
    {mfA : A → BitVec 32 → WireType → Bytes → Nat → Except DecodeErr (A × Bytes)}
    {mfB : B → BitVec 32 → WireType → Bytes → Nat → Except DecodeErr (B × Bytes)}
    {encA : A → Bytes} {encB : B → Bytes} {R0 : A → B → Prop}
    (hsim : MsgSim mfA mfB encA encB R0)
    (wt : WireType) (oa : Option A) (ob : Option B) (s : Bytes) (d : Nat)
    (fA : Option A → P) (fB : Option B → Q) {RPQ : P → Q → Prop}
    (hr0 : OptRel R0 oa ob)
    (hf : ∀ x y, R0 x y → RPQ (fA (some x)) (fB (some y))) :
    ((mergeOptMessage mfA wt oa s d >>= fun (v, bs') => .ok (fA v, bs')).toOption = none ↔
      (mergeOptMessage mfB wt ob s d >>= fun (v, bs') => .ok (fB v, bs')).toOption = none) ∧
    (∀ p' r, (mergeOptMessage mfA wt oa s d >>= fun (v, bs') => .ok (fA v, bs')).toOption =
        some (p', r) →
      ∃ q', (mergeOptMessage mfB wt ob s d >>= fun (v, bs') => .ok (fB v, bs')).toOption =
              some (q', r) ∧ RPQ p' q') := by
  change ((mergeOptMessage mfA wt oa s d >>= fun x => .ok (fA x.1, x.2)).toOption = none ↔
          (mergeOptMessage mfB wt ob s d >>= fun x => .ok (fB x.1, x.2)).toOption = none) ∧
         (∀ p' r, (mergeOptMessage mfA wt oa s d >>= fun x => .ok (fA x.1, x.2)).toOption = some (p', r) →
          ∃ q', (mergeOptMessage mfB wt ob s d >>= fun x => .ok (fB x.1, x.2)).toOption = some (q', r) ∧
                RPQ p' q')
  rw [optMsg_bind_toOption mfA wt oa s d fA, optMsg_bind_toOption mfB wt ob s d fB,
    mergeMessage_toOption, mergeMessage_toOption]
  by_cases hw : (wt == .lengthDelimited) = true
  · simp only [hw, ↓reduceIte]
    cases d with
    | zero => simp only [Option.map_none]; exact ⟨by simp, fun _ _ h => by cases h⟩
    | succ d' =>
      cases (decodeVarint s).toOption with
      | none => simp only [Option.map_none]; exact ⟨by simp, fun _ _ h => by cases h⟩
      | some pr =>
        rcases pr with ⟨lenBV, r0⟩
        by_cases hlt : r0.length < lenBV.toNat
        · simp only [hlt, ↓reduceIte, Option.map_none]
          exact ⟨by simp, fun _ _ h => by cases h⟩
        · simp only [hlt, ↓reduceIte]
          obtain ⟨hn, hs⟩ := hsim.loop_sim (r0.take lenBV.toNat) (oa.getD default)
            (ob.getD default) d' (optRel_getD hsim.def_rel hr0)
          cases hma : (mergeFieldsLoop mfA (r0.take lenBV.toNat).length (oa.getD default)
              (r0.take lenBV.toNat) d').toOption with
          | none =>
            rw [hn.mp hma]; simp only [Option.map_none]
            exact ⟨by simp, fun _ _ h => by cases h⟩
          | some x =>
            obtain ⟨y, hmb, hxy⟩ := hs x hma
            rw [hmb]
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
            exact ⟨by simp, fun p' r ⟨hp, hr⟩ =>
              ⟨fB (some y), ⟨rfl, hr⟩, by rw [← hp]; exact hf x y hxy⟩⟩
  · simp only [hw, Bool.false_eq_true, ↓reduceIte, Option.map_none]
    exact ⟨by simp, fun _ _ h => by cases h⟩

private def UcRel {U : Type} (maxB : Nat)
    (mkU : BitVec 64 → Option ProtoAuthenticator → Bytes → Bytes → Bytes → U)
    (g : GenUC) (u : U) : Prop :=
  u = mkU g.epoch g.auth g.b3 g.b4 g.b5 ∧
  (maxB < 3 → g.b3 = []) ∧ (maxB < 4 → g.b4 = []) ∧ (maxB < 5 → g.b5 = [])

private def ChunkRel {U C : Type} (RU : GenUC → U → Prop)
    (mkC : Option U → Option PolynomialEncoder → Option PolynomialDecoder → C)
    (g : GenChunked) (c : C) : Prop :=
  ∃ u, c = mkC u g.enc g.dec ∧ OptRel RU g.uc u

private theorem mk_uc {U : Type} [Inhabited U] (maxB : Nat)
    (mkU : BitVec 64 → Option ProtoAuthenticator → Bytes → Bytes → Bytes → U)
    (mfU : U → BitVec 32 → WireType → Bytes → Nat → Except DecodeErr (U × Bytes))
    (encU : U → Bytes)
    (hsurj : ∀ u, ∃ e a x3 x4 x5, u = mkU e a x3 x4 x5)
    (hdef : (default : U) = mkU 0#64 none [] [] [])
    (hmf_eq : ∀ e a x3 x4 x5 t wt s d, mfU (mkU e a x3 x4 x5) t wt s d = do
      if t == 1#32 then let (v, bs') ← mergeUint64 wt s; .ok (mkU v a x3 x4 x5, bs')
      else if t == 2#32 then
        let (v, bs') ← mergeOptMessage ProtoAuthenticator.mergeField wt a s d; .ok (mkU e v x3 x4 x5, bs')
      else if decide (3 ≤ maxB) && t == 3#32 then let (v, bs') ← mergeBytes wt s; .ok (mkU e a v x4 x5, bs')
      else if decide (4 ≤ maxB) && t == 4#32 then let (v, bs') ← mergeBytes wt s; .ok (mkU e a x3 v x5, bs')
      else if decide (5 ≤ maxB) && t == 5#32 then let (v, bs') ← mergeBytes wt s; .ok (mkU e a x3 x4 v, bs')
      else let bs' ← skipField wt t s d; .ok (mkU e a x3 x4 x5, bs'))
    (henc_eq : ∀ e a x3 x4 x5,
      (maxB < 3 → x3 = []) → (maxB < 4 → x4 = []) → (maxB < 5 → x5 = []) →
      encU (mkU e a x3 x4 x5) = GenUC.encodeRaw ⟨e, a, x3, x4, x5⟩) :
    MsgSim (GenUC.mergeField maxB) mfU GenUC.encodeRaw encU (UcRel maxB mkU) := by
  have hmfU_le : ∀ u t wt b d u' r, (mfU u t wt b d).toOption = some (u', r) → r.length ≤ b.length := by
    intro u t wt b d u' r h; obtain ⟨e, a, x3, x4, x5, rfl⟩ := hsurj u; rw [hmf_eq] at h; close_mf_len h
  refine ⟨⟨hdef, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩,
    fun g _ ⟨h, z3, z4, z5⟩ => by subst h; exact (henc_eq _ _ _ _ _ z3 z4 z5).symm,
    fun s g u d hr => mergeFieldsLoop_sim (GenUC.mergeField maxB) (genUC_mf_len_le maxB) mfU hmfU_le (UcRel maxB mkU)
      (fun a b t wt s d ⟨hb, z3, z4, z5⟩ => by
        subst hb; rw [hmf_eq]; unfold GenUC.mergeField
        simp only [Bool.and_comm (x := t == 3#32), Bool.and_comm (x := t == 4#32), Bool.and_comm (x := t == 5#32)]
        split_ifs with h1 h2 h3 h4 h5
        · exact sim_bind_same (R := UcRel maxB mkU) _ (fun v => { a with epoch := v }) (fun v => mkU v a.auth a.b3 a.b4 a.b5) (fun _ => ⟨rfl, z3, z4, z5⟩)
        · exact sim_bind_same (R := UcRel maxB mkU) _ (fun v => { a with auth := v }) (fun v => mkU a.epoch v a.b3 a.b4 a.b5) (fun _ => ⟨rfl, z3, z4, z5⟩)
        · have hle3 : 3 ≤ maxB := of_decide_eq_true (Bool.and_eq_true_iff.mp h3).1
          exact sim_bind_same (R := UcRel maxB mkU) _ (fun v => { a with b3 := v }) (fun v => mkU a.epoch a.auth v a.b4 a.b5) (fun _ => ⟨rfl, fun h => by omega, z4, z5⟩)
        · have hle4 : 4 ≤ maxB := of_decide_eq_true (Bool.and_eq_true_iff.mp h4).1
          exact sim_bind_same (R := UcRel maxB mkU) _ (fun v => { a with b4 := v }) (fun v => mkU a.epoch a.auth a.b3 v a.b5) (fun _ => ⟨rfl, z3, fun h => by omega, z5⟩)
        · have hle5 : 5 ≤ maxB := of_decide_eq_true (Bool.and_eq_true_iff.mp h5).1
          exact sim_bind_same (R := UcRel maxB mkU) _ (fun v => { a with b5 := v }) (fun v => mkU a.epoch a.auth a.b3 a.b4 v) (fun _ => ⟨rfl, z3, z4, fun h => by omega⟩)
        · exact sim_skip_same wt t s d a (mkU a.epoch a.auth a.b3 a.b4 a.b5) (R := UcRel maxB mkU) ⟨rfl, z3, z4, z5⟩)
      s.length s le_rfl g u d hr⟩

private theorem mk_chunk {U C : Type} [Inhabited U] [Inhabited C]
    {vt : Nat} {mfU : U → BitVec 32 → WireType → Bytes → Nat → Except DecodeErr (U × Bytes)}
    {encU : U → Bytes} {RU : GenUC → U → Prop}
    (huc : MsgSim (GenUC.mergeField (v1MaxBytesTag vt)) mfU GenUC.encodeRaw encU RU)
    (mkC : Option U → Option PolynomialEncoder → Option PolynomialDecoder → C)
    (mfC : C → BitVec 32 → WireType → Bytes → Nat → Except DecodeErr (C × Bytes))
    (encC : C → Bytes)
    (hsurj : ∀ c, ∃ u e dc, c = mkC u e dc) (hdef : (default : C) = mkC none none none)
    (hmf_eq : ∀ u e dc t wt s d, mfC (mkC u e dc) t wt s d = do
      if t == 1#32 then let (v, bs') ← mergeOptMessage mfU wt u s d; .ok (mkC v e dc, bs')
      else if decide (v1EncTag vt ≠ 0) && t == BitVec.ofNat 32 (v1EncTag vt) then
        let (v, bs') ← mergeOptMessage PolynomialEncoder.mergeField wt e s d; .ok (mkC u v dc, bs')
      else if decide (v1DecTag vt ≠ 0) && t == BitVec.ofNat 32 (v1DecTag vt) then
        let (v, bs') ← mergeOptMessage PolynomialDecoder.mergeField wt dc s d; .ok (mkC u e v, bs')
      else let bs' ← skipField wt t s d; .ok (mkC u e dc, bs'))
    (henc_eq : ∀ u e dc, encC (mkC u e dc) =
      encodeOptMessage encU 1#32 u ++
      (if v1EncTag vt ≠ 0 then encodeOptMessage PolynomialEncoder.encodeRaw (BitVec.ofNat 32 (v1EncTag vt)) e else []) ++
      (if v1DecTag vt ≠ 0 then encodeOptMessage PolynomialDecoder.encodeRaw (BitVec.ofNat 32 (v1DecTag vt)) dc else [])) :
    MsgSim (GenChunked.mergeField vt) mfC (GenChunked.encodeRaw vt) encC (ChunkRel RU mkC) := by
  have hmfC_le : ∀ c t wt b d c' r, (mfC c t wt b d).toOption = some (c', r) → r.length ≤ b.length := by
    intro c t wt b d c' r h; obtain ⟨u, e, dc, rfl⟩ := hsurj c; rw [hmf_eq] at h; close_mf_len h
  refine ⟨⟨none, hdef, trivial⟩,
    fun g _ ⟨u, h, hru⟩ => by subst h; unfold GenChunked.encodeRaw; rw [henc_eq, optRel_encode 1#32 huc.enc_eq hru],
    fun s g c d hr => mergeFieldsLoop_sim (GenChunked.mergeField vt) (genChunked_mf_len_le vt) mfC hmfC_le (ChunkRel RU mkC)
      (fun a b t wt s d ⟨u, hb, hru⟩ => by
        subst hb; rw [hmf_eq]; unfold GenChunked.mergeField
        split_ifs
        · refine sim_optMsg_bind (RPQ := ChunkRel RU mkC) huc wt a.uc u s d (fun v => { a with uc := v }) (fun v => mkC v a.enc a.dec) hru ?_
          exact fun _ y hxy => ⟨some y, rfl, hxy⟩
        · exact sim_bind_same (R := ChunkRel RU mkC) _ (fun v => { a with enc := v }) (fun v => mkC u v a.dec) (fun _ => ⟨u, rfl, hru⟩)
        · exact sim_bind_same (R := ChunkRel RU mkC) _ (fun v => { a with dec := v }) (fun v => mkC u a.enc v) (fun _ => ⟨u, rfl, hru⟩)
        · exact sim_skip_same wt t s d a (mkC u a.enc a.dec) (R := ChunkRel RU mkC) ⟨u, rfl, hru⟩)
      s.length s le_rfl g c d hr⟩

private abbrev mkU2 {U : Type} (mk : BitVec 64 → Option ProtoAuthenticator → U) := fun e a (_ _ _ : Bytes) => mk e a
private abbrev mkU3 {U : Type} (mk : BitVec 64 → Option ProtoAuthenticator → Bytes → U) := fun e a x3 (_ _ : Bytes) => mk e a x3
private abbrev mkU4 {U : Type} (mk : BitVec 64 → Option ProtoAuthenticator → Bytes → Bytes → U) := fun e a x3 x4 (_ : Bytes) => mk e a x3 x4
private abbrev mkCU {U C : Type} (mk : Option U → C) := fun u (_ : Option PolynomialEncoder) (_ : Option PolynomialDecoder) => mk u
private abbrev mkCE {U C : Type} (mk : Option U → Option PolynomialEncoder → C) := fun u e (_ : Option PolynomialDecoder) => mk u e
private abbrev mkCD {U C : Type} (mk : Option U → Option PolynomialDecoder → C) := fun u (_ : Option PolynomialEncoder) d => mk u d

private abbrev UcSim (maxB : Nat) {U : Type} [Inhabited U] (mkU : BitVec 64 → Option ProtoAuthenticator → Bytes → Bytes → Bytes → U) (mfU : U → BitVec 32 → WireType → Bytes → Nat → Except DecodeErr (U × Bytes)) (encU : U → Bytes) :=
  MsgSim (GenUC.mergeField maxB) mfU GenUC.encodeRaw encU (UcRel maxB mkU)
private abbrev ChunkSim (vt : Nat) {U C : Type} [Inhabited C] (RU : GenUC → U → Prop) (mkC : Option U → Option PolynomialEncoder → Option PolynomialDecoder → C) (mfC : C → BitVec 32 → WireType → Bytes → Nat → Except DecodeErr (C × Bytes)) (encC : C → Bytes) :=
  MsgSim (GenChunked.mergeField vt) mfC (GenChunked.encodeRaw vt) encC (ChunkRel RU mkC)

private theorem ucSim_keysUnsampled : UcSim 2 (mkU2 V1State.Unchunked.KeysUnsampled.mk) V1State.Unchunked.KeysUnsampled.mergeField V1State.Unchunked.KeysUnsampled.encodeRaw := mk_uc 2 (mkU2 V1State.Unchunked.KeysUnsampled.mk) V1State.Unchunked.KeysUnsampled.mergeField V1State.Unchunked.KeysUnsampled.encodeRaw (fun u => ⟨u.1, u.2, [], [], [], rfl⟩) rfl (fun _ _ _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ z3 z4 z5 => by simp [V1State.Unchunked.KeysUnsampled.encodeRaw, GenUC.encodeRaw, z3 (by decide), z4 (by decide), z5 (by decide), encodeBytesField_nil])
private theorem ucSim_noHeaderReceived : UcSim 2 (mkU2 V1State.Unchunked.NoHeaderReceived.mk) V1State.Unchunked.NoHeaderReceived.mergeField V1State.Unchunked.NoHeaderReceived.encodeRaw := mk_uc 2 (mkU2 V1State.Unchunked.NoHeaderReceived.mk) V1State.Unchunked.NoHeaderReceived.mergeField V1State.Unchunked.NoHeaderReceived.encodeRaw (fun u => ⟨u.1, u.2, [], [], [], rfl⟩) rfl (fun _ _ _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ z3 z4 z5 => by simp [V1State.Unchunked.NoHeaderReceived.encodeRaw, GenUC.encodeRaw, z3 (by decide), z4 (by decide), z5 (by decide), encodeBytesField_nil])
private theorem ucSim_ct2Sent : UcSim 2 (mkU2 V1State.Unchunked.Ct2Sent.mk) V1State.Unchunked.Ct2Sent.mergeField V1State.Unchunked.Ct2Sent.encodeRaw := mk_uc 2 (mkU2 V1State.Unchunked.Ct2Sent.mk) V1State.Unchunked.Ct2Sent.mergeField V1State.Unchunked.Ct2Sent.encodeRaw (fun u => ⟨u.1, u.2, [], [], [], rfl⟩) rfl (fun _ _ _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ z3 z4 z5 => by simp [V1State.Unchunked.Ct2Sent.encodeRaw, GenUC.encodeRaw, z3 (by decide), z4 (by decide), z5 (by decide), encodeBytesField_nil])
private theorem ucSim_ekSent : UcSim 3 (mkU3 V1State.Unchunked.EkSent.mk) V1State.Unchunked.EkSent.mergeField V1State.Unchunked.EkSent.encodeRaw := mk_uc 3 (mkU3 V1State.Unchunked.EkSent.mk) V1State.Unchunked.EkSent.mergeField V1State.Unchunked.EkSent.encodeRaw (fun u => ⟨u.1, u.2, u.3, [], [], rfl⟩) rfl (fun _ _ _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ z4 z5 => by simp [V1State.Unchunked.EkSent.encodeRaw, GenUC.encodeRaw, z4 (by decide), z5 (by decide), encodeBytesField_nil])
private theorem ucSim_headerReceived : UcSim 3 (mkU3 V1State.Unchunked.HeaderReceived.mk) V1State.Unchunked.HeaderReceived.mergeField V1State.Unchunked.HeaderReceived.encodeRaw := mk_uc 3 (mkU3 V1State.Unchunked.HeaderReceived.mk) V1State.Unchunked.HeaderReceived.mergeField V1State.Unchunked.HeaderReceived.encodeRaw (fun u => ⟨u.1, u.2, u.3, [], [], rfl⟩) rfl (fun _ _ _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ z4 z5 => by simp [V1State.Unchunked.HeaderReceived.encodeRaw, GenUC.encodeRaw, z4 (by decide), z5 (by decide), encodeBytesField_nil])
private theorem ucSim_headerSent : UcSim 4 (mkU4 V1State.Unchunked.HeaderSent.mk) V1State.Unchunked.HeaderSent.mergeField V1State.Unchunked.HeaderSent.encodeRaw := mk_uc 4 (mkU4 V1State.Unchunked.HeaderSent.mk) V1State.Unchunked.HeaderSent.mergeField V1State.Unchunked.HeaderSent.encodeRaw (fun u => ⟨u.1, u.2, u.3, u.4, [], rfl⟩) rfl (fun _ _ _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ z5 => by simp [V1State.Unchunked.HeaderSent.encodeRaw, GenUC.encodeRaw, z5 (by decide), encodeBytesField_nil])
private theorem ucSim_ekSentCt1Received : UcSim 4 (mkU4 V1State.Unchunked.EkSentCt1Received.mk) V1State.Unchunked.EkSentCt1Received.mergeField V1State.Unchunked.EkSentCt1Received.encodeRaw := mk_uc 4 (mkU4 V1State.Unchunked.EkSentCt1Received.mk) V1State.Unchunked.EkSentCt1Received.mergeField V1State.Unchunked.EkSentCt1Received.encodeRaw (fun u => ⟨u.1, u.2, u.3, u.4, [], rfl⟩) rfl (fun _ _ _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ z5 => by simp [V1State.Unchunked.EkSentCt1Received.encodeRaw, GenUC.encodeRaw, z5 (by decide), encodeBytesField_nil])
private theorem ucSim_ct1Sent : UcSim 5 V1State.Unchunked.Ct1Sent.mk V1State.Unchunked.Ct1Sent.mergeField V1State.Unchunked.Ct1Sent.encodeRaw := mk_uc 5 V1State.Unchunked.Ct1Sent.mk V1State.Unchunked.Ct1Sent.mergeField V1State.Unchunked.Ct1Sent.encodeRaw (fun u => ⟨u.1, u.2, u.3, u.4, u.5, rfl⟩) rfl (fun _ _ _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ => rfl)
private theorem ucSim_ct1SentEkReceived : UcSim 5 V1State.Unchunked.Ct1SentEkReceived.mk V1State.Unchunked.Ct1SentEkReceived.mergeField V1State.Unchunked.Ct1SentEkReceived.encodeRaw := mk_uc 5 V1State.Unchunked.Ct1SentEkReceived.mk V1State.Unchunked.Ct1SentEkReceived.mergeField V1State.Unchunked.Ct1SentEkReceived.encodeRaw (fun u => ⟨u.1, u.2, u.3, u.4, u.5, rfl⟩) rfl (fun _ _ _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ => rfl)

private theorem chunkSim_1 : ChunkSim 1 (UcRel 2 (mkU2 V1State.Unchunked.KeysUnsampled.mk)) (mkCU V1State.Chunked.KeysUnsampled.mk) V1State.Chunked.KeysUnsampled.mergeField V1State.Chunked.KeysUnsampled.encodeRaw := mk_chunk (vt := 1) ucSim_keysUnsampled (mkCU V1State.Chunked.KeysUnsampled.mk) V1State.Chunked.KeysUnsampled.mergeField V1State.Chunked.KeysUnsampled.encodeRaw (fun c => ⟨c.1, none, none, rfl⟩) rfl (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ => by simp [V1State.Chunked.KeysUnsampled.encodeRaw, v1EncTag, v1DecTag])
private theorem chunkSim_2 : ChunkSim 2 (UcRel 4 (mkU4 V1State.Unchunked.HeaderSent.mk)) (mkCE V1State.Chunked.KeysSampled.mk) V1State.Chunked.KeysSampled.mergeField V1State.Chunked.KeysSampled.encodeRaw := mk_chunk (vt := 2) ucSim_headerSent (mkCE V1State.Chunked.KeysSampled.mk) V1State.Chunked.KeysSampled.mergeField V1State.Chunked.KeysSampled.encodeRaw (fun c => ⟨c.1, c.2, none, rfl⟩) rfl (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ => by simp [V1State.Chunked.KeysSampled.encodeRaw, v1EncTag, v1DecTag])
private theorem chunkSim_3 : ChunkSim 3 (UcRel 3 (mkU3 V1State.Unchunked.EkSent.mk)) V1State.Chunked.HeaderSent.mk V1State.Chunked.HeaderSent.mergeField V1State.Chunked.HeaderSent.encodeRaw := mk_chunk (vt := 3) ucSim_ekSent V1State.Chunked.HeaderSent.mk V1State.Chunked.HeaderSent.mergeField V1State.Chunked.HeaderSent.encodeRaw (fun c => ⟨c.1, c.2, c.3, rfl⟩) rfl (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ => by simp [V1State.Chunked.HeaderSent.encodeRaw, v1EncTag, v1DecTag])
private theorem chunkSim_4 : ChunkSim 4 (UcRel 4 (mkU4 V1State.Unchunked.EkSentCt1Received.mk)) (mkCE V1State.Chunked.Ct1Received.mk) V1State.Chunked.Ct1Received.mergeField V1State.Chunked.Ct1Received.encodeRaw := mk_chunk (vt := 4) ucSim_ekSentCt1Received (mkCE V1State.Chunked.Ct1Received.mk) V1State.Chunked.Ct1Received.mergeField V1State.Chunked.Ct1Received.encodeRaw (fun c => ⟨c.1, c.2, none, rfl⟩) rfl (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ => by simp [V1State.Chunked.Ct1Received.encodeRaw, v1EncTag, v1DecTag])
private theorem chunkSim_5 : ChunkSim 5 (UcRel 4 (mkU4 V1State.Unchunked.EkSentCt1Received.mk)) (mkCD V1State.Chunked.EkSentCt1Received.mk) V1State.Chunked.EkSentCt1Received.mergeField V1State.Chunked.EkSentCt1Received.encodeRaw := mk_chunk (vt := 5) ucSim_ekSentCt1Received (mkCD V1State.Chunked.EkSentCt1Received.mk) V1State.Chunked.EkSentCt1Received.mergeField V1State.Chunked.EkSentCt1Received.encodeRaw (fun c => ⟨c.1, none, c.2, rfl⟩) rfl (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ => by simp [V1State.Chunked.EkSentCt1Received.encodeRaw, v1EncTag, v1DecTag])
private theorem chunkSim_6 : ChunkSim 6 (UcRel 2 (mkU2 V1State.Unchunked.NoHeaderReceived.mk)) (mkCD V1State.Chunked.NoHeaderReceived.mk) V1State.Chunked.NoHeaderReceived.mergeField V1State.Chunked.NoHeaderReceived.encodeRaw := mk_chunk (vt := 6) ucSim_noHeaderReceived (mkCD V1State.Chunked.NoHeaderReceived.mk) V1State.Chunked.NoHeaderReceived.mergeField V1State.Chunked.NoHeaderReceived.encodeRaw (fun c => ⟨c.1, none, c.2, rfl⟩) rfl (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ => by simp [V1State.Chunked.NoHeaderReceived.encodeRaw, v1EncTag, v1DecTag])
private theorem chunkSim_7 : ChunkSim 7 (UcRel 3 (mkU3 V1State.Unchunked.HeaderReceived.mk)) (mkCD V1State.Chunked.HeaderReceived.mk) V1State.Chunked.HeaderReceived.mergeField V1State.Chunked.HeaderReceived.encodeRaw := mk_chunk (vt := 7) ucSim_headerReceived (mkCD V1State.Chunked.HeaderReceived.mk) V1State.Chunked.HeaderReceived.mergeField V1State.Chunked.HeaderReceived.encodeRaw (fun c => ⟨c.1, none, c.2, rfl⟩) rfl (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ => by simp [V1State.Chunked.HeaderReceived.encodeRaw, v1EncTag, v1DecTag])
private theorem chunkSim_8 : ChunkSim 8 (UcRel 5 V1State.Unchunked.Ct1Sent.mk) V1State.Chunked.Ct1Sampled.mk V1State.Chunked.Ct1Sampled.mergeField V1State.Chunked.Ct1Sampled.encodeRaw := mk_chunk (vt := 8) ucSim_ct1Sent V1State.Chunked.Ct1Sampled.mk V1State.Chunked.Ct1Sampled.mergeField V1State.Chunked.Ct1Sampled.encodeRaw (fun c => ⟨c.1, c.2, c.3, rfl⟩) rfl (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ => by simp [V1State.Chunked.Ct1Sampled.encodeRaw, v1EncTag, v1DecTag])
private theorem chunkSim_9 : ChunkSim 9 (UcRel 5 V1State.Unchunked.Ct1SentEkReceived.mk) (mkCE V1State.Chunked.EkReceivedCt1Sampled.mk) V1State.Chunked.EkReceivedCt1Sampled.mergeField V1State.Chunked.EkReceivedCt1Sampled.encodeRaw := mk_chunk (vt := 9) ucSim_ct1SentEkReceived (mkCE V1State.Chunked.EkReceivedCt1Sampled.mk) V1State.Chunked.EkReceivedCt1Sampled.mergeField V1State.Chunked.EkReceivedCt1Sampled.encodeRaw (fun c => ⟨c.1, c.2, none, rfl⟩) rfl (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ => by simp [V1State.Chunked.EkReceivedCt1Sampled.encodeRaw, v1EncTag, v1DecTag])
private theorem chunkSim_10 : ChunkSim 10 (UcRel 5 V1State.Unchunked.Ct1Sent.mk) (mkCD V1State.Chunked.Ct1Acknowledged.mk) V1State.Chunked.Ct1Acknowledged.mergeField V1State.Chunked.Ct1Acknowledged.encodeRaw := mk_chunk (vt := 10) ucSim_ct1Sent (mkCD V1State.Chunked.Ct1Acknowledged.mk) V1State.Chunked.Ct1Acknowledged.mergeField V1State.Chunked.Ct1Acknowledged.encodeRaw (fun c => ⟨c.1, none, c.2, rfl⟩) rfl (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ => by simp [V1State.Chunked.Ct1Acknowledged.encodeRaw, v1EncTag, v1DecTag])
private theorem chunkSim_11 : ChunkSim 11 (UcRel 2 (mkU2 V1State.Unchunked.Ct2Sent.mk)) (mkCE V1State.Chunked.Ct2Sampled.mk) V1State.Chunked.Ct2Sampled.mergeField V1State.Chunked.Ct2Sampled.encodeRaw := mk_chunk (vt := 11) ucSim_ct2Sent (mkCE V1State.Chunked.Ct2Sampled.mk) V1State.Chunked.Ct2Sampled.mergeField V1State.Chunked.Ct2Sampled.encodeRaw (fun c => ⟨c.1, c.2, none, rfl⟩) rfl (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ => by simp [V1State.Chunked.Ct2Sampled.encodeRaw, v1EncTag, v1DecTag])

private def ChunkedMatch : Nat → GenChunked → V1State.InnerState → Prop
  | 1, g, .keysUnsampled v => ChunkRel (UcRel 2 (mkU2 V1State.Unchunked.KeysUnsampled.mk)) (mkCU V1State.Chunked.KeysUnsampled.mk) g v
  | 2, g, .keysSampled v => ChunkRel (UcRel 4 (mkU4 V1State.Unchunked.HeaderSent.mk)) (mkCE V1State.Chunked.KeysSampled.mk) g v
  | 3, g, .headerSent v => ChunkRel (UcRel 3 (mkU3 V1State.Unchunked.EkSent.mk)) V1State.Chunked.HeaderSent.mk g v
  | 4, g, .ct1Received v => ChunkRel (UcRel 4 (mkU4 V1State.Unchunked.EkSentCt1Received.mk)) (mkCE V1State.Chunked.Ct1Received.mk) g v
  | 5, g, .ekSentCt1Received v => ChunkRel (UcRel 4 (mkU4 V1State.Unchunked.EkSentCt1Received.mk)) (mkCD V1State.Chunked.EkSentCt1Received.mk) g v
  | 6, g, .noHeaderReceived v => ChunkRel (UcRel 2 (mkU2 V1State.Unchunked.NoHeaderReceived.mk)) (mkCD V1State.Chunked.NoHeaderReceived.mk) g v
  | 7, g, .headerReceived v => ChunkRel (UcRel 3 (mkU3 V1State.Unchunked.HeaderReceived.mk)) (mkCD V1State.Chunked.HeaderReceived.mk) g v
  | 8, g, .ct1Sampled v => ChunkRel (UcRel 5 V1State.Unchunked.Ct1Sent.mk) V1State.Chunked.Ct1Sampled.mk g v
  | 9, g, .ekReceivedCt1Sampled v => ChunkRel (UcRel 5 V1State.Unchunked.Ct1SentEkReceived.mk) (mkCE V1State.Chunked.EkReceivedCt1Sampled.mk) g v
  | 10, g, .ct1Acknowledged v => ChunkRel (UcRel 5 V1State.Unchunked.Ct1Sent.mk) (mkCD V1State.Chunked.Ct1Acknowledged.mk) g v
  | 11, g, .ct2Sampled v => ChunkRel (UcRel 2 (mkU2 V1State.Unchunked.Ct2Sent.mk)) (mkCE V1State.Chunked.Ct2Sampled.mk) g v
  | _, _, _ => False

private def V1Rel (bs : Bytes) (fs : FlatStore) (m : V1State) : Prop :=
  (fs.slots 81 = 0 ∧ m.innerState = none) ∨
  (1 ≤ fs.slots 81 ∧ fs.slots 81 ≤ 11 ∧
    GenChunkedInv (fs.slots 81) fs ∧
    ∃ is0, m.innerState = some is0 ∧ ChunkedMatch (fs.slots 81) (genChunkedOfStore bs fs) is0)

private theorem v1Rel_encodeRaw_eq (bs : Bytes) {fs : FlatStore} {m : V1State}
    (h : V1Rel bs fs m) :
    V1State.encodeRaw m = fs.toFlat.v1.encodeRawBytes bs := by
  rcases h with ⟨h0, hnone⟩ | ⟨h1, h11, hinv, is0, his0, hcm⟩
  · unfold V1State.encodeRaw FlatStore.toFlat slotsToFlat FlatV1.encodeRawBytes
    dsimp only; rw [hnone, h0, ite_eq_left rfl]
  · rw [← genChunked_encodeRaw_eq bs (by omega : fs.slots 81 ≠ 0) hinv]
    unfold V1State.encodeRaw; rw [his0]; dsimp only
    set vt := fs.slots 81
    rcases (show vt = 1 ∨ vt = 2 ∨ vt = 3 ∨ vt = 4 ∨ vt = 5 ∨ vt = 6 ∨
              vt = 7 ∨ vt = 8 ∨ vt = 9 ∨ vt = 10 ∨ vt = 11 by omega) with
      hv | hv | hv | hv | hv | hv | hv | hv | hv | hv | hv <;>
    · rw [hv] at hcm ⊢; cases is0 <;> try contradiction
      rename_i v; dsimp only [V1State.InnerState.encode, encodeMessage, id]
      first
      | rw [← chunkSim_1.enc_eq _ v hcm] | rw [← chunkSim_2.enc_eq _ v hcm]
      | rw [← chunkSim_3.enc_eq _ v hcm] | rw [← chunkSim_4.enc_eq _ v hcm]
      | rw [← chunkSim_5.enc_eq _ v hcm] | rw [← chunkSim_6.enc_eq _ v hcm]
      | rw [← chunkSim_7.enc_eq _ v hcm] | rw [← chunkSim_8.enc_eq _ v hcm]
      | rw [← chunkSim_9.enc_eq _ v hcm] | rw [← chunkSim_10.enc_eq _ v hcm]
      | rw [← chunkSim_11.enc_eq _ v hcm]

private theorem ite_toOption_len_le {A : Type} {c : Prop} [Decidable c]
    {x y : Except DecodeErr (A × Bytes)} {a : A} {b r : Bytes}
    (h : (if c then x else y).toOption = some (a, r))
    (hx : x.toOption = some (a, r) → r.length ≤ b.length)
    (hy : y.toOption = some (a, r) → r.length ≤ b.length) : r.length ≤ b.length := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; exact hx h
  · rw [ite_eq_right hc] at h; exact hy h

private theorem innerState_merge_len_le :
    ∀ cur t wt b d is' r, (V1State.InnerState.merge cur t wt b d).toOption = some (is', r) →
      r.length ≤ b.length := by
  intro cur t wt b d is' r h; unfold V1State.InnerState.merge at h
  revert h
  repeat'
    intro h
    refine ite_toOption_len_le h (fun h => mf_bind_len_le h (fun _ _ => mergeMessage_len_le) (fun _ _ => ⟨_, rfl⟩)) ?_
  exact fun h => skip_bind_len_le h

private theorem v1_mf_len_le :
    ∀ m t wt b d m' r, (V1State.mergeField m t wt b d).toOption = some (m', r) →
      r.length ≤ b.length := by
  intro m t wt b d m' r h
  unfold V1State.mergeField at h
  exact ite_toOption_len_le h
    (fun h => mf_bind_len_le h (fun a r0 h0 => innerState_merge_len_le m.innerState t wt b d a r0 h0)
      (fun _ _ => ⟨_, rfl⟩))
    skip_bind_len_le

private theorem enterSub7_prepare (bs : Bytes) {vt c : Nat} {m : V1State} (fs : FlatStore)
    (hvt1 : 1 ≤ vt) (hvt11 : vt ≤ 11) (hv1 : V1Rel bs fs m) :
    let fs1 := (enterSubStore 7 vt c fs).2
    (enterSubStore 7 vt c fs).1 = c ∧
    GenChunkedInv vt fs1 ∧
    (∀ k, (k < 81 ∨ 103 < k) → fs1.slots k = fs.slots k) ∧
    ((fs.slots 81 = vt ∧ fs1 = fs) ∨
     (fs.slots 81 ≠ vt ∧ genChunkedOfStore bs fs1 = default)) := by
  dsimp only [enterSubStore]
  simp only [show (7 : Nat) ≠ 1 by decide, show (7 : Nat) ≠ 2 by decide,
    show (7 : Nat) ≠ 3 by decide, show (7 : Nat) ≠ 4 by decide,
    show (7 : Nat) ≠ 5 by decide, show (7 : Nat) ≠ 6 by decide, ↓reduceIte]
  by_cases heq : fs.slots 81 = vt
  · rw [ite_eq_left heq]; dsimp only
    rcases hv1 with ⟨h0, _⟩ | ⟨_, _, hinv, _⟩
    · omega
    · rw [heq] at hinv
      exact ⟨rfl, hinv, fun _ _ => rfl, Or.inl ⟨heq, rfl⟩⟩
  · rw [ite_eq_right heq]; dsimp only
    set sl1 := setSlot (clearRange fs.slots 82 22) 81 vt
    set fs1 : FlatStore := { slots := sl1, encPtsRev := [], encPolysRev := [], decPtsRev := [] }
    have hsl1_81 : fs1.slots 81 = vt := by dsimp only [fs1, sl1]; simp
    have hsl1_clr : ∀ k, 82 ≤ k → k ≤ 103 → fs1.slots k = 0 := by
      intro k h1 h2; dsimp only [fs1, sl1]
      rw [setSlot_apply, ite_eq_right (by omega)]
      unfold clearRange; rw [ite_eq_left (by omega)]
    have hsl1_out : ∀ k, (k < 81 ∨ 103 < k) → fs1.slots k = fs.slots k := by
      intro k hk; dsimp only [fs1, sl1]
      rw [setSlot_apply, ite_eq_right (by omega)]
      unfold clearRange; rw [ite_eq_right (by omega)]
    have hinv1 : GenChunkedInv vt fs1 := by
      refine ⟨hsl1_81,
        fun _ => ⟨hsl1_clr 83 (by decide) (by decide), hsl1_clr 84 (by decide) (by decide),
                  hsl1_clr 90 (by decide) (by decide), hsl1_clr 92 (by decide) (by decide),
                  hsl1_clr 94 (by decide) (by decide)⟩,
        fun _ => ⟨hsl1_clr 86 (by decide) (by decide), hsl1_clr 88 (by decide) (by decide)⟩,
        fun _ => ⟨hsl1_clr 96 (by decide) (by decide), rfl, rfl⟩,
        fun _ => ⟨hsl1_clr 100 (by decide) (by decide), hsl1_clr 101 (by decide) (by decide),
                  hsl1_clr 103 (by decide) (by decide), rfl⟩,
        fun _ => by rw [hsl1_clr 95 (by decide) (by decide)]; decide,
        fun _ => by rw [hsl1_clr 99 (by decide) (by decide)]; decide⟩
    have hg1 : genChunkedOfStore bs fs1 = default := by
      unfold genChunkedOfStore
      rw [hsl1_clr 82 (by decide) (by decide), hsl1_clr 95 (by decide) (by decide),
        hsl1_clr 99 (by decide) (by decide)]; rfl
    exact ⟨rfl, hinv1, hsl1_out, Or.inr ⟨heq, hg1⟩⟩

private def innerTag : V1State.InnerState → Nat
  | .keysUnsampled _ => 1
  | .keysSampled _ => 2
  | .headerSent _ => 3
  | .ct1Received _ => 4
  | .ekSentCt1Received _ => 5
  | .noHeaderReceived _ => 6
  | .headerReceived _ => 7
  | .ct1Sampled _ => 8
  | .ekReceivedCt1Sampled _ => 9
  | .ct1Acknowledged _ => 10
  | .ct2Sampled _ => 11

private theorem chunkedMatch_tag {vt0 : Nat} {g : GenChunked} {is0 : V1State.InnerState}
    (h1 : 1 ≤ vt0) (h11 : vt0 ≤ 11) (h : ChunkedMatch vt0 g is0) :
    innerTag is0 = vt0 := by
  rcases (show vt0 = 1 ∨ vt0 = 2 ∨ vt0 = 3 ∨ vt0 = 4 ∨ vt0 = 5 ∨ vt0 = 6 ∨
            vt0 = 7 ∨ vt0 = 8 ∨ vt0 = 9 ∨ vt0 = 10 ∨ vt0 = 11 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (cases is0 <;> simp [ChunkedMatch, innerTag] at h ⊢)

private theorem innerMerge_bind_toOption {C : Type}
    (mfC : C → BitVec 32 → WireType → Bytes → Nat → Except DecodeErr (C × Bytes))
    (wt : WireType) (prev : C) (s : Bytes) (d : Nat)
    (ctor : C → V1State.InnerState) :
    (((mergeMessage mfC wt prev s d >>= fun (v, bs') => .ok (some (ctor v), bs')) >>=
      fun (is', bs') => .ok (({ innerState := is' } : V1State), bs')).toOption) =
      (mergeMessage mfC wt prev s d).toOption.map
        (fun x => (({ innerState := some (ctor x.1) } : V1State), x.2)) := by
  rw [except_bind_toOption, except_bind_toOption]
  cases (mergeMessage mfC wt prev s d).toOption with
  | none => rfl
  | some pr => rcases pr with ⟨_, _⟩; rfl

private theorem step_v1_variant {C : Type} [Inhabited C]
    (bs : Bytes) {vt cli c p1 ce : Nat} {wt : WireType} {fs fs0 : FlatStore} {m : V1State}
    {mfC : C → BitVec 32 → WireType → Bytes → Nat → Except DecodeErr (C × Bytes)}
    {encC : C → Bytes} {RC : GenChunked → C → Prop}
    (hsim : MsgSim (GenChunked.mergeField vt) mfC (GenChunked.encodeRaw vt) encC RC)
    (ctor : C → V1State.InnerState) (extract : Option V1State.InnerState → C)
    (hvt1 : 1 ≤ vt) (hvt11 : vt ≤ 11) (hc : c = cli) (hce : ce ≤ bs.length) (hp1 : p1 ≤ ce)
    (hv1 : V1Rel bs fs m) (hout : ∀ k, (k < 81 ∨ 103 < k) → fs.slots k = fs0.slots k)
    (hnone : extract none = default)
    (hsame : ∀ g is0, ChunkedMatch vt g is0 → RC g (extract (some is0)))
    (hdiff : ∀ vt0 g is0, 1 ≤ vt0 → vt0 ≤ 11 → vt0 ≠ vt → ChunkedMatch vt0 g is0 → extract (some is0) = default)
    (hwrap : ∀ g v', RC g v' → ChunkedMatch vt g (ctor v')) :
    StepEquiv bs ce (fun c' fs' m' => c' = cli ∧ V1Rel bs fs' m' ∧ ∀ k, (k < 81 ∨ 103 < k) → fs'.slots k = fs0.slots k)
      (if wt == .lengthDelimited then match (decodeVarint (subSlice bs p1 ce)).toOption with
        | none => none | some (lenBV, rest') =>
          if p1 < ce - rest'.length ∧ lenBV.toNat ≤ ce - (ce - rest'.length) then
            match flatCtx 3 bs 7 (enterSubStore 7 vt c fs).1 (ce - rest'.length) (ce - rest'.length + lenBV.toNat) (enterSubStore 7 vt c fs).2 with
            | none => none | some (cli2, fs2) => some (ce - rest'.length + lenBV.toNat, cli2, fs2)
          else none
       else none)
      ((mergeMessage mfC wt (extract m.innerState) (subSlice bs p1 ce) 99).toOption.map (fun x => (({ innerState := some (ctor x.1) } : V1State), x.2))) := by
  refine step_subMsg (flatCtx 3 bs) mfC (extract m.innerState) (fun v => ({ innerState := some (ctor v) } : V1State))
    (childD := 98) hce hp1 fun p0 val hp0v => ?_
  obtain ⟨hc1, hinv1, hout1, hcases⟩ := enterSub7_prepare bs fs hvt1 hvt11 hv1
  set fs1 := (enterSubStore 7 vt c fs).2
  rw [show enterSubStore 7 vt c fs = (c, fs1) from Prod.ext hc1 rfl]
  have hrc0 : RC (genChunkedOfStore bs fs1) (extract m.innerState) := by
    rcases hcases with ⟨heq81, hfs1_eq⟩ | ⟨hne81, hg1_def⟩
    · rw [hfs1_eq]; rcases hv1 with ⟨h0, _⟩ | ⟨_, _, _, is0, his0, hcm⟩
      · omega
      · rw [his0]; rw [heq81] at hcm; exact hsame _ is0 hcm
    · rw [hg1_def]; rcases hv1 with ⟨_, hnone_m⟩ | ⟨hv1_lo, hv1_hi, _, is0, his0, hcm⟩
      · rw [hnone_m, hnone]; exact hsim.def_rel
      · rw [his0, hdiff _ _ is0 hv1_lo hv1_hi hne81 hcm]; exact hsim.def_rel
  obtain ⟨hgn, hgs⟩ := flatCtx_genChunked bs fs1 (genChunkedOfStore bs fs1) (le_trans hp0v hce) (Nat.le_add_right p0 val) hinv1 rfl
  obtain ⟨hsn, hss⟩ := hsim.loop_sim (subSlice bs p0 (p0 + val)) (genChunkedOfStore bs fs1) (extract m.innerState) 98 hrc0
  refine ⟨hgn.trans hsn, fun cli2 fs2 hsub => ?_⟩
  obtain ⟨g', hmg', rfl, hg'_eq, hinv2, hout2⟩ := hgs cli2 fs2 hsub
  obtain ⟨v', hmv', hrc'⟩ := hss g' hmg'
  rw [hg'_eq] at hrc'
  have h81_2 : fs2.slots 81 = vt := hinv2.1
  refine ⟨v', hmv', hc, Or.inr ⟨by omega, by omega, by rw [h81_2]; exact hinv2, ctor v', rfl, by rw [h81_2]; exact hwrap _ v' hrc'⟩,
    fun k hk => by rw [hout2 k (by omega), hout1 k hk]; exact hout k hk⟩

local macro "v1_arm" k:term "," sim:term "," ctor:term "," tb:ident "," ht:ident "," bs:ident ","
    hc:ident "," hce:ident "," hp1:ident "," hv1:ident "," hout:ident : tactic =>
  `(tactic| (
    have htb : $tb = BitVec.ofNat 32 $k := BitVec.eq_of_toNat_eq (by simp [$ht:ident])
    rw [$ht:ident, htb]; dsimp only [V1State.mergeField, V1State.InnerState.merge]
    simp +decide only [↓reduceIte]; rw [innerMerge_bind_toOption]
    exact step_v1_variant $bs $sim $ctor (fun | some ($ctor x) => x | _ => default)
      (by decide) (by decide) $hc $hce $hp1 $hv1 $hout rfl
      (fun _ is0 h => by cases is0 <;> simp [ChunkedMatch] at h ⊢; exact h)
      (fun vt0 _ is0 h1 h2 hne h => by
        have htg := chunkedMatch_tag h1 h2 h
        cases is0 <;> simp only [innerTag] at htg <;> (first | rfl | omega))
      (fun _ _ h => h)))

private theorem flatCtx_v1 (bs : Bytes) {cli pos curEnd : Nat}
    (fs0 : FlatStore) (m0 : V1State)
    (he : curEnd ≤ bs.length) (hpos : pos ≤ curEnd)
    (hm0 : V1Rel bs fs0 m0) :
    (flatCtx 4 bs 3 cli pos curEnd fs0 = none ↔
      (mergeFieldsLoop V1State.mergeField (subSlice bs pos curEnd).length m0
        (subSlice bs pos curEnd) 99).toOption = none) ∧
    (∀ cli' fs', flatCtx 4 bs 3 cli pos curEnd fs0 = some (cli', fs') →
      ∃ m', (mergeFieldsLoop V1State.mergeField (subSlice bs pos curEnd).length m0
              (subSlice bs pos curEnd) 99).toOption = some m' ∧
            cli' = cli ∧
            V1Rel bs fs' m' ∧
            ∀ k, (k < 81 ∨ 103 < k) → fs'.slots k = fs0.slots k) := by
  dsimp only [flatCtx]
  set Rel : Nat → FlatStore → V1State → Prop := fun c fs m =>
    c = cli ∧ V1Rel bs fs m ∧ ∀ k, (k < 81 ∨ 103 < k) → fs.slots k = fs0.slots k
  exact flatLoopOn_equiv (flatCtx 3 bs) bs 3 99 V1State.mergeField v1_mf_len_le Rel
    (fun c p1 ce tagBV wt fs m hce hp1 _ _ hrel => by
      have ⟨hc, hv1, hout⟩ := hrel
      unfold flatFieldStep
      rw [show schemaOf 3 c (fs.slots 81) tagBV.toNat =
          if 1 ≤ tagBV.toNat ∧ tagBV.toNat ≤ 11 then .subMsg 7 tagBV.toNat else .skip from rfl,
        show ctxDepth 3 = 99 from rfl]
      by_cases h11 : 1 ≤ tagBV.toNat ∧ tagBV.toNat ≤ 11
      · rw [ite_eq_left h11]
        rcases (show tagBV.toNat = 1 ∨ tagBV.toNat = 2 ∨ tagBV.toNat = 3 ∨ tagBV.toNat = 4 ∨
                  tagBV.toNat = 5 ∨ tagBV.toNat = 6 ∨ tagBV.toNat = 7 ∨ tagBV.toNat = 8 ∨
                  tagBV.toNat = 9 ∨ tagBV.toNat = 10 ∨ tagBV.toNat = 11 by omega) with
          ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht
        · v1_arm 1, chunkSim_1, V1State.InnerState.keysUnsampled, tagBV, ht, bs, hc, hce, hp1, hv1, hout
        · v1_arm 2, chunkSim_2, V1State.InnerState.keysSampled, tagBV, ht, bs, hc, hce, hp1, hv1, hout
        · v1_arm 3, chunkSim_3, V1State.InnerState.headerSent, tagBV, ht, bs, hc, hce, hp1, hv1, hout
        · v1_arm 4, chunkSim_4, V1State.InnerState.ct1Received, tagBV, ht, bs, hc, hce, hp1, hv1, hout
        · v1_arm 5, chunkSim_5, V1State.InnerState.ekSentCt1Received, tagBV, ht, bs, hc, hce, hp1, hv1, hout
        · v1_arm 6, chunkSim_6, V1State.InnerState.noHeaderReceived, tagBV, ht, bs, hc, hce, hp1, hv1, hout
        · v1_arm 7, chunkSim_7, V1State.InnerState.headerReceived, tagBV, ht, bs, hc, hce, hp1, hv1, hout
        · v1_arm 8, chunkSim_8, V1State.InnerState.ct1Sampled, tagBV, ht, bs, hc, hce, hp1, hv1, hout
        · v1_arm 9, chunkSim_9, V1State.InnerState.ekReceivedCt1Sampled, tagBV, ht, bs, hc, hce, hp1, hv1, hout
        · v1_arm 10, chunkSim_10, V1State.InnerState.ct1Acknowledged, tagBV, ht, bs, hc, hce, hp1, hv1, hout
        · v1_arm 11, chunkSim_11, V1State.InnerState.ct2Sampled, tagBV, ht, bs, hc, hce, hp1, hv1, hout
      · have htb : ¬ (tagBV ≥ 1#32 && tagBV ≤ 11#32) = true := by
          simp only [Bool.and_eq_true, ge_iff_le, BitVec.le_def, decide_eq_true_eq]
          intro ⟨h1, h2⟩; exact h11 ⟨h1, h2⟩
        unfold V1State.mergeField; rw [ite_eq_right h11, ite_eq_right htb]; dsimp only
        exact step_skip hce hp1 hrel)
    (curEnd - pos) pos curEnd cli fs0 m0 le_rfl he hpos ⟨rfl, hm0, fun _ _ => rfl⟩

/-! ### 4.8 Top-Level `PqRatchetState` (`ctx = 0`) & Exported Equivalence Theorems -/

private theorem top_mf_len_le :
    ∀ m t wt b d m' r, (PqRatchetState.mergeField m t wt b d).toOption = some (m', r) →
      r.length ≤ b.length := by
  intro m t wt b d m' r h
  unfold PqRatchetState.mergeField at h
  refine ite_toOption_len_le h (fun h => mf_bind_len_le h (fun _ _ => mergeOptMessage_len_le) (fun _ _ => ⟨_, rfl⟩)) fun h => ?_
  refine ite_toOption_len_le h (fun h => mf_bind_len_le h (fun _ _ => mergeOptMessage_len_le) (fun _ _ => ⟨_, rfl⟩)) fun h => ?_
  refine ite_toOption_len_le h (fun h => ?_) skip_bind_len_le
  refine mf_bind_len_le h (fun _ _ h1 => ?_) (fun _ _ => ⟨_, rfl⟩)
  unfold PqRatchetState.Inner.merge at h1
  exact ite_toOption_len_le h1
    (fun h1 => mf_bind_len_le h1 (fun _ _ => mergeMessage_len_le) (fun _ _ => ⟨_, rfl⟩))
    skip_bind_len_le

private theorem v1Rel_congr (bs : Bytes) {fs1 fs2 : FlatStore} {m : V1State}
    (hsl : ∀ k, 81 ≤ k → k ≤ 103 → fs1.slots k = fs2.slots k)
    (hep : fs1.encPtsRev = fs2.encPtsRev)
    (hepy : fs1.encPolysRev = fs2.encPolysRev)
    (hdp : fs1.decPtsRev = fs2.decPtsRev)
    (h : V1Rel bs fs1 m) : V1Rel bs fs2 m := by
  have hsl' : ∀ k, 81 ≤ k → k ≤ 103 → fs2.slots k = fs1.slots k := fun k h1 h2 => (hsl k h1 h2).symm
  have h81 : fs2.slots 81 = fs1.slots 81 := hsl' 81 (by decide) (by decide)
  have hgc : genChunkedOfStore bs fs2 = genChunkedOfStore bs fs1 := by
    unfold genChunkedOfStore genUCOfSlots
    simp (discharger := decide) only [← hep, ← hepy, ← hdp, hsl']
  rcases h with ⟨h0, hnone⟩ | ⟨h1, h11, ⟨_, z82, z84, z95, z99, e0, d0⟩, is0, his0, hcm⟩
  · exact Or.inl ⟨h81.trans h0, hnone⟩
  · refine Or.inr ⟨by omega, by omega, ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩, is0, his0, by rw [h81, hgc]; exact hcm⟩ <;>
      simp (discharger := decide) only [hsl', ← hep, ← hepy, ← hdp] <;> assumption

private theorem chainRel_congr (bs : Bytes) {fs1 fs2 : FlatStore} {m : ChainPB}
    (hsl : ∀ k, 11 ≤ k → k ≤ 67 → fs1.slots k = fs2.slots k)
    (h : ChainRel bs fs1 m) : ChainRel bs fs2 m := by
  obtain ⟨hdir, hcur, hnr, hse, hcp, h19, hlk4⟩ := h
  have hsl' : ∀ k, 11 ≤ k → k ≤ 67 → fs2.slots k = fs1.slots k := fun k h1 h2 => (hsl k h1 h2).symm
  unfold ChainRel
  rw [links4_congr (fs1 := fs2) (fs2 := fs1) (hsl' 19 (by decide) (by decide)) (fun k h1 h2 => hsl' k (by omega) h2)]
  simp (discharger := decide) only [hsl']; exact ⟨hdir, hcur, hnr, hse, hcp, h19, hlk4⟩

private theorem vn_congr {fs1 fs2 : FlatStore}
    (hsl : ∀ k, 1 ≤ k → k ≤ 8 → fs1.slots k = fs2.slots k) :
    fs1.toFlat.vn = fs2.toFlat.vn := by
  unfold FlatStore.toFlat slotsToFlat; dsimp only; simp (discharger := decide) only [hsl]

private def TopRel (bs : Bytes) (fs : FlatStore) (m : PqRatchetState) : Prop :=
  -- VersionNegotiation (`slots 1..8`)
  (fs.slots 6 ≠ 1 → fs.slots 7 = 0 ∧ fs.slots 8 = 0) ∧
  (fs.slots 1 ≠ 1 →
    fs.slots 3 = 0 ∧ fs.slots 4 = 0 ∧ fs.slots 5 = 0 ∧ fs.slots 6 = 0) ∧
  m.versionNegotiation = fs.toFlat.vn.toOptPB bs ∧
  -- Chain (`slots 10..79`)
  (fs.slots 16 ≠ 1 → fs.slots 17 = 0 ∧ fs.slots 18 = 0) ∧
  ((fs.slots 10 = 1 ∧ ∃ chPB, m.chain = some chPB ∧ ChainRel bs fs chPB) ∨
   (fs.slots 10 ≠ 1 ∧ m.chain = none ∧
     fs.slots 11 = 0 ∧ fs.slots 12 = 0 ∧ fs.slots 14 = 0 ∧
     fs.slots 15 = 0 ∧ fs.slots 16 = 0 ∧ fs.slots 19 = 0)) ∧
  -- V1State (`slots 80..103` + lists)
  ((fs.slots 80 = 1 ∧ ∃ v, m.inner = some (.v1 v) ∧ V1Rel bs fs v) ∨
   (fs.slots 80 ≠ 1 ∧ m.inner = none ∧ V1Rel bs fs default))

private theorem topRel_init (bs : Bytes) : TopRel bs {} default := by
  refine ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl, rfl⟩, rfl,
    fun _ => ⟨rfl, rfl⟩,
    Or.inr ⟨by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    Or.inr ⟨by decide, rfl, Or.inl ⟨rfl, rfl⟩⟩⟩

private theorem topRel_toParts {ℓ : Nat} {Pt : Type} (bs : Bytes) {fs : FlatStore}
    {m : PqRatchetState} (h : TopRel bs fs m) :
    (m.inner.map (fun (.v1 v) => (V1State.encodeRaw v).take 64000),
     (m.versionNegotiation.map (ReductionDsl.spqrVnToV (ℓ := ℓ) (Pt := Pt)),
      m.chain.map (ReductionDsl.spqrChainToV (ℓ := ℓ) (Pt := Pt)))) =
      fs.toFlat.toParts (ℓ := ℓ) (Pt := Pt) bs := by
  obtain ⟨_, _, hvn, _, hch_cases, hv1_cases⟩ := h
  unfold FlatPqState.toParts
  have hv1_eq : m.inner.map (fun (.v1 v) => (V1State.encodeRaw v).take 64000) =
      fs.toFlat.v1.toOptBytes bs := by
    unfold FlatV1.toOptBytes
    have ho : fs.toFlat.v1.outerPresent = fs.slots 80 := rfl
    rw [ho]
    rcases hv1_cases with ⟨h80_1, v, hm_in, hv1⟩ | ⟨h80_ne, hm_in, _⟩
    · rw [hm_in, h80_1, ite_eq_left rfl]; dsimp only [Option.map]
      rw [v1Rel_encodeRaw_eq bs hv1]
    · rw [hm_in, ite_eq_right h80_ne]; rfl
  have hch_eq : m.chain.map (ReductionDsl.spqrChainToV (ℓ := ℓ) (Pt := Pt)) =
      fs.toFlat.ch.toOptChainV (ℓ := ℓ) (Pt := Pt) bs := by
    unfold FlatChain.toOptChainV
    have hp : fs.toFlat.ch.present = fs.slots 10 := rfl
    rw [hp]
    rcases hch_cases with ⟨h10_1, chPB, hm_ch, hcr⟩ | ⟨h10_ne, hm_ch, _⟩
    · rw [hm_ch, h10_1, ite_eq_left rfl]; dsimp only [Option.map]
      congr 1
      obtain ⟨hdir, hcur, hnr, hse, hcp, _, hlk4⟩ := hcr
      unfold ReductionDsl.spqrChainToV
      dsimp only
      rw [hlk4, List.take_take, Nat.min_self]
      unfold FlatStore.toFlat slotsToFlat FlatParams.toPB
      dsimp only
      rw [hdir, hcur, hnr, hse, hcp]
    · rw [hm_ch, ite_eq_right h10_ne]; rfl
  rw [hv1_eq, hvn, hch_eq]

private theorem pqInner_bind_toOption (m : PqRatchetState) (wt : WireType) (prev : V1State) (s : Bytes) (d : Nat) :
    (((mergeMessage V1State.mergeField wt prev s d >>=
        fun (v, bs') => .ok (some (PqRatchetState.Inner.v1 v), bs')) >>=
      fun (v, bs') => .ok ({ m with inner := v }, bs')).toOption) =
      (mergeMessage V1State.mergeField wt prev s d).toOption.map
        (fun x => ({ m with inner := some (.v1 x.1) }, x.2)) := by
  rw [except_bind_toOption, except_bind_toOption]
  cases (mergeMessage V1State.mergeField wt prev s d).toOption with
  | none => rfl
  | some pr => rcases pr with ⟨_, _⟩; rfl

private theorem flatCtx_top (bs : Bytes) :
    (flatCtx 5 bs 0 0 0 bs.length {} = none ↔ (PqRatchetState.decode bs).toOption = none) ∧
    (∀ cli' fs', flatCtx 5 bs 0 0 0 bs.length {} = some (cli', fs') →
      ∃ stPB, (PqRatchetState.decode bs).toOption = some stPB ∧ TopRel bs fs' stPB) := by
  dsimp only [flatCtx, PqRatchetState.decode, decodeTopLevelMessage, mergeTopLevelMessage]
  rw [show RECURSION_LIMIT = 100 from rfl]
  set Rel : Nat → FlatStore → PqRatchetState → Prop := fun _ fs m => TopRel bs fs m
  have hmain := flatLoopOn_equiv (flatCtx 4 bs) bs 0 100 PqRatchetState.mergeField top_mf_len_le Rel
    (fun c p1 ce tagBV wt fs m hce hp1 _ _ hrel => by
      have ⟨hz6, hz1, hvn, hz16, hch_c, hv1_c⟩ := hrel
      have hsc : schemaOf 0 c (fs.slots 81) tagBV.toNat =
          if tagBV.toNat = 1 then .subMsg 1 0 else if tagBV.toNat = 2 then .subMsg 2 0
          else if tagBV.toNat = 3 then .subMsg 3 0 else .skip := rfl
      unfold PqRatchetState.mergeField; simp only [tag_beq_lit, decide_eq_true_eq]
      split_ifs with h1 h2 h3 <;> (have hscv := hsc; (conv at hscv => rhs; simp +decide only [*, ↓reduceIte]); unfold flatFieldStep; rw [hscv, show ctxDepth 0 = 100 from rfl]; dsimp only)
      · refine step_optSubMsg (flatCtx 4 bs) VersionNegotiationPB.mergeField m.versionNegotiation
          (fun v => { m with versionNegotiation := v }) (Rel := Rel) (childD := 99) hce hp1 fun p0 val hp0v => ?_
        set fs1 : FlatStore := { fs with slots := setSlot fs.slots 1 1 }
        have hm0_vn : m.versionNegotiation.getD default = vnOfSlots bs fs1.slots := by
          rw [hvn]; unfold FlatStore.toFlat slotsToFlat FlatVn.toOptPB FlatParams.toPB vnOfSlots
          dsimp only [fs1]; simp +decide only [setSlot_apply, ↓reduceIte]
          by_cases h1_1 : fs.slots 1 = 1
          · rw [ite_eq_left h1_1]; rfl
          · obtain ⟨z3, z4, z5, z6⟩ := hz1 h1_1
            rw [ite_eq_right h1_1, z3, z4, z5, z6, ite_eq_right (by decide : (0 : Nat) ≠ 1), sliceRef_zero_bytes]; rfl
        obtain ⟨hvnn, hvns⟩ := flatCtx_vn bs fs1 (m.versionNegotiation.getD default) (le_trans hp0v hce) (Nat.le_add_right p0 val)
          (by dsimp only [fs1]; simp +decide only [setSlot_apply, ↓reduceIte]; exact hz6) hm0_vn
        refine ⟨hvnn, fun cli2 fs2 hsub => ?_⟩
        obtain ⟨v, hmv, rfl, hv_eq, hz6_2, ⟨he1, he2, hd1⟩, hv_out⟩ := hvns cli2 fs2 hsub
        have h1_fs2 : fs2.slots 1 = 1 := by rw [hv_out 1 (Or.inl (by decide))]; dsimp only [fs1]; simp
        have uo : ∀ k, 8 < k → fs2.slots k = fs.slots k := fun k hk => by
          rw [hv_out k (Or.inr hk)]; dsimp only [fs1]; rw [setSlot_apply, ite_eq_right (by omega)]
        refine ⟨v, hmv, hz6_2, fun hne => absurd h1_fs2 hne,
          by unfold FlatStore.toFlat slotsToFlat FlatVn.toOptPB FlatParams.toPB; dsimp only; rw [h1_fs2, ite_eq_left rfl, hv_eq]; rfl,
          by simp (discharger := omega) only [uo]; exact hz16, ?_, ?_⟩
        · rcases hch_c with ⟨h10, chPB, hm_ch, hcr⟩ | ⟨h10, hm_ch, z11, z12, z14, z15, z16, z19⟩
          · exact Or.inl ⟨(uo 10 (by decide)).trans h10, chPB, hm_ch, chainRel_congr bs (fun k h1 _ => (uo k (by omega)).symm) hcr⟩
          · simp (discharger := omega) only [uo]; exact Or.inr ⟨h10, hm_ch, z11, z12, z14, z15, z16, z19⟩
        · rcases hv1_c with ⟨h80, v0, hm_in, hv1⟩ | ⟨h80, hm_in, hv1⟩
          · exact Or.inl ⟨(uo 80 (by decide)).trans h80, v0, hm_in, v1Rel_congr bs (fun k h1 _ => (uo k (by omega)).symm) he1.symm he2.symm hd1.symm hv1⟩
          · exact Or.inr ⟨by rw [uo 80 (by decide)]; exact h80, hm_in, v1Rel_congr bs (fun k h1 _ => (uo k (by omega)).symm) he1.symm he2.symm hd1.symm hv1⟩
      · refine step_optSubMsg (flatCtx 4 bs) ChainPB.mergeField m.chain
          (fun v => { m with chain := v }) (Rel := Rel) (childD := 99) hce hp1 fun p0 val hp0v => ?_
        set fs1 : FlatStore := { fs with slots := setSlot fs.slots 10 1 }
        have hm0_ch : ChainRel bs fs1 (m.chain.getD default) :=
          chainRel_congr bs (fun k h1 _ => by dsimp only [fs1]; rw [setSlot_apply, ite_eq_right (by omega)]) <| by
            rcases hch_c with ⟨_, chPB, hm_ch, hcr⟩ | ⟨_, hm_ch, z11, z12, z14, z15, z16, z19⟩
            · rw [hm_ch]; exact hcr
            · rw [hm_ch]; unfold ChainRel FlatStore.toFlat slotsToFlat FlatChain.links4; dsimp only
              rw [z11, z12, z14, z15, z16, z19, ite_eq_right (by decide : (0 : Nat) ≠ 1), sliceRef_zero_bytes]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        obtain ⟨hchn, hchs⟩ := flatCtx_chain bs fs1 (m.chain.getD default) (le_trans hp0v hce) (Nat.le_add_right p0 val)
          (by dsimp only [fs1]; simp +decide only [setSlot_apply, ↓reduceIte]; exact hz16) hm0_ch
        refine ⟨hchn, fun cli2 fs2 hsub => ?_⟩
        obtain ⟨v, hmv, hcr2, hz16_2, ⟨he1, he2, hd1⟩, hc_out⟩ := hchs cli2 fs2 hsub
        have h10_fs2 : fs2.slots 10 = 1 := by rw [hc_out 10 (Or.inl (by decide))]; dsimp only [fs1]; simp
        have uo_lo : ∀ k, k ≤ 8 → fs2.slots k = fs.slots k := fun k hk => by
          rw [hc_out k (Or.inl (by omega))]; dsimp only [fs1]; rw [setSlot_apply, ite_eq_right (by omega)]
        have uo_hi : ∀ k, 80 ≤ k → fs2.slots k = fs.slots k := fun k hk => by
          rw [hc_out k (Or.inr (by omega))]; dsimp only [fs1]; rw [setSlot_apply, ite_eq_right (by omega)]
        refine ⟨v, hmv, by simp (discharger := omega) only [uo_lo]; exact hz6,
          by simp (discharger := omega) only [uo_lo]; exact hz1,
          by rw [vn_congr (fun k _ h2 => uo_lo k h2)]; exact hvn, hz16_2, Or.inl ⟨h10_fs2, v, rfl, hcr2⟩, ?_⟩
        rcases hv1_c with ⟨h80, v0, hm_in, hv1⟩ | ⟨h80, hm_in, hv1⟩
        · exact Or.inl ⟨(uo_hi 80 (by decide)).trans h80, v0, hm_in, v1Rel_congr bs (fun k h1 _ => (uo_hi k (by omega)).symm) he1.symm he2.symm hd1.symm hv1⟩
        · exact Or.inr ⟨by rw [uo_hi 80 (by decide)]; exact h80, hm_in, v1Rel_congr bs (fun k h1 _ => (uo_hi k (by omega)).symm) he1.symm he2.symm hd1.symm hv1⟩
      · have htb3 : (tagBV == 3#32) = true := (tag_beq_iff (by decide)).mpr h3
        obtain ⟨prev0, hprev_m, hv1_fs⟩ : ∃ prev0 : V1State,
            PqRatchetState.Inner.merge m.inner tagBV wt (subSlice bs p1 ce) 100 =
              (do let (v, bs') ← mergeMessage V1State.mergeField wt prev0 (subSlice bs p1 ce) 100; .ok (some (.v1 v), bs')) ∧ V1Rel bs fs prev0 := by
          rcases hv1_c with ⟨_, v0, hm_in, hv1⟩ | ⟨_, hm_in, hv1⟩
          · exact ⟨v0, by unfold PqRatchetState.Inner.merge; rw [hm_in, ite_eq_left htb3], hv1⟩
          · exact ⟨default, by unfold PqRatchetState.Inner.merge; rw [hm_in, ite_eq_left htb3], hv1⟩
        rw [hprev_m, pqInner_bind_toOption]
        refine step_subMsg (flatCtx 4 bs) (nv := 0) V1State.mergeField prev0
          (fun v => { m with inner := some (.v1 v) }) (Rel := Rel) (childD := 99) hce hp1 fun p0 val hp0v => ?_
        set fs1 : FlatStore := { fs with slots := setSlot fs.slots 80 1 }
        obtain ⟨hv1n, hv1s⟩ := flatCtx_v1 bs fs1 prev0 (le_trans hp0v hce) (Nat.le_add_right p0 val)
          (v1Rel_congr bs (fun k h1 _ => by simp [fs1, show k ≠ 80 by omega]) rfl rfl rfl hv1_fs)
        refine ⟨hv1n, fun cli2 fs2 hsub => ?_⟩
        obtain ⟨v, hmv, rfl, hv1_2, hv1_out⟩ := hv1s cli2 fs2 hsub
        have h80_fs2 : fs2.slots 80 = 1 := by rw [hv1_out 80 (Or.inl (by decide))]; dsimp only [fs1]; simp
        have uo : ∀ k, k < 80 → fs2.slots k = fs.slots k := fun k hk => by
          rw [hv1_out k (Or.inl (by omega))]; dsimp only [fs1]; rw [setSlot_apply, ite_eq_right (by omega)]
        refine ⟨v, hmv, by simp (discharger := omega) only [uo]; exact hz6,
          by simp (discharger := omega) only [uo]; exact hz1,
          by rw [vn_congr (fun k _ h2 => uo k (by omega))]; exact hvn,
          by simp (discharger := omega) only [uo]; exact hz16, ?_, Or.inl ⟨h80_fs2, v, rfl, hv1_2⟩⟩
        rcases hch_c with ⟨h10, chPB, hm_ch, hcr⟩ | ⟨h10, hm_ch, z11, z12, z14, z15, z16, z19⟩
        · exact Or.inl ⟨(uo 10 (by decide)).trans h10, chPB, hm_ch, chainRel_congr bs (fun k _ h2 => (uo k (by omega)).symm) hcr⟩
        · simp (discharger := omega) only [uo]; exact Or.inr ⟨h10, hm_ch, z11, z12, z14, z15, z16, z19⟩
      · exact step_skip hce hp1 hrel)
    bs.length 0 bs.length 0 {} default (by omega) le_rfl (Nat.zero_le _) (topRel_init bs)
  rw [subSlice_self bs] at hmain; exact hmain

private theorem spqrDecodeState_toOption (bs : Bytes) :
    (CryptoVerification.LibsignalSpqrV1.Proto.spqrDecodeState bs).toOption =
      (PqRatchetState.decode bs).toOption := by
  unfold CryptoVerification.LibsignalSpqrV1.Proto.spqrDecodeState
  cases bs with
  | nil => rfl
  | cons b tl =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    cases PqRatchetState.decode (b :: tl) <;> rfl

private theorem spqrSplitEval_eq_map {ℓ : Nat} {Pt : Type} (bs : Bytes) :
    ReductionDsl.spqrSplitEval (ℓ := ℓ) (Pt := Pt) bs =
      ((PqRatchetState.decode bs).toOption).map (fun st =>
        (st.inner.map (fun (.v1 v) => (V1State.encodeRaw v).take 64000),
         (st.versionNegotiation.map (ReductionDsl.spqrVnToV (ℓ := ℓ) (Pt := Pt)),
          st.chain.map (ReductionDsl.spqrChainToV (ℓ := ℓ) (Pt := Pt))))) := by
  unfold ReductionDsl.spqrSplitEval
  rw [← spqrDecodeState_toOption bs]
  cases CryptoVerification.LibsignalSpqrV1.Proto.spqrDecodeState bs <;> rfl

end StageB

theorem spqrMDecode_none_iff (bs : CryptoVerification.E2E.Bytes) (ℓ : Nat) (Pt : Type) :
    spqrMDecode bs = none ↔ ReductionDsl.spqrSplitEval (ℓ := ℓ) (Pt := Pt) bs = none := by
  rw [(spqrMDecode_eq_flatCtx bs).1, spqrSplitEval_eq_map bs,
    Option.map_eq_none_iff, Option.map_eq_none_iff, Option.map_eq_none_iff]
  exact (flatCtx_top bs).1

theorem spqrMDecode_some {bs : CryptoVerification.E2E.Bytes} {st : FlatPqState}
    (h : spqrMDecode bs = some st) :
    st.Valid bs.length ∧
    ∀ (ℓ : Nat) (Pt : Type),
      ReductionDsl.spqrSplitEval (ℓ := ℓ) (Pt := Pt) bs = some (st.toParts bs) := by
  obtain ⟨heq_fc, hval⟩ := spqrMDecode_eq_flatCtx bs
  refine ⟨hval st h, fun ℓ Pt => ?_⟩
  rw [heq_fc] at h
  cases hfc : flatCtx 5 bs 0 0 0 bs.length {} with
  | none => simp [hfc] at h
  | some pr =>
    rcases pr with ⟨cli', fs'⟩
    rw [hfc] at h
    simp only [Option.map_some, Option.some.injEq] at h
    obtain ⟨stPB, hdec, hrel⟩ := (flatCtx_top bs).2 cli' fs' hfc
    rw [spqrSplitEval_eq_map bs, hdec, Option.map_some, topRel_toParts bs hrel, h]

end Computational.Proofs.WordRAM.Compile.Templates.SpqrSplitPure
