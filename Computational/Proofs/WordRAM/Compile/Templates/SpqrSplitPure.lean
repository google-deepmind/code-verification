/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.SpqrSplitTypes  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoCodec.Micro

/-!
# Pure Equivalence for `spqrStateSplit`: `spqrMDecode` ↔ `spqrSplitEval` (`SpqrSplitPure`, lane L1b)

Proves that `spqrMDecode` agrees with `ReductionDsl.spqrSplitEval` on all `bs : Bytes`
and yields `FlatPqState.Valid bs.length` (`spqrMDecode_none_iff`, `spqrMDecode_some`).
-/

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.SpqrSplitPure

open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (ChainParamsPB VersionNegotiationPB EpochDirectionPB ChainEpochPB ChainPB ProtoAuthenticator PolynomialEncoder PolynomialDecoder V1State PqRatchetState)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType DecodeErr RECURSION_LIMIT MIN_TAG decodeVarintAux decodeVarint decodeKey checkWireType takeExact dropExact skipGroupLoop skipFieldNonGroup skipFieldAux skipField mergeUint32 mergeUint64 mergeInt32 mergeBool mergeBytes mergeRepeatedBytes encodeUint32Field encodeUint64Field encodeBoolField encodeBytesField encodeRepeatedBytes mergeFieldsLoop mergeMessage mergeOptMessage mergeRepeatedMessage encodeMessage encodeOptMessage mergeTopLevelMessage decodeTopLevelMessage spqrDecodeState)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrSplitTypes (SliceRef FlatParams FlatVn FlatDir FlatLink FlatChain v1MaxBytesTag v1EncTag v1DecTag FlatV1 FlatPqState readDirAt readLinkAt slotsToFlat setSlot clearRange SpqrMState spqrMInit spqrMFail spqrSkipNonEnd spqrEnterSub spqrFinishVal spqrDispatchSchema spqrFinishKey spqrMStep spqrMMeasure spqrMRunAux spqrMDecode)
open Computational.Proofs.WordRAM.Compile.AutoCodec.Micro (bv64_or_chunk bv64_or_tenth)

/-! ## 1. `Proto` Codec Slice Lemmas & Fuel-Irrelevance -/
section CodecFacts
abbrev MergeFn (M : Type) := M → BitVec 32 → WireType → Bytes → Nat → Except DecodeErr (M × Bytes)
def subSlice (bs : Bytes) (p e : Nat) : Bytes := (bs.take e).drop p
theorem subSlice_self (bs : Bytes) : subSlice bs 0 bs.length = bs := by simp [subSlice]
theorem subSlice_nil (bs : Bytes) {p e : Nat} (h : e ≤ p) : subSlice bs p e = [] := by unfold subSlice; rw [List.drop_eq_nil_iff, List.length_take]; omega
theorem subSlice_cons {bs : Bytes} {p e : Nat} (he : e ≤ bs.length) (hp : p < e) : subSlice bs p e = bs.getD p 0#8 :: subSlice bs (p + 1) e := by
  unfold subSlice; rw [List.drop_eq_getElem_cons (by rw [List.length_take]; omega)]; congr 1; rw [List.getElem_take, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
theorem subSlice_length {bs : Bytes} {p e : Nat} (he : e ≤ bs.length) : (subSlice bs p e).length = e - p := by unfold subSlice; rw [List.length_drop, List.length_take, Nat.min_eq_left he]
theorem subSlice_eq_sliceRef (bs : Bytes) (p k : Nat) : subSlice bs p (p + k) = (⟨p, k⟩ : SliceRef).bytes bs := by
  unfold subSlice SliceRef.bytes; rw [List.drop_take, Nat.add_sub_cancel_left]
theorem subSlice_take_sub {bs : Bytes} {p e k : Nat} (hle : p + k ≤ e) : (subSlice bs p e).take k = subSlice bs p (p + k) := by
  unfold subSlice; rw [List.drop_take, List.take_take, List.drop_take, Nat.min_eq_left (by omega), show p + k - p = k by omega]
theorem subSlice_drop (bs : Bytes) (p e k : Nat) : (subSlice bs p e).drop k = subSlice bs (p + k) e := by unfold subSlice; rw [List.drop_drop]
theorem suffix_to_slice {bs : Bytes} {p e k : Nat} {rest : Bytes} (he : e ≤ bs.length) (hp : p ≤ e) (hkle : k ≤ (subSlice bs p e).length) (hr : rest = (subSlice bs p e).drop k) :
    e - rest.length = p + k ∧ e - rest.length ≤ e ∧ rest = subSlice bs (e - rest.length) e := by
  have hsl := subSlice_length (p := p) he; have hrl : rest.length = e - p - k := by rw [hr, List.length_drop, hsl]
  have hp1 : e - rest.length = p + k := by omega
  rw [hp1, hr, subSlice_drop]; exact ⟨rfl, by omega, rfl⟩
theorem except_bind_toOption {ε α β : Type} (x : Except ε α) (f : α → Except ε β) : (x >>= f).toOption = x.toOption.bind (fun a => (f a).toOption) := by cases x <;> rfl
theorem takeExact_toOption : ∀ (n : Nat) (bs : Bytes), (takeExact n bs).toOption = if bs.length < n then none else some (bs.take n, bs.drop n)
  | 0, _ | _ + 1, [] => by simp [takeExact, Except.toOption]
  | k + 1, b :: rest => by simp only [takeExact, except_bind_toOption, takeExact_toOption k rest, List.length_cons]; by_cases h : rest.length < k <;> simp [h, show (rest.length + 1 < k + 1) ↔ rest.length < k by omega, Option.bind, Except.toOption]
theorem dropExact_toOption : ∀ (n : Nat) (bs : Bytes), (dropExact n bs).toOption = if bs.length < n then none else some (bs.drop n)
  | 0, _ | _ + 1, [] => by simp [dropExact, Except.toOption]
  | k + 1, b :: rest => by simp only [dropExact, dropExact_toOption k rest, List.length_cons, List.drop_succ_cons]; exact if_congr (by omega) rfl rfl
theorem decodeVarintAux_suffix : ∀ (fuel idx : Nat) (acc : BitVec 64) (bs : Bytes) (v : BitVec 64) (rest : Bytes),
    (decodeVarintAux fuel idx acc bs).toOption = some (v, rest) → ∃ k, 1 ≤ k ∧ k ≤ bs.length ∧ rest = bs.drop k
  | 0, _, _, _, _, _, h | _ + 1, _, _, [], _, _, h => by simp [decodeVarintAux, Except.toOption] at h
  | fuel + 1, idx, acc, b :: tl, v, rest, h => by
    simp only [decodeVarintAux] at h; split_ifs at h
    all_goals first
      | (simp [Except.toOption] at h; done)
      | (simp only [Except.toOption, Option.some.injEq, Prod.mk.injEq] at h; exact ⟨1, le_rfl, by simp, h.2.symm⟩)
      | (obtain ⟨k, _, _, hr⟩ := decodeVarintAux_suffix fuel (idx + 1) _ tl v rest h; exact ⟨k + 1, by omega, by simp; omega, hr⟩)
theorem decodeVarint_slice {bs : Bytes} {p e : Nat} {v : BitVec 64} {rest : Bytes} (he : e ≤ bs.length) (hp : p ≤ e)
    (h : (decodeVarint (subSlice bs p e)).toOption = some (v, rest)) : p < e - rest.length ∧ e - rest.length ≤ e ∧ rest = subSlice bs (e - rest.length) e := by
  obtain ⟨k, _, hkle, hr⟩ := decodeVarintAux_suffix 10 0 0#64 _ v rest h; obtain ⟨heq, h2, h3⟩ := suffix_to_slice he hp hkle hr; exact ⟨by omega, h2, h3⟩
theorem decodeVarint_length_lt {bs : Bytes} {v : BitVec 64} {rest : Bytes} (h : (decodeVarint bs).toOption = some (v, rest)) : rest.length < bs.length := by
  obtain ⟨k, _, _, rfl⟩ := decodeVarintAux_suffix 10 0 0#64 bs v rest h; rw [List.length_drop]; omega
theorem decodeKey_toOption (bs : Bytes) :
    (decodeKey bs).toOption = match (decodeVarint bs).toOption with
      | none => none | some (key, rest) => if key > 0xffffffff#64 then none else match WireType.ofU64? (key &&& 0x7#64) with
          | none => none | some wt => let tag : BitVec 32 := (key >>> 3).truncate 32; if tag < MIN_TAG then none else some ((tag, wt), rest) := by
  unfold decodeKey; rw [except_bind_toOption]; rcases (decodeVarint bs).toOption with _ | ⟨key, rest⟩; · rfl
  · dsimp only [Option.bind]; by_cases hk : key > 0xffffffff#64; · simp [hk, Except.toOption]
    simp only [hk, ↓reduceIte]; cases WireType.ofU64? (key &&& 0x7#64) with | none => rfl | some _ => dsimp only [Option.bind]; split_ifs <;> rfl
theorem decodeKey_some {bs : Bytes} {tag : BitVec 32} {wt : WireType} {rest : Bytes} (h : (decodeKey bs).toOption = some ((tag, wt), rest)) :
    (∃ k, 1 ≤ k ∧ k ≤ bs.length ∧ rest = bs.drop k) ∧ 1 ≤ tag.toNat ∧ tag.toNat < 2 ^ 29 := by
  rw [decodeKey_toOption] at h; cases hdv : (decodeVarint bs).toOption with | none => simp [hdv] at h | some pr =>
    rcases pr with ⟨key, rest0⟩; rw [hdv] at h; dsimp only at h; by_cases hk : key > 0xffffffff#64; · simp [hk] at h
    rw [ite_eq_right hk] at h; cases hwt : WireType.ofU64? (key &&& 0x7#64) with | none => simp [hwt] at h | some wt' =>
      rw [hwt] at h; dsimp only at h; by_cases ht : (key >>> 3).truncate 32 < MIN_TAG; · simp [ht] at h
      rw [ite_eq_right ht] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      have hk_le : key.toNat ≤ 0xffffffff := by simpa [BitVec.lt_def] using hk
      have ht_ge : ¬ ((key >>> 3).truncate 32).toNat < 1 := by simpa [MIN_TAG, BitVec.lt_def] using ht
      have ht_lt : ((key >>> 3).truncate 32).toNat < 2 ^ 29 := by rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
      exact ⟨decodeVarintAux_suffix 10 0 0#64 bs key rest0 hdv, by omega, ht_lt⟩
theorem decodeKey_length_lt {bs : Bytes} {kw : BitVec 32 × WireType} {rest : Bytes} (h : (decodeKey bs).toOption = some (kw, rest)) : rest.length < bs.length := by
  obtain ⟨⟨k, _, _, rfl⟩, _, _⟩ := decodeKey_some h; rw [List.length_drop]; omega
theorem decodeKey_slice {bs : Bytes} {p e : Nat} {tag : BitVec 32} {wt : WireType} {rest : Bytes} (he : e ≤ bs.length) (hp : p ≤ e)
    (h : (decodeKey (subSlice bs p e)).toOption = some ((tag, wt), rest)) : p < e - rest.length ∧ e - rest.length ≤ e ∧ rest = subSlice bs (e - rest.length) e ∧ 1 ≤ tag.toNat ∧ tag.toNat < 2 ^ 29 := by
  obtain ⟨⟨k, _, hkle, hr⟩, h1, h2⟩ := decodeKey_some h; obtain ⟨heq, hle, hrest⟩ := suffix_to_slice he hp hkle hr; exact ⟨by omega, hle, hrest, h1, h2⟩
theorem skipFieldNonGroup_suffix {wt : WireType} {bs rest : Bytes} (h : (skipFieldNonGroup wt bs).toOption = some rest) : ∃ k, k ≤ bs.length ∧ rest = bs.drop k := by
  cases wt with
  | varint => simp only [skipFieldNonGroup, except_bind_toOption] at h; cases hdv : (decodeVarint bs).toOption with | none => simp [hdv] at h | some pr =>
      rcases pr with ⟨v, r⟩; rw [hdv] at h; simp only [Option.bind, Except.toOption, Option.some.injEq] at h; obtain ⟨k, _, hkle, hr⟩ := decodeVarintAux_suffix 10 0 0#64 bs v r hdv; exact ⟨k, hkle, h ▸ hr⟩
  | ThirtyTwoBit | SixtyFourBit => simp only [skipFieldNonGroup, dropExact_toOption] at h; split_ifs at h; simp only [Option.some.injEq] at h; exact ⟨_, by omega, h.symm⟩
  | lengthDelimited => simp only [skipFieldNonGroup, except_bind_toOption] at h; cases hdv : (decodeVarint bs).toOption with | none => simp [hdv] at h | some pr =>
      rcases pr with ⟨len, r0⟩; rw [hdv] at h; simp only [Option.bind, dropExact_toOption] at h; split_ifs at h with hlt; simp only [Option.some.injEq] at h
      obtain ⟨k, _, hkle, rfl⟩ := decodeVarintAux_suffix 10 0 0#64 bs len r0 hdv; rw [List.length_drop] at hlt; rw [List.drop_drop] at h; exact ⟨k + len.toNat, by omega, h.symm⟩
  | startGroup | endGroup => simp [skipFieldNonGroup, Except.toOption] at h
abbrev SkipGOK (n : Nat) : Prop := ∀ (bs : Bytes), bs.length ≤ n → ∀ d tag f1 f2, bs.length ≤ f1 → bs.length ≤ f2 →
  (skipGroupLoop (skipFieldAux d) f1 tag bs).toOption = (skipGroupLoop (skipFieldAux d) f2 tag bs).toOption ∧
  ∀ rest, (skipGroupLoop (skipFieldAux d) f1 tag bs).toOption = some rest → ∃ k, 1 ≤ k ∧ k ≤ bs.length ∧ rest = bs.drop k
abbrev SkipFOK (n : Nat) : Prop := ∀ (bs : Bytes), bs.length ≤ n → ∀ d wt tag rest, (skipFieldAux d wt tag bs).toOption = some rest → ∃ k, k ≤ bs.length ∧ rest = bs.drop k
theorem skip_fuel_and_suffix : ∀ n, SkipGOK n ∧ SkipFOK n := by
  have mkF : ∀ n, SkipGOK n → SkipFOK n := fun n hg bs hbs d wt tag rest hsf => by
    cases d with | zero => simp [skipFieldAux, Except.toOption] at hsf | succ d' =>
      simp only [skipFieldAux] at hsf; split_ifs at hsf
      · obtain ⟨k, _, hkle, hr⟩ := (hg bs hbs d' tag bs.length bs.length le_rfl le_rfl).2 rest hsf; exact ⟨k, hkle, hr⟩
      · exact skipFieldNonGroup_suffix hsf
  intro n; induction n with
  | zero =>
    have hg : SkipGOK 0 := fun bs hbs d tag f1 f2 _ _ => by
      obtain rfl : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
      have h0 : ∀ f, (skipGroupLoop (skipFieldAux d) f tag []).toOption = none := fun f => by cases f <;> simp [skipGroupLoop, decodeKey, decodeVarint, decodeVarintAux, bind, Except.bind, Except.toOption]
      rw [h0 f1, h0 f2]; exact ⟨rfl, fun _ h => by cases h⟩
    exact ⟨hg, mkF 0 hg⟩
  | succ n ih =>
    obtain ⟨ihG, ihF⟩ := ih
    have hg : SkipGOK (n + 1) := fun bs hbs d tag f1 f2 hf1 hf2 => by
      cases bs with | nil => exact ihG [] (by simp) d tag f1 f2 (by simp) (by simp) | cons b tl =>
        obtain ⟨f1', rfl⟩ : ∃ k, f1 = k + 1 := ⟨f1 - 1, by simp at hf1; omega⟩; obtain ⟨f2', rfl⟩ : ∃ k, f2 = k + 1 := ⟨f2 - 1, by simp at hf2; omega⟩
        simp only [skipGroupLoop, except_bind_toOption]; cases hdk : (decodeKey (b :: tl)).toOption with | none => exact ⟨rfl, fun _ h => by cases h⟩ | some pr =>
          rcases pr with ⟨⟨itag, iwt⟩, r0⟩; obtain ⟨⟨k0, hk0_1, hk0_le, hr0⟩, _, _⟩ := decodeKey_some hdk
          have hr0_len : r0.length ≤ n := by rw [hr0, List.length_drop]; simp only [List.length_cons] at hbs ⊢; omega
          dsimp only [Option.bind]; split_ifs with hend hne; · simp [Except.toOption]
          · simp only [Except.toOption, Option.some.injEq]; exact ⟨trivial, fun rest h => ⟨k0, hk0_1, hk0_le, h ▸ hr0⟩⟩
          · rw [except_bind_toOption, except_bind_toOption]; cases hsf : (skipFieldAux d iwt itag r0).toOption with | none => exact ⟨rfl, fun _ h => by cases h⟩ | some r1 =>
              obtain ⟨k1, hk1_le, hr1⟩ := ihF r0 hr0_len d iwt itag r1 hsf
              obtain ⟨heq, hsuf⟩ := ihG r1 (by rw [hr1, List.length_drop]; omega) d tag f1' f2' (by rw [hr1, List.length_drop, hr0, List.length_drop]; simp only [List.length_cons] at hf1 ⊢; omega) (by rw [hr1, List.length_drop, hr0, List.length_drop]; simp only [List.length_cons] at hf2 ⊢; omega)
              refine ⟨heq, fun rest h => ?_⟩; obtain ⟨k2, hk2_1, hk2_le, hr2⟩ := hsuf rest h
              rw [hr0, List.length_drop] at hk1_le; rw [hr1, hr0, List.drop_drop, List.length_drop] at hk2_le; rw [hr2, hr1, hr0, List.drop_drop, List.drop_drop]; exact ⟨k0 + (k1 + k2), by omega, by omega, rfl⟩
    exact ⟨hg, mkF (n + 1) hg⟩
theorem skipGroupLoop_unroll (d : Nat) (tag : BitVec 32) (bs : Bytes) :
    (skipGroupLoop (skipFieldAux d) bs.length tag bs).toOption = match (decodeKey bs).toOption with
      | none => none | some ((itag, iwt), rest) => if iwt == .endGroup then if itag != tag then none else some rest
        else match (skipFieldAux d iwt itag rest).toOption with | none => none | some rest' => (skipGroupLoop (skipFieldAux d) rest'.length tag rest').toOption := by
  cases bs with
  | nil => simp [skipGroupLoop, decodeKey, decodeVarint, decodeVarintAux, Bind.bind, Except.bind, Except.toOption]
  | cons b tl =>
    simp only [List.length_cons, skipGroupLoop, except_bind_toOption]; cases hdk : (decodeKey (b :: tl)).toOption with | none => rfl | some pr =>
      rcases pr with ⟨⟨itag, iwt⟩, rest⟩; have hr_lt := decodeKey_length_lt hdk; dsimp only [Option.bind]; split_ifs <;> try rfl
      rw [except_bind_toOption]; cases hsf : (skipFieldAux d iwt itag rest).toOption with | none => rfl | some rest' =>
        obtain ⟨k, _, rfl⟩ := (skip_fuel_and_suffix rest.length).2 rest le_rfl d iwt itag rest' hsf
        exact ((skip_fuel_and_suffix _).1 _ le_rfl d tag tl.length _ (by rw [List.length_drop]; simp at hr_lt; omega) le_rfl).1
theorem skipField_slice {bs : Bytes} {p e d : Nat} {wt : WireType} {tag : BitVec 32} {rest : Bytes} (he : e ≤ bs.length) (hp : p ≤ e)
    (h : (skipField wt tag (subSlice bs p e) d).toOption = some rest) : p ≤ e - rest.length ∧ e - rest.length ≤ e ∧ rest = subSlice bs (e - rest.length) e := by
  obtain ⟨k, hkle, hr⟩ := (skip_fuel_and_suffix _).2 _ le_rfl d wt tag rest h; obtain ⟨heq, h2, h3⟩ := suffix_to_slice he hp hkle hr; exact ⟨by omega, h2, h3⟩
theorem skipField_length_le {wt : WireType} {tag : BitVec 32} {bs rest : Bytes} {d : Nat} (h : (skipField wt tag bs d).toOption = some rest) : rest.length ≤ bs.length := by
  obtain ⟨k, _, rfl⟩ := (skip_fuel_and_suffix bs.length).2 bs le_rfl d wt tag rest h; rw [List.length_drop]; omega
theorem mergeFieldsLoop_fuel_irrel {M : Type} (mf : MergeFn M) (hmf : ∀ m t wt b d m' r, (mf m t wt b d).toOption = some (m', r) → r.length ≤ b.length) :
    ∀ (n : Nat) (bs : Bytes), bs.length ≤ n → ∀ (m : M) (d f1 f2 : Nat), bs.length ≤ f1 → bs.length ≤ f2 →
      (mergeFieldsLoop mf f1 m bs d).toOption = (mergeFieldsLoop mf f2 m bs d).toOption
  | 0, bs, hbs, _, _, f1, f2, _, _ => by obtain rfl : bs = [] := List.eq_nil_of_length_eq_zero (by omega); cases f1 <;> cases f2 <;> rfl
  | _ + 1, [], _, _, _, f1, f2, _, _ => by cases f1 <;> cases f2 <;> rfl
  | n + 1, b :: tl, hbs, m, d, f1, f2, hf1, hf2 => by
    obtain ⟨f1', rfl⟩ : ∃ k, f1 = k + 1 := ⟨f1 - 1, by simp at hf1; omega⟩; obtain ⟨f2', rfl⟩ : ∃ k, f2 = k + 1 := ⟨f2 - 1, by simp at hf2; omega⟩
    simp only [mergeFieldsLoop, except_bind_toOption]; cases hdk : (decodeKey (b :: tl)).toOption with | none => rfl | some pr =>
      rcases pr with ⟨⟨tag, wt⟩, rest⟩; have hr_lt := decodeKey_length_lt hdk; dsimp only [Option.bind]
      cases hm : (mf m tag wt rest d).toOption with | none => rfl | some pm =>
        rcases pm with ⟨m', rest'⟩; have hr'_le := hmf m tag wt rest d m' rest' hm
        exact mergeFieldsLoop_fuel_irrel mf hmf n rest' (by simp at hbs hr_lt; omega) m' d f1' f2' (by simp at hf1 hr_lt; omega) (by simp at hf2 hr_lt; omega)
theorem mergeFieldsLoop_unroll {M : Type} (mf : MergeFn M) (hmf : ∀ m t wt b d m' r, (mf m t wt b d).toOption = some (m', r) → r.length ≤ b.length) (m : M) (b : BitVec 8) (tl : Bytes) (d : Nat) :
    (mergeFieldsLoop mf (b :: tl).length m (b :: tl) d).toOption = match (decodeKey (b :: tl)).toOption with
      | none => none | some ((tag, wt), rest) => match (mf m tag wt rest d).toOption with | none => none | some (m', rest') => (mergeFieldsLoop mf rest'.length m' rest' d).toOption := by
  simp only [List.length_cons, mergeFieldsLoop, except_bind_toOption]; cases hdk : (decodeKey (b :: tl)).toOption with | none => rfl | some pr =>
    rcases pr with ⟨⟨tag, wt⟩, rest⟩; have hr_lt := decodeKey_length_lt hdk; dsimp only [Option.bind]
    cases hm : (mf m tag wt rest d).toOption with | none => rfl | some pm =>
      rcases pm with ⟨m', rest'⟩; have hr'_le := hmf m tag wt rest d m' rest' hm
      exact mergeFieldsLoop_fuel_irrel mf hmf tl.length rest' (by simp at hr_lt; omega) m' d tl.length rest'.length (by simp at hr_lt; omega) le_rfl
end CodecFacts

/-! ## 2. Slice-Positioned Schema Evaluator (`flatCtx`) & Machine Denotation (`evalSpqrM`) -/
section FlatEval
structure FlatStore where
  slots : Nat → Nat := fun _ => 0
  encPtsRev : List SliceRef := []
  encPolysRev : List SliceRef := []
  decPtsRev : List SliceRef := []
abbrev SubFn := Nat → Nat → Nat → Nat → FlatStore → Option (Nat × FlatStore)
def storeOf (s : SpqrMState) : FlatStore := ⟨s.slots, s.encPtsRev, s.encPolysRev, s.decPtsRev⟩
def FlatStore.toFlat (fs : FlatStore) : FlatPqState := slotsToFlat fs.slots fs.encPtsRev fs.encPolysRev fs.decPtsRev
def ctxDepth : Nat → Nat | 0 => 100 | 1 | 2 | 3 => 99 | 4 | 5 | 6 | 7 => 98 | 8 | 9 | 10 | 11 | 12 => 97 | _ => 96
def ctxRank (ctx : Nat) : Nat := ctxDepth ctx - 96
inductive SchemaAction | skip | scalar (mode target : Nat) | bytes (target : Nat) | repBytes (target : Nat) | subMsg (nextCtx nextVarTag : Nat)
def schemaOf (ctx cli vt tag : Nat) : SchemaAction :=
  match ctx with
  | 0 => if tag = 1 then .subMsg 1 0 else if tag = 2 then .subMsg 2 0 else if tag = 3 then .subMsg 3 0 else .skip
  | 1 => if tag = 1 then .bytes 2 else if tag = 2 then .scalar 4 4 else if tag = 3 then .scalar 4 5 else if tag = 4 then .subMsg 4 0 else .skip
  | 2 => if tag = 1 then .scalar 4 11 else if tag = 2 then .scalar 5 12 else if tag = 3 then .subMsg 6 0 else if tag = 4 then .bytes 13 else if tag = 5 then .scalar 5 15 else if tag = 6 then .subMsg 5 0 else .skip
  | 3 => if 1 ≤ tag ∧ tag ≤ 11 then .subMsg 7 tag else .skip
  | 4 => if tag = 1 then .scalar 4 7 else if tag = 2 then .scalar 4 8 else .skip
  | 5 => if tag = 1 then .scalar 4 17 else if tag = 2 then .scalar 4 18 else .skip
  | 6 => if tag = 1 then .subMsg 8 0 else if tag = 2 then .subMsg 9 0 else .skip
  | 7 => if tag = 1 then .subMsg 10 0 else if v1EncTag vt ≠ 0 ∧ tag = v1EncTag vt then .subMsg 11 0 else if v1DecTag vt ≠ 0 ∧ tag = v1DecTag vt then .subMsg 12 0 else .skip
  | 8 => let b := 20 + 12 * cli; if tag = 1 then .scalar 4 (b + 1) else if tag = 2 then .bytes (b + 2) else if tag = 3 then .bytes (b + 4) else .skip
  | 9 => let b := 26 + 12 * cli; if tag = 1 then .scalar 4 (b + 1) else if tag = 2 then .bytes (b + 2) else if tag = 3 then .bytes (b + 4) else .skip
  | 10 => let mb := v1MaxBytesTag vt; if tag = 1 then .scalar 5 83 else if tag = 2 then .subMsg 13 0 else if tag = 3 ∧ 3 ≤ mb then .bytes 89 else if tag = 4 ∧ 4 ≤ mb then .bytes 91 else if tag = 5 ∧ 5 ≤ mb then .bytes 93 else .skip
  | 11 => if tag = 1 then .scalar 4 96 else if tag = 2 then .repBytes 0 else if tag = 3 then .repBytes 1 else .skip
  | 12 => if tag = 1 then .scalar 4 100 else if tag = 2 then .scalar 4 101 else if tag = 3 then .repBytes 2 else if tag = 4 then .scalar 6 103 else .skip
  | _ => if tag = 1 then .bytes 85 else if tag = 2 then .bytes 87 else .skip
def enterSubStore (nextCtx nv cli : Nat) (fs : FlatStore) : Nat × FlatStore :=
  match nextCtx with
  | 1 => (cli, { fs with slots := setSlot fs.slots 1 1 }) | 2 => (cli, { fs with slots := setSlot fs.slots 10 1 })
  | 3 => (cli, { fs with slots := setSlot fs.slots 80 1 }) | 4 => (cli, { fs with slots := setSlot fs.slots 6 1 }) | 5 => (cli, { fs with slots := setSlot fs.slots 16 1 })
  | 6 => let cnt := fs.slots 19; let idx := if cnt < 4 then cnt else 4; let cnt' := if cnt < 4 then cnt + 1 else 4
         (idx, { fs with slots := clearRange (setSlot fs.slots 19 cnt') (20 + 12 * idx) 12 })
  | 7 => if fs.slots 81 = nv then (cli, fs) else (cli, { slots := setSlot (clearRange fs.slots 82 22) 81 nv, encPtsRev := [], encPolysRev := [], decPtsRev := [] })
  | 8 => (cli, { fs with slots := setSlot fs.slots (20 + 12 * cli) 1 }) | 9 => (cli, { fs with slots := setSlot fs.slots (26 + 12 * cli) 1 })
  | 10 => (cli, { fs with slots := setSlot fs.slots 82 1 }) | 11 => (cli, { fs with slots := setSlot fs.slots 95 1 })
  | 12 => (cli, { fs with slots := setSlot fs.slots 99 1 }) | _ => (cli, { fs with slots := setSlot fs.slots 84 1 })
def applyScalarStore (mode target val : Nat) (fs : FlatStore) : FlatStore :=
  { fs with slots := setSlot fs.slots target (if mode = 4 then val % 2 ^ 32 else if mode = 5 then val else if val = 0 then 0 else 1) }
def applyBytesStore (target p2 val : Nat) (fs : FlatStore) : FlatStore := { fs with slots := setSlot (setSlot fs.slots target p2) (target + 1) val }
def applyRepBytesStore (target p2 val : Nat) (fs : FlatStore) : FlatStore :=
  let sl : SliceRef := ⟨p2, val⟩; if target = 0 then { fs with encPtsRev := sl :: fs.encPtsRev } else if target = 1 then { fs with encPolysRev := sl :: fs.encPolysRev } else { fs with decPtsRev := sl :: fs.decPtsRev }
def flatLenStep (bs : Bytes) (p1 curEnd : Nat) (wt : WireType) (k : Nat → Nat → Option (Nat × FlatStore)) : Option (Nat × Nat × FlatStore) :=
  if wt == .lengthDelimited then match (decodeVarint (subSlice bs p1 curEnd)).toOption with
    | none => none | some (lenBV, rest') => let p2 := curEnd - rest'.length; let val := lenBV.toNat; if p1 < p2 ∧ val ≤ curEnd - p2 then (k p2 val).map fun (cli', fs') => (p2 + val, cli', fs') else none else none
def flatFieldStep (sub : SubFn) (bs : Bytes) (ctx cli p1 curEnd : Nat) (tagBV : BitVec 32) (wt : WireType) (fs : FlatStore) : Option (Nat × Nat × FlatStore) :=
  match schemaOf ctx cli (fs.slots 81) tagBV.toNat with
  | .skip => match (skipField wt tagBV (subSlice bs p1 curEnd) (ctxDepth ctx)).toOption with | none => none | some rest' => let p2 := curEnd - rest'.length; if p1 ≤ p2 then some (p2, cli, fs) else none
  | .scalar mode tgt => if wt == .varint then match (decodeVarint (subSlice bs p1 curEnd)).toOption with | none => none | some (valBV, rest') => let p2 := curEnd - rest'.length; if p1 < p2 then some (p2, cli, applyScalarStore mode tgt valBV.toNat fs) else none else none
  | .bytes tgt => flatLenStep bs p1 curEnd wt fun p2 val => some (cli, applyBytesStore tgt p2 val fs)
  | .repBytes tgt => flatLenStep bs p1 curEnd wt fun p2 val => some (cli, applyRepBytesStore tgt p2 val fs)
  | .subMsg nextCtx nv => flatLenStep bs p1 curEnd wt fun p2 val => let (cli1, fs1) := enterSubStore nextCtx nv cli fs; sub nextCtx cli1 p2 (p2 + val) fs1
theorem flatLenStep_elim {bs : Bytes} {p1 curEnd p2 cli' : Nat} {wt : WireType} {k : Nat → Nat → Option (Nat × FlatStore)} {fs' : FlatStore}
    (h : flatLenStep bs p1 curEnd wt k = some (p2, cli', fs')) : ∃ p0 val, p1 < p0 ∧ p0 + val ≤ curEnd ∧ p2 = p0 + val ∧ k p0 val = some (cli', fs') := by
  unfold flatLenStep at h; split_ifs at h; cases hdv : (decodeVarint (subSlice bs p1 curEnd)).toOption with | none => simp [hdv] at h | some pr =>
    rcases pr with ⟨v, r⟩; rw [hdv] at h; dsimp only at h; split_ifs at h with hok
    cases hk : k (curEnd - r.length) v.toNat with | none => simp [hk] at h | some res =>
      rcases res with ⟨_, _⟩; rw [hk] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h; exact ⟨_, _, hok.1, by omega, h.1.symm, by rw [hk, h.2.1, h.2.2]⟩
theorem flatFieldStep_pos_gt {sub : SubFn} {bs : Bytes} {ctx cli pos p1 curEnd p2 cli' : Nat} {tagBV : BitVec 32} {wt : WireType} {fs fs' : FlatStore}
    (hp1 : pos < p1) (h : flatFieldStep sub bs ctx cli p1 curEnd tagBV wt fs = some (p2, cli', fs')) : pos < p2 := by
  unfold flatFieldStep at h; cases hsc : schemaOf ctx cli (fs.slots 81) tagBV.toNat <;> rw [hsc] at h <;> dsimp only at h
  · cases hsf : (skipField wt tagBV (subSlice bs p1 curEnd) (ctxDepth ctx)).toOption with | none => simp [hsf] at h | some r => rw [hsf] at h; dsimp only at h; split_ifs at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; omega
  · split_ifs at h; cases hdv : (decodeVarint (subSlice bs p1 curEnd)).toOption with | none => simp [hdv] at h | some pr => rcases pr with ⟨v, r⟩; rw [hdv] at h; dsimp only at h; split_ifs at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; omega
  all_goals obtain ⟨_, _, _, _, _, _⟩ := flatLenStep_elim h; omega
def flatLoopOn (sub : SubFn) (bs : Bytes) (ctx cli pos curEnd : Nat) (fs : FlatStore) : Option (Nat × FlatStore) :=
  if _hpos : pos < curEnd then match _hdk : (decodeKey (subSlice bs pos curEnd)).toOption with
    | none => none | some ((tagBV, wt), rest) => let p1 := curEnd - rest.length
      if hp1 : pos < p1 then match hst : flatFieldStep sub bs ctx cli p1 curEnd tagBV wt fs with
        | none => none | some (p2, cli', fs') => have _ : pos < p2 := flatFieldStep_pos_gt hp1 hst; flatLoopOn sub bs ctx cli' p2 curEnd fs'
      else none
  else some (cli, fs)
termination_by curEnd - pos
decreasing_by omega
theorem flatLoopOn_done (sub : SubFn) (bs : Bytes) (ctx cli pos curEnd : Nat) (fs : FlatStore) (h : ¬ pos < curEnd) : flatLoopOn sub bs ctx cli pos curEnd fs = some (cli, fs) := by rw [flatLoopOn]; simp [h]
theorem flatLoopOn_step (sub : SubFn) (bs : Bytes) {ctx cli pos curEnd : Nat} (fs : FlatStore) (he : curEnd ≤ bs.length) (hpos : pos < curEnd) :
    flatLoopOn sub bs ctx cli pos curEnd fs = match (decodeKey (subSlice bs pos curEnd)).toOption with
      | none => none | some ((tagBV, wt), rest) => match flatFieldStep sub bs ctx cli (curEnd - rest.length) curEnd tagBV wt fs with
        | none => none | some (p2, cli', fs') => flatLoopOn sub bs ctx cli' p2 curEnd fs' := by
  conv_lhs => rw [flatLoopOn]; simp only [hpos, ↓reduceDIte]
  cases hdk : (decodeKey (subSlice bs pos curEnd)).toOption with | none => rfl | some pr =>
    rcases pr with ⟨⟨tagBV, wt⟩, rest⟩; obtain ⟨hp1, _, _, _, _⟩ := decodeKey_slice he (Nat.le_of_lt hpos) hdk; simp only [hp1, ↓reduceDIte]; cases flatFieldStep sub bs ctx cli (curEnd - rest.length) curEnd tagBV wt fs <;> rfl
def flatCtx : Nat → Bytes → Nat → Nat → Nat → Nat → FlatStore → Option (Nat × FlatStore)
  | 0, _, _, _, _, _, _ => none | rk + 1, bs, ctx, cli, pos, curEnd, fs => flatLoopOn (flatCtx rk bs) bs ctx cli pos curEnd fs
def runMsgStk (bs : Bytes) : List (Nat × Nat) → Nat → Nat → Nat → Nat → FlatStore → Option FlatStore
  | [], ctx, cli, pos, curEnd, fs => (flatCtx (ctxRank ctx + 1) bs ctx cli pos curEnd fs).map Prod.snd
  | (pCtx, pEnd) :: ms, ctx, cli, pos, curEnd, fs => match flatCtx (ctxRank ctx + 1) bs ctx cli pos curEnd fs with | none => none | some (cli', fs') => runMsgStk bs ms pCtx cli' curEnd pEnd fs'
def runWithGroups (bs : Bytes) (msgDepth : Nat) : List Nat → Nat → List (Nat × Nat) → Nat → Nat → Nat → FlatStore → Option FlatStore
  | [], pos, ms, ctx, cli, curEnd, fs => runMsgStk bs ms ctx cli pos curEnd fs
  | g :: gs, pos, ms, ctx, cli, curEnd, fs => let slice := subSlice bs pos curEnd; let d := 100 - (msgDepth + (g :: gs).length)
    match (skipGroupLoop (skipFieldAux d) slice.length (BitVec.ofNat 32 g) slice).toOption with | none => none | some rest => runWithGroups bs msgDepth gs (curEnd - rest.length) ms ctx cli curEnd fs
def decodeKeyFrom (vi : Nat) (acc : BitVec 64) (slice : Bytes) : Option ((BitVec 32 × WireType) × Bytes) :=
  match (decodeVarintAux (10 - vi) vi acc slice).toOption with
  | none => none | some (key, rest) => if key > 0xffffffff#64 then none else match WireType.ofU64? (key &&& 0x7#64) with | none => none | some wt => let tag : BitVec 32 := (key >>> 3).truncate 32; if tag < MIN_TAG then none else some ((tag, wt), rest)
def dispatchKeyM (bs : Bytes) (s : SpqrMState) (p1 : Nat) (tagBV : BitVec 32) (wt : WireType) : Option FlatStore :=
  match s.grpStk with
  | [] => match flatFieldStep (flatCtx (ctxRank s.ctx) bs) bs s.ctx s.curLinkIdx p1 s.curEnd tagBV wt (storeOf s) with | none => none | some (p2, cli', fs') => runMsgStk bs s.msgStk s.ctx cli' p2 s.curEnd fs'
  | g :: gs => if wt == .endGroup then if tagBV.toNat = g then runWithGroups bs s.msgDepth gs p1 s.msgStk s.ctx s.curLinkIdx s.curEnd (storeOf s) else none
    else match (skipField wt tagBV (subSlice bs p1 s.curEnd) (100 - (s.msgDepth + s.grpDepth))).toOption with | none => none | some rest' => runWithGroups bs s.msgDepth (g :: gs) (s.curEnd - rest'.length) s.msgStk s.ctx s.curLinkIdx s.curEnd (storeOf s)
def dispatchValM (bs : Bytes) (s : SpqrMState) (p2 : Nat) (valBV : BitVec 64) : Option FlatStore :=
  let val := valBV.toNat
  if s.mode = 1 then runWithGroups bs s.msgDepth s.grpStk p2 s.msgStk s.ctx s.curLinkIdx s.curEnd (storeOf s)
  else if s.mode = 4 ∨ s.mode = 5 ∨ s.mode = 6 then runMsgStk bs s.msgStk s.ctx s.curLinkIdx p2 s.curEnd (applyScalarStore s.mode s.target val (storeOf s))
  else if s.curEnd - p2 < val then none
  else if s.mode = 2 then runWithGroups bs s.msgDepth s.grpStk (p2 + val) s.msgStk s.ctx s.curLinkIdx s.curEnd (storeOf s)
  else if s.mode = 3 then let (cli1, fs1) := enterSubStore s.target s.nextVarTag s.curLinkIdx (storeOf s); runMsgStk bs ((s.ctx, s.curEnd) :: s.msgStk) s.target cli1 p2 (p2 + val) fs1
  else if s.mode = 7 then runMsgStk bs s.msgStk s.ctx s.curLinkIdx (p2 + val) s.curEnd (applyBytesStore s.target p2 val (storeOf s))
  else runMsgStk bs s.msgStk s.ctx s.curLinkIdx (p2 + val) s.curEnd (applyRepBytesStore s.target p2 val (storeOf s))
def evalSpqrM (bs : Bytes) (s : SpqrMState) : Option FlatStore :=
  if s.err ≠ 0 then none
  else if s.mode = 0 then if s.shift = 0 then runWithGroups bs s.msgDepth s.grpStk s.pos s.msgStk s.ctx s.curLinkIdx s.curEnd (storeOf s)
    else match decodeKeyFrom (s.shift / 7) (BitVec.ofNat 64 s.acc) (subSlice bs s.pos s.curEnd) with | none => none | some ((tagBV, wt), rest) => dispatchKeyM bs s (s.curEnd - rest.length) tagBV wt
  else match (decodeVarintAux (10 - s.shift / 7) (s.shift / 7) (BitVec.ofNat 64 s.acc) (subSlice bs s.pos s.curEnd)).toOption with | none => none | some (valBV, rest) => dispatchValM bs s (s.curEnd - rest.length) valBV
end FlatEval

/-! ## 3. Stage A: Machine Equivalence (`spqrMDecode` ↔ `flatCtx`) & `FlatPqState.Valid` -/
section StageA
def ValidParent (p c : Nat) : Prop :=
  (p = 0 ∧ (c = 1 ∨ c = 2 ∨ c = 3)) ∨ (p = 1 ∧ c = 4) ∨ (p = 2 ∧ (c = 5 ∨ c = 6)) ∨ (p = 3 ∧ c = 7) ∨
  (p = 6 ∧ (c = 8 ∨ c = 9)) ∨ (p = 7 ∧ (c = 10 ∨ c = 11 ∨ c = 12)) ∨ (p = 10 ∧ c = 13)
theorem validParent_rank {p c : Nat} (h : ValidParent p c) : ctxRank c + 1 = ctxRank p ∧ ctxDepth c + 1 = ctxDepth p ∧ c ≤ 13 := by
  rcases h with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> decide
def CtxStackWF (topEnd : Nat) : Nat → Nat → List (Nat × Nat) → Prop
  | ctx, curEnd, [] => ctx = 0 ∧ curEnd = topEnd
  | ctx, curEnd, (pCtx, pEnd) :: ms => ValidParent pCtx ctx ∧ curEnd ≤ pEnd ∧ CtxStackWF topEnd pCtx pEnd ms
theorem ctxStackWF_props {topEnd : Nat} : ∀ {ctx curEnd : Nat} {ms : List (Nat × Nat)}, CtxStackWF topEnd ctx curEnd ms →
    ctx ≤ 13 ∧ curEnd ≤ topEnd ∧ ctxRank ctx + ms.length = 4 ∧ ctxDepth ctx = 100 - ms.length ∧ ms.length ≤ 4
  | _, _, [], ⟨rfl, rfl⟩ => ⟨by decide, le_rfl, rfl, rfl, by decide⟩
  | _, _, _ :: _, ⟨hp, hle, hwf⟩ => by
    obtain ⟨_, hpTop, hrk, hd_p, hml⟩ := ctxStackWF_props hwf; obtain ⟨hrk_s, hd_s, hctx13⟩ := validParent_rank hp
    simp only [List.length_cons]; exact ⟨hctx13, le_trans hle hpTop, by omega, by omega, by omega⟩
structure SpqrMInv (topEnd : Nat) (s : SpqrMState) : Prop where
  pos_le  : s.pos ≤ s.curEnd ∧ s.curEnd ≤ topEnd
  stk_wf  : s.msgDepth = s.msgStk.length ∧ (s.err = 0 → CtxStackWF topEnd s.ctx s.curEnd s.msgStk)
  grp_wf  : s.grpDepth = s.grpStk.length ∧ s.msgDepth + s.grpDepth ≤ 100 ∧ ∀ g ∈ s.grpStk, g < 2 ^ 32
  mode_wf : s.mode ≤ 8 ∧ (s.err = 0 → 3 ≤ s.mode → s.grpDepth = 0 ∧ (s.mode = 3 → ValidParent s.ctx s.target))
  shf_wf  : ∃ vi, vi ≤ 9 ∧ s.shift = vi * 7 ∧ (vi = 0 → s.acc = 0)
  acc_lt  : s.acc < 2 ^ 64
  err_wf  : s.err ≤ 1 ∧ (s.err ≠ 0 → s.pos = topEnd ∧ s.curEnd = topEnd ∧ s.msgDepth = 0 ∧ s.msgStk = [] ∧ s.mode = 0 ∧ s.shift = 0)
abbrev StepOK (bs : Bytes) (s s' : SpqrMState) (rhs : Option FlatStore) : Prop :=
  SpqrMInv bs.length s' ∧ spqrMMeasure bs.length s' < spqrMMeasure bs.length s ∧ evalSpqrM bs s' = rhs
@[simp] theorem setSlot_apply (sl : Nat → Nat) (k v i : Nat) : setSlot sl k v i = if i = k then v else sl i := by
  by_cases h : i = k; · subst h; simp [setSlot]
  · simp [setSlot, h]
theorem enterSubStore_nv_irrel {nextCtx nv1 nv2 cli : Nat} {fs : FlatStore} (h : nextCtx = 7 → nv1 = nv2) :
    enterSubStore nextCtx nv1 cli fs = enterSubStore nextCtx nv2 cli fs := by unfold enterSubStore; split <;> first | rfl | rw [h rfl]
theorem decodeVarintAux_step {vi acc : Nat} (hvi : vi ≤ 9) (hacc : acc < 2 ^ 64) (b8 : BitVec 8) (tl : Bytes) :
    (decodeVarintAux (10 - vi) vi (BitVec.ofNat 64 acc) (b8 :: tl)).toOption =
      if b8.toNat < 128 then if vi = 9 ∧ 1 < b8.toNat then none else some (BitVec.ofNat 64 (acc ||| (b8.toNat <<< (vi * 7))), tl)
      else if vi = 9 then none else (decodeVarintAux (10 - (vi + 1)) (vi + 1) (BitVec.ofNat 64 (acc ||| ((b8.toNat &&& 127) <<< (vi * 7)))) tl).toOption := by
  have hb8_eq : BitVec.ofNat 8 b8.toNat = b8 := by simp
  by_cases h9 : vi = 9
  · subst h9; rw [show 10 - 9 = 1 from rfl]; dsimp only [decodeVarintAux]; simp only [beq_self_eq_true, ↓reduceIte, true_and, show 9 * 7 = 63 by decide]
    have hge2 : (b8 ≥ 0x02#8) ↔ 1 < b8.toNat := by simp only [ge_iff_le, BitVec.le_def]; change 2 ≤ b8.toNat ↔ _; omega
    by_cases hb128 : b8.toNat < 128
    · simp only [hb128, ↓reduceIte]; by_cases hb1 : 1 < b8.toNat
      · rw [ite_eq_left (hge2.mpr hb1), ite_eq_left hb1]; rfl
      · rw [ite_eq_right (mt hge2.mp hb1), ite_eq_right hb1]; obtain ⟨heq, _⟩ := bv64_or_tenth hacc (by omega : b8.toNat ≤ 1); rw [hb8_eq] at heq; rw [heq]; rfl
    · simp only [hb128, ↓reduceIte]; rw [ite_eq_left (hge2.mpr (by omega))]; rfl
  · obtain ⟨f, hf⟩ : ∃ f, 10 - vi = f + 1 := ⟨9 - vi, by omega⟩
    rw [hf]; dsimp only [decodeVarintAux]; simp only [beq_false_of_ne h9, Bool.false_eq_true, ↓reduceIte, h9, false_and]
    obtain ⟨heq, _⟩ := bv64_or_chunk (vi := vi) (b := b8.toNat) hacc (by omega); rw [hb8_eq] at heq; rw [heq]
    have hlt80 : (b8 < 0x80#8) ↔ b8.toNat < 128 := by simp only [BitVec.lt_def]; rfl
    by_cases hb128 : b8.toNat < 128
    · rw [ite_eq_left (hlt80.mpr hb128), ite_eq_left hb128, show b8.toNat &&& 127 = b8.toNat by rw [show (127 : Nat) = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hb128]]; rfl
    · rw [ite_eq_right (mt hlt80.mp hb128), ite_eq_right hb128, show f = 10 - (vi + 1) by omega]
theorem spqrDispatchSchema_spec (topEnd p1 tag wt : Nat) (s0 : SpqrMState) (hctx : s0.ctx ≤ 13) :
    match schemaOf s0.ctx s0.curLinkIdx (s0.slots 81) tag with
    | .skip => spqrDispatchSchema topEnd p1 tag wt s0 = if wt = 4 then spqrMFail topEnd s0 else if s0.msgDepth + s0.grpDepth = 100 then spqrMFail topEnd s0 else spqrSkipNonEnd topEnd p1 tag wt s0
    | .scalar m tgt => (m = 4 ∨ m = 5 ∨ m = 6) ∧ spqrDispatchSchema topEnd p1 tag wt s0 = if wt = 0 then { s0 with mode := m, target := tgt } else spqrMFail topEnd s0
    | .bytes tgt => spqrDispatchSchema topEnd p1 tag wt s0 = if wt = 2 then { s0 with mode := 7, target := tgt } else spqrMFail topEnd s0
    | .repBytes tgt => spqrDispatchSchema topEnd p1 tag wt s0 = if wt = 2 then { s0 with mode := 8, target := tgt } else spqrMFail topEnd s0
    | .subMsg nextCtx nv => ∃ nv', (nextCtx = 7 → nv' = nv) ∧ ValidParent s0.ctx nextCtx ∧
        spqrDispatchSchema topEnd p1 tag wt s0 = if wt = 2 then { s0 with mode := 3, target := nextCtx, nextVarTag := nv' } else spqrMFail topEnd s0 := by
  generalize hsch : schemaOf s0.ctx s0.curLinkIdx (s0.slots 81) tag = act
  rcases (show s0.ctx = 0 ∨ s0.ctx = 1 ∨ s0.ctx = 2 ∨ s0.ctx = 3 ∨ s0.ctx = 4 ∨ s0.ctx = 5 ∨ s0.ctx = 6 ∨ s0.ctx = 7 ∨ s0.ctx = 8 ∨ s0.ctx = 9 ∨ s0.ctx = 10 ∨ s0.ctx = 11 ∨ s0.ctx = 12 ∨ s0.ctx = 13 by omega)
    with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc <;>
  · rw [hc] at hsch ⊢; simp only [schemaOf] at hsch; split_ifs at hsch <;>
    · subst hsch; unfold spqrDispatchSchema; rw [hc]
      simp only [*, Nat.reduceEqDiff, ↓reduceIte, and_true, true_and, ValidParent, false_implies, or_true, false_and, and_false, or_false]
      try first | trivial | exact ⟨tag, fun _ => rfl, rfl⟩ | exact ⟨s0.nextVarTag, rfl⟩ | (refine ⟨s0.nextVarTag, ?_⟩; split_ifs <;> first | rfl | (exfalso; simp_all))
theorem spqrEnterSub_parts (p1 val : Nat) (s0 : SpqrMState) :
    let s' := spqrEnterSub p1 val s0; let (cli1, fs1) := enterSubStore s0.target s0.nextVarTag s0.curLinkIdx (storeOf s0)
    s'.pos = p1 ∧ s'.curEnd = p1 + val ∧ s'.ctx = s0.target ∧ s'.msgDepth = s0.msgDepth + 1 ∧ s'.msgStk = (s0.ctx, s0.curEnd) :: s0.msgStk ∧
    s'.grpDepth = s0.grpDepth ∧ s'.grpStk = s0.grpStk ∧ s'.mode = s0.mode ∧ s'.shift = s0.shift ∧ s'.acc = s0.acc ∧ s'.err = s0.err ∧ s'.curLinkIdx = cli1 ∧ storeOf s' = fs1 := by
  unfold spqrEnterSub; dsimp only
  rcases (show s0.target = 1 ∨ s0.target = 2 ∨ s0.target = 3 ∨ s0.target = 4 ∨ s0.target = 5 ∨ s0.target = 6 ∨ s0.target = 7 ∨ s0.target = 8 ∨ s0.target = 9 ∨ s0.target = 10 ∨ s0.target = 11 ∨ s0.target = 12 ∨
      (s0.target ≠ 1 ∧ s0.target ≠ 2 ∧ s0.target ≠ 3 ∧ s0.target ≠ 4 ∧ s0.target ≠ 5 ∧ s0.target ≠ 6 ∧ s0.target ≠ 7 ∧ s0.target ≠ 8 ∧ s0.target ≠ 9 ∧ s0.target ≠ 10 ∧ s0.target ≠ 11 ∧ s0.target ≠ 12) by omega)
    with h | h | h | h | h | h | h | h | h | h | h | h | ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  all_goals first
    | (rw [h]; simp [enterSubStore, storeOf]; done)
    | (rw [h]; by_cases hc : s0.slots 19 < 4 <;> simp [enterSubStore, storeOf, hc]; done)
    | (rw [h]; by_cases hv : s0.slots 81 = s0.nextVarTag <;> simp [enterSubStore, storeOf, hv]; done)
    | (have hd : enterSubStore s0.target s0.nextVarTag s0.curLinkIdx (storeOf s0) = (s0.curLinkIdx, { storeOf s0 with slots := setSlot s0.slots 84 1 }) := by unfold enterSubStore; split <;> first | rfl | omega
       rw [hd]; simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, storeOf])
theorem stepOK_fail (bs : Bytes) {s s0 : SpqrMState} (hgrp : s0.grpDepth = s0.grpStk.length ∧ s0.grpDepth ≤ 100 ∧ ∀ g ∈ s0.grpStk, g < 2 ^ 32)
    (hm : 0 < spqrMMeasure bs.length s) : StepOK bs s (spqrMFail bs.length s0) none :=
  ⟨⟨⟨le_rfl, le_rfl⟩, ⟨rfl, fun h => by simp [spqrMFail] at h⟩, ⟨hgrp.1, by dsimp only [spqrMFail]; omega, hgrp.2.2⟩,
    ⟨by dsimp only [spqrMFail]; decide, fun h => by simp [spqrMFail] at h⟩, ⟨0, by decide, rfl, fun _ => rfl⟩,
    by dsimp only [spqrMFail]; norm_num, ⟨by dsimp only [spqrMFail]; decide, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩⟩,
   by rw [show spqrMMeasure bs.length (spqrMFail bs.length s0) = 0 by simp [spqrMMeasure, spqrMFail]]; exact hm, by simp [evalSpqrM, spqrMFail]⟩
theorem inv_of_reset {n : Nat} {s' : SpqrMState} (hp : s'.pos ≤ s'.curEnd) (he : s'.curEnd ≤ n)
    (hstk : s'.msgDepth = s'.msgStk.length ∧ (s'.err = 0 → CtxStackWF n s'.ctx s'.curEnd s'.msgStk))
    (hgrp : s'.grpDepth = s'.grpStk.length ∧ s'.msgDepth + s'.grpDepth ≤ 100 ∧ ∀ g ∈ s'.grpStk, g < 2 ^ 32)
    (hm : s'.mode ≤ 8) (harm : 3 ≤ s'.mode → s'.grpDepth = 0 ∧ (s'.mode = 3 → ValidParent s'.ctx s'.target)) (hsh : s'.shift = 0) (hac : s'.acc = 0) (her : s'.err = 0) : SpqrMInv n s' :=
  ⟨⟨hp, he⟩, hstk, hgrp, ⟨hm, fun _ h3 => harm h3⟩, ⟨0, by decide, hsh, fun _ => hac⟩, by rw [hac]; norm_num, ⟨by rw [her]; exact Nat.zero_le 1, fun h => absurd her h⟩⟩
theorem inv_pos_mode {n p m t nv : Nat} {s : SpqrMState} (hinv : SpqrMInv n s) (herr0 : s.err = 0) (hp_le : p ≤ s.curEnd) (hm : m ≤ 8) (harm : 3 ≤ m → s.grpDepth = 0 ∧ (m = 3 → ValidParent s.ctx t)) : SpqrMInv n { s with pos := p, acc := 0, shift := 0, mode := m, target := t, nextVarTag := nv } := inv_of_reset hp_le hinv.pos_le.2 hinv.stk_wf hinv.grp_wf hm harm rfl rfl herr0
theorem inv_pos_idle {n p m : Nat} {s : SpqrMState} (hinv : SpqrMInv n s) (herr0 : s.err = 0) (hp_le : p ≤ s.curEnd) (hm : m ≤ 2) : SpqrMInv n { s with pos := p, acc := 0, shift := 0, mode := m } := inv_of_reset hp_le hinv.pos_le.2 hinv.stk_wf hinv.grp_wf (by dsimp only; omega) (fun h3 => by dsimp only at h3; omega) rfl rfl herr0
theorem runMsgStk_step (bs : Bytes) (ms : List (Nat × Nat)) {ctx cli pos curEnd : Nat} (fs : FlatStore) (he : curEnd ≤ bs.length) (hpos : pos < curEnd) :
    runMsgStk bs ms ctx cli pos curEnd fs = match (decodeKey (subSlice bs pos curEnd)).toOption with
      | none => none | some ((tagBV, wt), rest) => match flatFieldStep (flatCtx (ctxRank ctx) bs) bs ctx cli (curEnd - rest.length) curEnd tagBV wt fs with
        | none => none | some (p2, cli', fs') => runMsgStk bs ms ctx cli' p2 curEnd fs' := by
  cases ms <;> dsimp only [runMsgStk, flatCtx] <;> rw [flatLoopOn_step _ bs fs he hpos] <;>
    cases (decodeKey (subSlice bs pos curEnd)).toOption with | none => rfl | some pr => rcases pr with ⟨⟨_, _⟩, _⟩; dsimp only; cases flatFieldStep _ _ _ _ _ _ _ _ _ <;> rfl
theorem runWithGroups_start_eq (bs : Bytes) (s : SpqrMState) (he : s.curEnd ≤ bs.length) (hpos : s.pos < s.curEnd)
    (hgrp : s.grpDepth = s.grpStk.length ∧ s.msgDepth + s.grpDepth ≤ 100 ∧ ∀ g ∈ s.grpStk, g < 2 ^ 32) :
    runWithGroups bs s.msgDepth s.grpStk s.pos s.msgStk s.ctx s.curLinkIdx s.curEnd (storeOf s) =
      match decodeKeyFrom 0 0#64 (subSlice bs s.pos s.curEnd) with | none => none | some ((tagBV, wt), rest) => dispatchKeyM bs s (s.curEnd - rest.length) tagBV wt := by
  rw [show decodeKeyFrom 0 0#64 (subSlice bs s.pos s.curEnd) = (decodeKey (subSlice bs s.pos s.curEnd)).toOption by rw [decodeKey_toOption]; rfl]
  unfold runWithGroups dispatchKeyM; cases hgs : s.grpStk with
  | nil => exact runMsgStk_step bs s.msgStk (storeOf s) he hpos
  | cons g gs =>
    have hg_lt : g < 2 ^ 32 := hgrp.2.2 g (by simp [hgs]); have hgd_eq : s.grpDepth = (g :: gs).length := by rw [hgrp.1, hgs]
    dsimp only; rw [← hgd_eq]; set d := 100 - (s.msgDepth + s.grpDepth); rw [skipGroupLoop_unroll d (BitVec.ofNat 32 g) (subSlice bs s.pos s.curEnd)]
    cases hdk : (decodeKey (subSlice bs s.pos s.curEnd)).toOption with | none => rfl | some pr =>
      rcases pr with ⟨⟨tagBV, wt⟩, rest⟩; obtain ⟨_, hp1_le, hrest_eq, _, _⟩ := decodeKey_slice he (Nat.le_of_lt hpos) hdk; dsimp only
      by_cases hend : (wt == .endGroup) = true
      · simp only [hend, ↓reduceIte]; by_cases hteq : tagBV.toNat = g
        · have hbv : tagBV = BitVec.ofNat 32 g := BitVec.eq_of_toNat_eq (by rw [hteq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hg_lt]); simp [hbv]; omega
        · have hbv : tagBV ≠ BitVec.ofNat 32 g := fun h => hteq (by rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hg_lt]); simp [hbv, hteq]
      · simp only [hend, Bool.false_eq_true, ↓reduceIte]; set p1 := s.curEnd - rest.length; rw [hrest_eq]
        change (match match (skipField wt tagBV (subSlice bs p1 s.curEnd) d).toOption with
          | none => none | some rest' => (skipGroupLoop (skipFieldAux d) rest'.length (BitVec.ofNat 32 g) rest').toOption with
          | none => none | some r2 => runWithGroups bs s.msgDepth gs (s.curEnd - r2.length) s.msgStk s.ctx s.curLinkIdx s.curEnd (storeOf s)) = _
        cases hsf : (skipField wt tagBV (subSlice bs p1 s.curEnd) d).toOption with | none => rfl | some rest' =>
          obtain ⟨_, _, hrest'_eq⟩ := skipField_slice he hp1_le hsf; dsimp only [runWithGroups]; rw [← hgd_eq, ← hrest'_eq]
def wtOfNat : Nat → WireType | 0 => .varint | 1 => .SixtyFourBit | 2 => .lengthDelimited | 3 => .startGroup | 4 => .endGroup | _ => .ThirtyTwoBit
theorem wt_of64_val {wtN : Nat} (h : wtN ≤ 5) : WireType.ofU64? (BitVec.ofNat 64 wtN) = some (wtOfNat wtN) := by
  rcases (show wtN = 0 ∨ wtN = 1 ∨ wtN = 2 ∨ wtN = 3 ∨ wtN = 4 ∨ wtN = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
theorem wt_of64_ne {wtN : Nat} {w0 : WireType} (h5 : wtN ≤ 5) (hne : wtOfNat wtN ≠ w0) :
    ∃ wt, WireType.ofU64? (BitVec.ofNat 64 wtN) = some wt ∧ (wt == w0) = false := ⟨wtOfNat wtN, wt_of64_val h5, beq_false_of_ne hne⟩
theorem spqrSkipNonEnd_step (bs : Bytes) {p1 tag wtN : Nat} {wt : WireType} {s : SpqrMState} (hpos_lt : s.pos < p1) (hp1_le : p1 ≤ s.curEnd)
    (hinv : SpqrMInv bs.length s) (herr0 : s.err = 0) (htag_lt : tag < 2 ^ 32) (hwt_cases : wtN = 0 ∨ wtN = 1 ∨ wtN = 2 ∨ wtN = 3 ∨ wtN = 5)
    (hwt_of : WireType.ofU64? (BitVec.ofNat 64 wtN) = some wt) (hd_lt : s.msgDepth + s.grpDepth < 100) :
    StepOK bs s (spqrSkipNonEnd bs.length p1 tag wtN { s with pos := p1, acc := 0, shift := 0, mode := 0 })
      (match (skipField wt (BitVec.ofNat 32 tag) (subSlice bs p1 s.curEnd) (100 - (s.msgDepth + s.grpDepth))).toOption with
       | none => none | some rest' => runWithGroups bs s.msgDepth s.grpStk (s.curEnd - rest'.length) s.msgStk s.ctx s.curLinkIdx s.curEnd (storeOf s)) := by
  set s0 : SpqrMState := { s with pos := p1, acc := 0, shift := 0, mode := 0 }; obtain ⟨d', hd'⟩ : ∃ d', 100 - (s.msgDepth + s.grpDepth) = d' + 1 := ⟨99 - (s.msgDepth + s.grpDepth), by omega⟩
  have he_le := hinv.pos_le.2; have hfail0 : StepOK bs s (spqrMFail bs.length s0) none := stepOK_fail bs ⟨hinv.grp_wf.1, by dsimp only [s0]; omega, hinv.grp_wf.2.2⟩ (by unfold spqrMMeasure; omega)
  have hfixed : ∀ k : Nat, StepOK bs s (if s.curEnd - p1 < k then spqrMFail bs.length s0 else { s0 with pos := p1 + k })
      (match (if s.curEnd - p1 < k then none else some ((subSlice bs p1 s.curEnd).drop k)) with | none => none | some rest' => runWithGroups bs s.msgDepth s.grpStk (s.curEnd - rest'.length) s.msgStk s.ctx s.curLinkIdx s.curEnd (storeOf s)) := fun k => by
    by_cases hlt : s.curEnd - p1 < k; · simpa [hlt] using hfail0
    · simp only [hlt, ↓reduceIte]; refine ⟨by dsimp only [s0]; exact inv_pos_idle hinv herr0 (by omega) (by decide), by unfold spqrMMeasure; dsimp only [s0]; omega, ?_⟩
      simp only [evalSpqrM, s0, herr0, ne_eq, not_true_eq_false, ↓reduceIte, List.length_drop, subSlice_length he_le]; rw [show p1 + k = s.curEnd - (s.curEnd - p1 - k) by omega]; rfl
  rcases hwt_cases with rfl | rfl | rfl | rfl | rfl <;> (rw [wt_of64_val (by decide)] at hwt_of; cases hwt_of; dsimp only [spqrSkipNonEnd]; simp +decide only [↓reduceIte]; rw [hd'])
  · refine ⟨by dsimp only [s0]; exact inv_pos_idle hinv herr0 hp1_le (by decide), by unfold spqrMMeasure; dsimp only [s0]; omega, ?_⟩
    simp +decide only [evalSpqrM, s0, herr0, ne_eq, ↓reduceIte, Nat.zero_div, wtOfNat, skipField, skipFieldAux, skipFieldNonGroup, except_bind_toOption, decodeVarint]
    rcases (decodeVarintAux 10 0 0#64 (subSlice bs p1 s.curEnd)).toOption with _ | ⟨_, _⟩ <;> rfl
  · simp +decide only [wtOfNat, skipField, skipFieldAux, ↓reduceIte, skipFieldNonGroup, dropExact_toOption, subSlice_length he_le]; exact hfixed 8
  · refine ⟨by dsimp only [s0]; exact inv_pos_idle hinv herr0 hp1_le (by decide), by unfold spqrMMeasure; dsimp only [s0]; omega, ?_⟩
    simp +decide only [evalSpqrM, s0, herr0, ne_eq, ↓reduceIte, Nat.zero_div, wtOfNat, skipField, skipFieldAux, skipFieldNonGroup, except_bind_toOption]
    cases hdv : (decodeVarint (subSlice bs p1 s.curEnd)).toOption with | none => simp [decodeVarint] at hdv; simp [hdv] | some pr =>
      rcases pr with ⟨lenBV, rest0⟩; obtain ⟨_, hp2_le, _⟩ := decodeVarint_slice he_le hp1_le hdv
      rw [show (decodeVarintAux 10 0 0#64 (subSlice bs p1 s.curEnd)).toOption = some (lenBV, rest0) from hdv]
      dsimp only [Option.bind, dispatchValM]; simp +decide only [↓reduceIte, dropExact_toOption]; rw [← show rest0.length = s.curEnd - (s.curEnd - rest0.length) by omega]
      by_cases hlt : rest0.length < lenBV.toNat; · simp [hlt]
      · simp only [hlt, ↓reduceIte, List.length_drop]; rw [show s.curEnd - rest0.length + lenBV.toNat = s.curEnd - (rest0.length - lenBV.toNat) by omega]; rfl
  · refine ⟨inv_of_reset hp1_le he_le hinv.stk_wf ⟨by dsimp only [s0]; simp [hinv.grp_wf.1], by dsimp only [s0]; omega, fun g hg => by rcases List.mem_cons.mp hg with rfl | hm; exact htag_lt; exact hinv.grp_wf.2.2 g hm⟩
      (by dsimp only [s0]; decide) (fun h3 => by dsimp only [s0] at h3; omega) rfl rfl herr0, by unfold spqrMMeasure; dsimp only [s0]; omega, ?_⟩
    have hd'_eq : d' = 100 - (s.msgDepth + (tag :: s.grpStk).length) := by simp only [List.length_cons, ← hinv.grp_wf.1]; omega
    simp only [evalSpqrM, s0, herr0, ne_eq, not_true_eq_false, ↓reduceIte, runWithGroups, wtOfNat, skipField, skipFieldAux, beq_self_eq_true, ← hd'_eq]; rfl
  · simp +decide only [wtOfNat, skipField, skipFieldAux, ↓reduceIte, skipFieldNonGroup, dropExact_toOption, subSlice_length he_le]; exact hfixed 4
theorem finishKey_step (bs : Bytes) {p1 key : Nat} {s : SpqrMState} (hpos_lt : s.pos < p1) (hp1_le : p1 ≤ s.curEnd) (hkey64 : key < 2 ^ 64)
    (hinv : SpqrMInv bs.length s) (herr0 : s.err = 0) :
    let keyBV := BitVec.ofNat 64 key
    StepOK bs s (spqrFinishKey bs.length p1 key s)
      (if keyBV > 0xffffffff#64 then none else match WireType.ofU64? (keyBV &&& 0x7#64) with
        | none => none | some wt => let tagBV : BitVec 32 := (keyBV >>> 3).truncate 32; if tagBV < MIN_TAG then none else dispatchKeyM bs s p1 tagBV wt) := by
  dsimp only; set keyBV := BitVec.ofNat 64 key; have hk_nat : keyBV.toNat = key := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkey64]
  set s0 : SpqrMState := { s with pos := p1, acc := 0, shift := 0, mode := 0 }; have he_le := hinv.pos_le.2
  have hfail0 : StepOK bs s (spqrMFail bs.length s0) none := stepOK_fail bs ⟨hinv.grp_wf.1, by dsimp only [s0]; have := hinv.grp_wf.2.1; omega, hinv.grp_wf.2.2⟩ (by unfold spqrMMeasure; omega)
  unfold spqrFinishKey; dsimp only
  change StepOK bs s (if key < 8 then spqrMFail bs.length s0 else if 0 < key >>> 32 then spqrMFail bs.length s0
    else let wt := key &&& 7; let tag := key >>> 3; if 5 < wt then spqrMFail bs.length s0
      else if s0.grpDepth = 0 then spqrDispatchSchema bs.length p1 tag wt s0
      else if wt = 4 then if tag = s0.grpStk.headD 0 then { s0 with grpDepth := s0.grpDepth - 1, grpStk := s0.grpStk.tail } else spqrMFail bs.length s0
      else if s0.msgDepth + s0.grpDepth = 100 then spqrMFail bs.length s0 else spqrSkipNonEnd bs.length p1 tag wt s0) _
  have hsh32 : 0 < key >>> 32 ↔ (keyBV > 0xffffffff#64) := by simp only [gt_iff_lt, BitVec.lt_def, hk_nat, Nat.shiftRight_eq_div_pow]; change 0 < key / 4294967296 ↔ 4294967295 < key; omega
  by_cases hk8 : key < 8
  · rw [ite_eq_left hk8]; refine ⟨hfail0.1, hfail0.2.1, ?_⟩; rw [hfail0.2.2]; by_cases hgt : keyBV > 0xffffffff#64; · simp [hgt]
    · rw [ite_eq_right hgt]; cases WireType.ofU64? (keyBV &&& 0x7#64) with | none => rfl | some _ => dsimp only; rw [ite_eq_left (by simp only [MIN_TAG, BitVec.lt_def, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hk_nat, Nat.shiftRight_eq_div_pow]; change (key / 8) % 4294967296 < 1; omega)]
  · rw [ite_eq_right hk8]; by_cases hk32 : 0 < key >>> 32
    · rw [ite_eq_left hk32, ite_eq_left (hsh32.mp hk32)]; exact hfail0
    · rw [ite_eq_right hk32, ite_eq_right (mt hsh32.mpr hk32)]
      have hk_u32 : key < 2 ^ 32 := by rw [Nat.shiftRight_eq_div_pow] at hk32; omega
      set wtN := key &&& 7; set tag := key >>> 3; have htag_lt : tag < 2 ^ 32 := by dsimp only [tag]; rw [Nat.shiftRight_eq_div_pow]; omega
      have htag1 : 1 ≤ tag := by dsimp only [tag]; rw [Nat.shiftRight_eq_div_pow]; omega
      have hw8 : wtN < 8 := by dsimp only [wtN]; rw [show (7 : Nat) = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
      have hwt_bv : (keyBV &&& 0x7#64) = BitVec.ofNat 64 wtN := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_and, hk_nat, BitVec.toNat_ofNat]; change key &&& 7 = wtN % 2 ^ 64; rw [Nat.mod_eq_of_lt (by omega)])
      have htag_bv : (keyBV >>> 3).truncate 32 = BitVec.ofNat 32 tag := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hk_nat, BitVec.toNat_ofNat])
      have htag_toNat : (BitVec.ofNat 32 tag).toNat = tag := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htag_lt]
      have hmin_false : ¬ BitVec.ofNat 32 tag < MIN_TAG := by simp only [MIN_TAG, BitVec.lt_def, htag_toNat]; change ¬ tag < 1; omega
      rw [hwt_bv, htag_bv]; by_cases hwt5 : 5 < wtN
      · rw [ite_eq_left hwt5, show WireType.ofU64? (BitVec.ofNat 64 wtN) = none by rcases (show wtN = 6 ∨ wtN = 7 by omega) with h | h <;> { rw [h]; decide }]; exact hfail0
      · rw [ite_eq_right hwt5]; have hwt_le5 : wtN ≤ 5 := by omega
        obtain ⟨ctx13, _, _, hd_ctx, hml4⟩ := ctxStackWF_props (hinv.stk_wf.2 herr0)
        by_cases hgd0 : s0.grpDepth = 0
        · rw [ite_eq_left hgd0]; have hgs_nil : s.grpStk = [] := List.eq_nil_of_length_eq_zero (by rw [← hinv.grp_wf.1]; exact hgd0)
          have hdisp := spqrDispatchSchema_spec bs.length p1 tag wtN s0 ctx13; have hst_sl : (storeOf s).slots = s.slots := rfl
          have hlen_arm : ∀ (m tgt nv' : Nat) (k : Nat → Nat → Option (Nat × FlatStore)), (m = 3 ∨ m = 7 ∨ m = 8) → (m = 3 → ValidParent s.ctx tgt) →
              (∀ p2 (lenBV : BitVec 64), p1 < p2 → lenBV.toNat ≤ s.curEnd - p2 →
                dispatchValM bs { s0 with mode := m, target := tgt, nextVarTag := nv' } p2 lenBV = match k p2 lenBV.toNat with | none => none | some (cli', fs') => runMsgStk bs s.msgStk s.ctx cli' (p2 + lenBV.toNat) s.curEnd fs') →
              StepOK bs s (if wtN = 2 then { s0 with mode := m, target := tgt, nextVarTag := nv' } else spqrMFail bs.length s0)
                (match WireType.ofU64? (BitVec.ofNat 64 wtN) with | none => none | some wt => if BitVec.ofNat 32 tag < MIN_TAG then none
                  else (match flatLenStep bs p1 s.curEnd wt k with | none => none | some (p2, cli', fs') => runMsgStk bs s.msgStk s.ctx cli' p2 s.curEnd fs')) := fun m tgt nv' k hm hvp hok => by
            by_cases hwt2 : wtN = 2
            · rw [ite_eq_left hwt2, hwt2, wt_of64_val (by decide)]; simp only [hmin_false, ↓reduceIte, flatLenStep, wtOfNat, beq_self_eq_true]
              refine ⟨by dsimp only [s0]; exact inv_pos_mode hinv herr0 hp1_le (by omega) (fun _ => ⟨hgd0, hvp⟩), by unfold spqrMMeasure; dsimp only [s0]; omega, ?_⟩
              unfold evalSpqrM; rw [ite_eq_right (by dsimp only [s0]; omega), ite_eq_right (by omega : m ≠ 0)]; dsimp only [s0, Nat.zero_div, decodeVarint]
              change (match (decodeVarintAux 10 0 0#64 (subSlice bs p1 s.curEnd)).toOption with | none => none | some (valBV, rest) => dispatchValM bs { s0 with mode := m, target := tgt, nextVarTag := nv' } (s.curEnd - rest.length) valBV) = _
              cases hdv : (decodeVarintAux 10 0 0#64 (subSlice bs p1 s.curEnd)).toOption with | none => rfl | some pr =>
                rcases pr with ⟨lenBV, rest'⟩; obtain ⟨hp1_p2, _, _⟩ := decodeVarint_slice he_le hp1_le hdv; dsimp only
                by_cases hlt : s.curEnd - (s.curEnd - rest'.length) < lenBV.toNat
                · rw [ite_eq_right (by omega)]; rcases hm with rfl | rfl | rfl <;> (dsimp only [dispatchValM, s0]; simp +decide only [↓reduceIte, hlt])
                · rw [ite_eq_left ⟨hp1_p2, by omega⟩, hok _ _ hp1_p2 (by omega)]; rcases k (s.curEnd - rest'.length) lenBV.toNat with _ | ⟨_, _⟩ <;> rfl
            · rw [ite_eq_right hwt2]; obtain ⟨wt, hws, hwf⟩ := wt_of64_ne hwt_le5 (w0 := .lengthDelimited) (by rcases (show wtN = 0 ∨ wtN = 1 ∨ wtN = 3 ∨ wtN = 4 ∨ wtN = 5 by omega) with h | h | h | h | h <;> rw [h] <;> decide)
              refine ⟨hfail0.1, hfail0.2.1, ?_⟩; rw [hfail0.2.2, hws]; simp [hmin_false, flatLenStep, hwf]
          cases hsc : schemaOf s.ctx s.curLinkIdx (s.slots 81) tag with
          | skip =>
            rw [hsc] at hdisp; dsimp only at hdisp; rw [hdisp]; by_cases hwt4 : wtN = 4
            · rw [ite_eq_left hwt4, hwt4, wt_of64_val (by decide)]; simp only [hmin_false, ↓reduceIte, dispatchKeyM, hgs_nil, flatFieldStep, htag_toNat, hst_sl, hsc, wtOfNat]
              rw [show (skipField .endGroup (BitVec.ofNat 32 tag) (subSlice bs p1 s.curEnd) (ctxDepth s.ctx)).toOption = none by cases ctxDepth s.ctx <;> simp [skipField, skipFieldAux, skipFieldNonGroup, Except.toOption]]; exact hfail0
            · rw [ite_eq_right hwt4, ite_eq_right (by dsimp only [s0]; rw [hinv.stk_wf.1, show s.grpDepth = 0 from hgd0]; omega)]
              obtain ⟨hinv', hmeas', heval'⟩ := spqrSkipNonEnd_step bs hpos_lt hp1_le hinv herr0 htag_lt (by omega) (wt_of64_val hwt_le5) (by rw [hinv.stk_wf.1, show s.grpDepth = 0 from hgd0]; omega)
              refine ⟨hinv', hmeas', ?_⟩; rw [wt_of64_val hwt_le5]; dsimp only; rw [ite_eq_right hmin_false]; simp only [dispatchKeyM, hgs_nil, flatFieldStep, htag_toNat, hst_sl, hsc]
              rw [heval', show 100 - (s.msgDepth + s.grpDepth) = ctxDepth s.ctx by rw [show s.grpDepth = 0 from hgd0, Nat.add_zero, hinv.stk_wf.1, hd_ctx]]
              cases hsf : (skipField (wtOfNat wtN) (BitVec.ofNat 32 tag) (subSlice bs p1 s.curEnd) (ctxDepth s.ctx)).toOption with
              | none => rfl | some rest' => obtain ⟨hp1_p2, _, _⟩ := skipField_slice he_le hp1_le hsf; simp [hp1_p2, hgs_nil, runWithGroups]
          | scalar mode tgt =>
            rw [hsc] at hdisp; obtain ⟨hm_b, hdisp_eq⟩ := hdisp; rw [hdisp_eq]; by_cases hwt0 : wtN = 0
            · rw [ite_eq_left hwt0, hwt0, wt_of64_val (by decide)]; simp only [hmin_false, ↓reduceIte, dispatchKeyM, hgs_nil, flatFieldStep, htag_toNat, hst_sl, hsc, wtOfNat, beq_self_eq_true]
              refine ⟨by dsimp only [s0]; exact inv_pos_mode hinv herr0 hp1_le (by omega) (fun _ => ⟨hgd0, by omega⟩), by unfold spqrMMeasure; dsimp only [s0]; omega, ?_⟩
              simp +decide only [evalSpqrM, s0, herr0, ne_eq, ↓reduceIte, show mode ≠ 0 by omega, Nat.zero_div, decodeVarint]
              cases hdv : (decodeVarintAux 10 0 0#64 (subSlice bs p1 s.curEnd)).toOption with | none => rfl | some pr =>
                rcases pr with ⟨valBV, rest'⟩; obtain ⟨hp1_p2, _, _⟩ := decodeVarint_slice he_le hp1_le hdv; dsimp only [dispatchValM, s0, storeOf]; rw [ite_eq_right (by omega), ite_eq_left hm_b, ite_eq_left hp1_p2]
            · rw [ite_eq_right hwt0]; obtain ⟨wt, hws, hwf⟩ := wt_of64_ne hwt_le5 (w0 := .varint) (by rcases (show wtN = 1 ∨ wtN = 2 ∨ wtN = 3 ∨ wtN = 4 ∨ wtN = 5 by omega) with h | h | h | h | h <;> rw [h] <;> decide)
              refine ⟨hfail0.1, hfail0.2.1, ?_⟩; rw [hfail0.2.2, hws]; simp [hmin_false, dispatchKeyM, hgs_nil, flatFieldStep, htag_toNat, hst_sl, hsc, hwf]
          | bytes tgt =>
            rw [hsc] at hdisp; rw [hdisp]; simpa only [dispatchKeyM, hgs_nil, flatFieldStep, htag_toNat, hst_sl, hsc] using hlen_arm 7 tgt s0.nextVarTag (fun p2 val => some (s.curLinkIdx, applyBytesStore tgt p2 val (storeOf s))) (by decide) (by omega) fun p2 lenBV _ hle => by dsimp only [dispatchValM, s0, storeOf]; simp +decide only [↓reduceIte, show ¬ s.curEnd - p2 < lenBV.toNat by omega]
          | repBytes tgt =>
            rw [hsc] at hdisp; rw [hdisp]; simpa only [dispatchKeyM, hgs_nil, flatFieldStep, htag_toNat, hst_sl, hsc] using hlen_arm 8 tgt s0.nextVarTag (fun p2 val => some (s.curLinkIdx, applyRepBytesStore tgt p2 val (storeOf s))) (by decide) (by omega) fun p2 lenBV _ hle => by dsimp only [dispatchValM, s0, storeOf]; simp +decide only [↓reduceIte, show ¬ s.curEnd - p2 < lenBV.toNat by omega]
          | subMsg nextCtx nv =>
            rw [hsc] at hdisp; obtain ⟨nv', hnv7, hvp, hdisp_eq⟩ := hdisp; rw [hdisp_eq]; have hrk_sub := (validParent_rank hvp).1
            simpa only [dispatchKeyM, hgs_nil, flatFieldStep, htag_toNat, hst_sl, hsc] using hlen_arm 3 nextCtx nv' (fun p2 val => let (cli1, fs1) := enterSubStore nextCtx nv s.curLinkIdx (storeOf s); flatCtx (ctxRank s.ctx) bs nextCtx cli1 p2 (p2 + val) fs1) (by decide) (fun _ => hvp) fun p2 lenBV _ hle => by dsimp only [dispatchValM, s0, storeOf]; simp +decide only [↓reduceIte, show ¬ s.curEnd - p2 < lenBV.toNat by omega]; rw [enterSubStore_nv_irrel hnv7]; dsimp only [runMsgStk]; rw [hrk_sub]
        · rw [ite_eq_right hgd0]
          obtain ⟨g, gs, hgs⟩ : ∃ g gs, s.grpStk = g :: gs := by cases hst : s.grpStk with | nil => exact absurd (by simpa [hst] using hinv.grp_wf.1) hgd0 | cons g gs => exact ⟨g, gs, rfl⟩
          by_cases hwt4 : wtN = 4
          · rw [ite_eq_left hwt4, hwt4, wt_of64_val (by decide)]; dsimp only [s0] at hfail0; rw [hgs] at hfail0
            simp only [hmin_false, ↓reduceIte, dispatchKeyM, s0, hgs, List.headD_cons, List.tail_cons, wtOfNat, beq_self_eq_true, htag_toNat]
            by_cases htg : tag = g
            · rw [ite_eq_left htg, ite_eq_left htg]; have hlen_gs : s.grpDepth = gs.length + 1 := by have h1 := hinv.grp_wf.1; rw [hgs, List.length_cons] at h1; exact h1
              exact ⟨inv_of_reset hp1_le he_le hinv.stk_wf ⟨by dsimp only; omega, by dsimp only; have := hinv.grp_wf.2.1; omega, fun x hx => hinv.grp_wf.2.2 x (by dsimp only at hx; simp [hgs, hx])⟩ (by dsimp only; decide) (fun h3 => by dsimp only at h3; omega) rfl rfl herr0,
                by unfold spqrMMeasure; dsimp only; omega, by simp [evalSpqrM, herr0, storeOf]⟩
            · rw [ite_eq_right htg, ite_eq_right htg]; exact hfail0
          · rw [ite_eq_right hwt4]; have hwt_n4 : wtN = 0 ∨ wtN = 1 ∨ wtN = 2 ∨ wtN = 3 ∨ wtN = 5 := by omega
            obtain ⟨wt, hws, hend_f⟩ := wt_of64_ne hwt_le5 (w0 := .endGroup) (by rcases hwt_n4 with h | h | h | h | h <;> rw [h] <;> decide)
            by_cases hd100 : s0.msgDepth + s0.grpDepth = 100
            · rw [ite_eq_left hd100]; refine ⟨hfail0.1, hfail0.2.1, ?_⟩; rw [hfail0.2.2, hws]; dsimp only; rw [ite_eq_right hmin_false]
              simp [dispatchKeyM, hgs, hend_f, show 100 - (s.msgDepth + s.grpDepth) = 0 by dsimp only [s0] at hd100; omega, skipField, skipFieldAux, Except.toOption]
            · rw [ite_eq_right hd100]; obtain ⟨hinv', hmeas', heval'⟩ := spqrSkipNonEnd_step bs hpos_lt hp1_le hinv herr0 htag_lt hwt_n4 hws (by dsimp only [s0] at hd100; have := hinv.grp_wf.2.1; omega)
              refine ⟨hinv', hmeas', ?_⟩; rw [hws]; dsimp only; rw [ite_eq_right hmin_false]; simp only [dispatchKeyM, hgs, hend_f, Bool.false_eq_true, ↓reduceIte]; rw [← hgs]; exact heval'
theorem finishVal_step (bs : Bytes) {p1 val : Nat} {s : SpqrMState} (hpos_lt : s.pos < p1) (hp1_le : p1 ≤ s.curEnd) (hval64 : val < 2 ^ 64)
    (hinv : SpqrMInv bs.length s) (herr0 : s.err = 0) (hm_ne0 : s.mode ≠ 0) : StepOK bs s (spqrFinishVal bs.length p1 val s) (dispatchValM bs s p1 (BitVec.ofNat 64 val)) := by
  have hv_nat : (BitVec.ofNat 64 val).toNat = val := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hval64]
  have he_le := hinv.pos_le.2; set s0 : SpqrMState := { s with pos := p1, acc := 0, shift := 0, mode := 0 }
  have hfail0 : StepOK bs s (spqrMFail bs.length s0) none := stepOK_fail bs ⟨hinv.grp_wf.1, by dsimp only [s0]; have := hinv.grp_wf.2.1; omega, hinv.grp_wf.2.2⟩ (by unfold spqrMMeasure; omega)
  have inv_upd : ∀ {p : Nat} {sl : Nat → Nat} {ep epy dp : List SliceRef}, p ≤ s.curEnd → SpqrMInv bs.length { s0 with pos := p, slots := sl, encPtsRev := ep, encPolysRev := epy, decPtsRev := dp } :=
    fun hp => inv_of_reset hp he_le hinv.stk_wf hinv.grp_wf (by dsimp only [s0]; decide) (fun h3 => by dsimp only [s0] at h3; omega) rfl rfl herr0
  unfold spqrFinishVal dispatchValM; rw [hv_nat]; by_cases hm1 : s.mode = 1
  · simp only [hm1, ↓reduceIte]; exact ⟨inv_pos_idle hinv herr0 hp1_le (by decide), by unfold spqrMMeasure; dsimp only [s0]; omega, by simp [evalSpqrM, herr0, storeOf]⟩
  · rw [ite_eq_right hm1, ite_eq_right hm1]; by_cases hm456 : s.mode = 4 ∨ s.mode = 5 ∨ s.mode = 6
    · obtain ⟨hgd0, _⟩ := hinv.mode_wf.2 herr0 (by omega); have hgs_nil : s.grpStk = [] := List.eq_nil_of_length_eq_zero (by rw [← hinv.grp_wf.1]; exact hgd0)
      rcases hm456 with hm | hm | hm <;> (simp +decide only [hm, true_or, or_true, ↓reduceIte]; exact ⟨inv_upd hp1_le, by unfold spqrMMeasure; dsimp only [s0]; omega, by simp +decide only [evalSpqrM, herr0, ne_eq, ↓reduceIte, hgs_nil, runWithGroups, applyScalarStore, storeOf]⟩)
    · rw [ite_eq_right hm456]; simp only [show s.mode ≠ 4 by omega, show s.mode ≠ 5 by omega, show s.mode ≠ 6 by omega, ↓reduceIte]
      by_cases hlt : s.curEnd - p1 < val; · simpa [hlt] using hfail0
      · simp only [hlt, ↓reduceIte]; by_cases hm2 : s.mode = 2
        · simp only [hm2, ↓reduceIte]; exact ⟨inv_pos_idle hinv herr0 (by omega) (by decide), by unfold spqrMMeasure; dsimp only [s0]; omega, by simp [evalSpqrM, herr0, storeOf]⟩
        · rw [ite_eq_right hm2, ite_eq_right hm2]; obtain ⟨hgd0, hvp⟩ := hinv.mode_wf.2 herr0 (by have := hinv.mode_wf.1; omega)
          have hgs_nil : s.grpStk = [] := List.eq_nil_of_length_eq_zero (by rw [← hinv.grp_wf.1]; exact hgd0)
          by_cases hm3 : s.mode = 3
          · rw [ite_eq_left hm3, ite_eq_left hm3]; obtain ⟨hp_e, hce_e, hctx_e, hmd_e, hms_e, hgd_e, hgs_e, hmo_e, hsh_e, hac_e, her_e, hcli_e, hst_e⟩ := spqrEnterSub_parts p1 val s0
            have hml4 := (ctxStackWF_props (hinv.stk_wf.2 herr0)).2.2.2.2
            refine ⟨inv_of_reset (by rw [hp_e, hce_e]; omega) (by rw [hce_e]; omega)
              ⟨by rw [hmd_e, hms_e, List.length_cons]; dsimp only [s0]; rw [hinv.stk_wf.1], fun _ => by rw [hctx_e, hce_e, hms_e]; exact ⟨hvp hm3, by dsimp only [s0]; omega, hinv.stk_wf.2 herr0⟩⟩
              ⟨by rw [hgd_e, hgs_e]; exact hinv.grp_wf.1, by rw [hmd_e, hgd_e]; dsimp only [s0]; rw [hgd0, hinv.stk_wf.1]; omega, by rw [hgs_e]; exact hinv.grp_wf.2.2⟩
              (by rw [hmo_e]; dsimp only [s0]; decide) (fun h3 => by rw [hmo_e] at h3; dsimp only [s0] at h3; omega) hsh_e hac_e (by rw [her_e]; exact herr0),
              by unfold spqrMMeasure; rw [hp_e, hmd_e]; dsimp only [s0]; omega, ?_⟩
            unfold evalSpqrM; rw [her_e, hmo_e, hsh_e, hgs_e, hms_e, hctx_e, hcli_e, hp_e, hce_e, hst_e]; dsimp only [s0, storeOf]; simp only [herr0, ne_eq, not_true_eq_false, ↓reduceIte, hgs_nil, runWithGroups]; rfl
          · rw [ite_eq_right hm3, ite_eq_right hm3]; by_cases hm7 : s.mode = 7
            · rw [ite_eq_left hm7, ite_eq_left hm7]; exact ⟨inv_upd (by omega), by unfold spqrMMeasure; dsimp only [s0]; omega, by simp [evalSpqrM, herr0, hgs_nil, runWithGroups, applyBytesStore, storeOf]⟩
            · rw [ite_eq_right hm7, ite_eq_right hm7]; dsimp only [s0, applyRepBytesStore]; split_ifs <;> exact ⟨inv_upd (by omega), by unfold spqrMMeasure; dsimp only [s0]; omega, by simp [evalSpqrM, herr0, hgs_nil, runWithGroups, storeOf]⟩
theorem evalSpqrM_at_end_bad (bs : Bytes) {s : SpqrMState} (hinv : SpqrMInv bs.length s) (hend : s.pos = s.curEnd)
    (hbad : s.err ≠ 0 ∨ s.shift ≠ 0 ∨ s.mode ≠ 0 ∨ s.grpDepth ≠ 0) : evalSpqrM bs s = none := by
  unfold evalSpqrM; by_cases herr : s.err ≠ 0; · simp [herr]
  · simp only [herr, ↓reduceIte]; have hnil := subSlice_nil bs (by omega : s.curEnd ≤ s.pos)
    obtain ⟨vi, hvi9, _, _⟩ := hinv.shf_wf; obtain ⟨f, hf⟩ : ∃ f, 10 - s.shift / 7 = f + 1 := ⟨9 - s.shift / 7, by omega⟩
    by_cases hm0 : s.mode = 0
    · rw [ite_eq_left hm0]; by_cases hs0 : s.shift = 0
      · rw [ite_eq_left hs0]; have hgd : s.grpDepth ≠ 0 := by rcases hbad with h | h | h | h <;> omega
        cases hgs : s.grpStk with | nil => exact absurd (by simpa [hgs] using hinv.grp_wf.1) hgd | cons _ _ => dsimp only [runWithGroups]; rw [hnil]; simp [skipGroupLoop, Except.toOption]
      · rw [ite_eq_right hs0, hnil]; unfold decodeKeyFrom; rw [hf]; simp [decodeVarintAux, Except.toOption]
    · rw [ite_eq_right hm0, hnil, hf]; simp [decodeVarintAux, Except.toOption]
theorem spqrMStep_preserves (bs : Bytes) {s : SpqrMState} (hinv : SpqrMInv bs.length s) (hact : s.pos < s.curEnd ∨ 0 < s.msgDepth) :
    StepOK bs s (spqrMStep bs bs.length s) (evalSpqrM bs s) := by
  have herr0 : s.err = 0 := by by_contra hne; obtain ⟨hp, hce, hmd, _⟩ := hinv.err_wf.2 hne; omega
  have he_le := hinv.pos_le.2; have hfail_cur : StepOK bs s (spqrMFail bs.length s) none := stepOK_fail bs ⟨hinv.grp_wf.1, by have := hinv.grp_wf.2.1; omega, hinv.grp_wf.2.2⟩ (by unfold spqrMMeasure; omega)
  by_cases hpos : s.pos < s.curEnd
  · obtain ⟨vi, hvi9, hsh_vi, hvi0_acc⟩ := hinv.shf_wf; have hdiv7 : s.shift / 7 = vi := by rw [hsh_vi]; omega
    set b8 := bs.getD s.pos 0#8; set p1 := s.pos + 1; set tl := subSlice bs p1 s.curEnd; have hslice_cons : subSlice bs s.pos s.curEnd = b8 :: tl := subSlice_cons he_le hpos
    have hp1_le : p1 ≤ s.curEnd := (by omega); have htl_len : s.curEnd - tl.length = p1 := by rw [subSlice_length he_le]; omega
    set rhs := if s.mode = 0 then match decodeKeyFrom vi (BitVec.ofNat 64 s.acc) (b8 :: tl) with | none => none | some ((tagBV, wt), rest) => dispatchKeyM bs s (s.curEnd - rest.length) tagBV wt
      else match (decodeVarintAux (10 - vi) vi (BitVec.ofNat 64 s.acc) (b8 :: tl)).toOption with | none => none | some (valBV, rest) => dispatchValM bs s (s.curEnd - rest.length) valBV
    have heval_rhs : evalSpqrM bs s = rhs := by
      unfold evalSpqrM; simp only [herr0, ne_eq, not_true_eq_false, ↓reduceIte, hdiv7, rhs]; by_cases hm0 : s.mode = 0
      · rw [ite_eq_left hm0, ite_eq_left hm0]; by_cases hs0 : s.shift = 0
        · rw [ite_eq_left hs0]; obtain rfl : vi = 0 := (by omega); rw [hvi0_acc rfl, ← hslice_cons]; exact runWithGroups_start_eq bs s he_le hpos hinv.grp_wf
        · rw [ite_eq_right hs0, hslice_cons]
      · rw [ite_eq_right hm0, ite_eq_right hm0, hslice_cons]
    rw [heval_rhs]; unfold spqrMStep; rw [ite_eq_left hpos]
    have hfin : ∀ val : Nat, val < 2 ^ 64 → (decodeVarintAux (10 - vi) vi (BitVec.ofNat 64 s.acc) (b8 :: tl)).toOption = some (BitVec.ofNat 64 val, tl) →
        StepOK bs s (if s.mode = 0 then spqrFinishKey bs.length p1 val s else spqrFinishVal bs.length p1 val s) rhs := fun val hval hdv => by
      dsimp only [rhs]; by_cases hm0 : s.mode = 0
      · rw [ite_eq_left hm0, ite_eq_left hm0]; unfold decodeKeyFrom; rw [hdv]; dsimp only
        obtain ⟨h1, h2, h3⟩ := finishKey_step bs (p1 := p1) (key := val) (by omega) hp1_le hval hinv herr0
        refine ⟨h1, h2, ?_⟩; rw [h3]; by_cases hgt : BitVec.ofNat 64 val > 0xffffffff#64; · rw [ite_eq_left hgt, ite_eq_left hgt]
        · rw [ite_eq_right hgt, ite_eq_right hgt]; cases WireType.ofU64? (BitVec.ofNat 64 val &&& 0x7#64) with | none => rfl | some _ => dsimp only; split_ifs <;> simp [htl_len]
      · rw [ite_eq_right hm0, ite_eq_right hm0, hdv]; dsimp only; rw [htl_len]; exact finishVal_step bs (by omega) hp1_le hval hinv herr0 hm0
    have hdv_step := decodeVarintAux_step hvi9 hinv.acc_lt b8 tl; dsimp only; by_cases hb128 : b8.toNat < 128
    · rw [ite_eq_left hb128]; rw [ite_eq_left hb128] at hdv_step; by_cases hs0 : s.shift = 0
      · rw [ite_eq_left hs0]; obtain rfl : vi = 0 := by omega
        rw [ite_eq_right (by omega : ¬ (0 = 9 ∧ 1 < b8.toNat)), show s.acc ||| (b8.toNat <<< (0 * 7)) = b8.toNat by rw [hvi0_acc rfl]; simp] at hdv_step; exact hfin b8.toNat (by omega) hdv_step
      · rw [ite_eq_right hs0]; by_cases hs63b : s.shift = 63 ∧ 1 < b8.toNat
        · rw [ite_eq_left hs63b]; rw [ite_eq_left (⟨by omega, hs63b.2⟩ : vi = 9 ∧ 1 < b8.toNat)] at hdv_step; exact ⟨hfail_cur.1, hfail_cur.2.1, by rw [hfail_cur.2.2]; dsimp only [rhs]; split_ifs <;> simp [decodeKeyFrom, hdv_step]⟩
        · rw [ite_eq_right hs63b]; rw [ite_eq_right (by omega : ¬ (vi = 9 ∧ 1 < b8.toNat)), ← hsh_vi] at hdv_step
          have hval_lt : s.acc ||| (b8.toNat <<< s.shift) < 2 ^ 64 := by
            rw [hsh_vi]; by_cases h9 : vi = 9; · subst h9; exact (bv64_or_tenth hinv.acc_lt (by omega)).2
            · have := (bv64_or_chunk (vi := vi) (b := b8.toNat) hinv.acc_lt (by omega)).2
              rwa [show b8.toNat &&& 127 = b8.toNat by rw [show (127 : Nat) = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hb128]] at this
          exact hfin _ hval_lt hdv_step
    · rw [ite_eq_right hb128]; rw [ite_eq_right hb128] at hdv_step; by_cases hs63 : s.shift = 63
      · rw [ite_eq_left hs63]; rw [ite_eq_left (by omega : vi = 9)] at hdv_step; exact ⟨hfail_cur.1, hfail_cur.2.1, by rw [hfail_cur.2.2]; dsimp only [rhs]; split_ifs <;> simp [decodeKeyFrom, hdv_step]⟩
      · rw [ite_eq_right hs63]; rw [ite_eq_right (by omega : vi ≠ 9)] at hdv_step
        have hor_lt := (bv64_or_chunk (vi := vi) (b := b8.toNat) hinv.acc_lt (by omega)).2; rw [← hsh_vi] at hor_lt hdv_step
        refine ⟨⟨⟨hp1_le, he_le⟩, hinv.stk_wf, hinv.grp_wf, hinv.mode_wf, ⟨vi + 1, by omega, by dsimp only; omega, fun h => by omega⟩, hor_lt, ⟨hinv.err_wf.1, fun h => absurd herr0 h⟩⟩, by unfold spqrMMeasure; dsimp only; omega, ?_⟩
        unfold evalSpqrM; simp only [herr0, ne_eq, not_true_eq_false, ↓reduceIte, show s.shift + 7 ≠ 0 by omega, show (s.shift + 7) / 7 = vi + 1 by omega, rhs]
        by_cases hm0 : s.mode = 0; · rw [ite_eq_left hm0, ite_eq_left hm0]; unfold decodeKeyFrom; rw [hdv_step]; rfl
        · rw [ite_eq_right hm0, ite_eq_right hm0, hdv_step]; rfl
  · have hend : s.pos = s.curEnd := by have := hinv.pos_le.1; omega
    have hmd_pos : 0 < s.msgDepth := by rcases hact with h | h; exact absurd h hpos; exact h
    unfold spqrMStep; rw [ite_eq_right hpos]; by_cases hclean : s.shift = 0 ∧ s.mode = 0 ∧ s.grpDepth = 0
    · rw [ite_eq_left hclean]; obtain ⟨hs0, hm0, hgd0⟩ := hclean; have hgs_nil : s.grpStk = [] := List.eq_nil_of_length_eq_zero (by rw [← hinv.grp_wf.1]; exact hgd0)
      obtain ⟨⟨pCtx, pEnd⟩, ms, hms⟩ : ∃ pf ms, s.msgStk = pf :: ms := by cases hst : s.msgStk with | nil => have := hinv.stk_wf.1; simp [hst] at this; omega | cons pf ms => exact ⟨pf, ms, rfl⟩
      have hstk_wf := hinv.stk_wf.2 herr0; rw [hms] at hstk_wf; obtain ⟨_, hce_pe, hwf_ms⟩ := hstk_wf; have hpe_top : pEnd ≤ bs.length := (ctxStackWF_props hwf_ms).2.1
      dsimp only; simp only [hms, List.headD_cons, List.tail_cons, ite_eq_left hpe_top]; have hlen_ms : s.msgDepth = ms.length + 1 := by have h1 := hinv.stk_wf.1; rw [hms, List.length_cons] at h1; exact h1
      refine ⟨⟨⟨by dsimp only; omega, hpe_top⟩, ⟨by dsimp only; omega, fun _ => hwf_ms⟩, ⟨hinv.grp_wf.1, by have := hinv.grp_wf.2.1; dsimp only; omega, hinv.grp_wf.2.2⟩,
        ⟨by dsimp only; rw [hm0]; decide, fun _ h3 => by dsimp only at h3; rw [hm0] at h3; omega⟩, hinv.shf_wf, hinv.acc_lt, ⟨hinv.err_wf.1, fun h => absurd herr0 h⟩⟩, by unfold spqrMMeasure; dsimp only; omega, ?_⟩
      simp only [evalSpqrM, herr0, ne_eq, not_true_eq_false, ↓reduceIte, hm0, hs0, hgs_nil, runWithGroups, hms, runMsgStk, hend, flatCtx, flatLoopOn_done _ _ _ _ _ _ _ (Nat.lt_irrefl _)]; rfl
    · rw [ite_eq_right hclean]; exact ⟨hfail_cur.1, hfail_cur.2.1, by rw [hfail_cur.2.2, evalSpqrM_at_end_bad bs hinv hend (by omega)]⟩
theorem spqrMRunAux_spec (bs : Bytes) : ∀ (fuel : Nat) (s : SpqrMState), SpqrMInv bs.length s → spqrMMeasure bs.length s ≤ fuel →
    let sf := spqrMRunAux bs bs.length fuel s; SpqrMInv bs.length sf ∧ sf.pos = sf.curEnd ∧ sf.msgDepth = 0 ∧ evalSpqrM bs sf = evalSpqrM bs s
  | 0, s, hinv, hmeas => by dsimp only [spqrMRunAux]; have := hinv.pos_le; unfold spqrMMeasure at hmeas; exact ⟨hinv, by omega, by omega, rfl⟩
  | fuel + 1, s, hinv, hmeas => by
    dsimp only [spqrMRunAux]; by_cases hact : s.pos < s.curEnd ∨ 0 < s.msgDepth
    · rw [ite_eq_left hact]; obtain ⟨hinv1, hlt1, heval1⟩ := spqrMStep_preserves bs hinv hact
      obtain ⟨hinv2, hend2, hmd2, heval2⟩ := spqrMRunAux_spec bs fuel _ hinv1 (by omega); exact ⟨hinv2, hend2, hmd2, heval2.trans heval1⟩
    · rw [ite_eq_right hact]; exact ⟨hinv, by have := hinv.pos_le.1; omega, by omega, rfl⟩
theorem spqrMDecode_eq_flatCtx (bs : Bytes) : spqrMDecode bs = ((flatCtx 5 bs 0 0 0 bs.length {}).map Prod.snd).map FlatStore.toFlat := by
  have hinv0 : SpqrMInv bs.length (spqrMInit bs.length) := ⟨⟨Nat.zero_le _, le_rfl⟩, ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩, ⟨rfl, Nat.zero_le 100, fun _ h => by simp [spqrMInit] at h⟩,
    ⟨Nat.zero_le 8, fun _ h3 => by dsimp only [spqrMInit] at h3; omega⟩, ⟨0, by decide, rfl, fun _ => rfl⟩, by dsimp only [spqrMInit]; norm_num, ⟨Nat.zero_le 1, fun h => absurd rfl h⟩⟩
  obtain ⟨hinv, hend, hmd0, heval⟩ := spqrMRunAux_spec bs (6 * bs.length) (spqrMInit bs.length) hinv0 (by simp [spqrMMeasure, spqrMInit])
  set sf := spqrMRunAux bs bs.length (6 * bs.length) (spqrMInit bs.length); change evalSpqrM bs sf = (flatCtx 5 bs 0 0 0 bs.length {}).map Prod.snd at heval
  have hms_nil : sf.msgStk = [] := List.eq_nil_of_length_eq_zero (by rw [← hinv.stk_wf.1]; exact hmd0)
  change (if sf.err = 0 ∧ sf.shift = 0 ∧ sf.mode = 0 ∧ sf.grpDepth = 0 ∧ sf.msgDepth = 0 ∧ sf.pos = bs.length then some (storeOf sf).toFlat else none) = _
  by_cases hok : sf.err = 0 ∧ sf.shift = 0 ∧ sf.mode = 0 ∧ sf.grpDepth = 0
  · obtain ⟨herr0, hs0, hm0, hgd0⟩ := hok; have hstk0 := hinv.stk_wf.2 herr0; rw [hms_nil] at hstk0; obtain ⟨hctx0, hce_n⟩ := hstk0
    have hpos_n : sf.pos = bs.length := (by omega); rw [ite_eq_left ⟨herr0, hs0, hm0, hgd0, hmd0, hpos_n⟩]
    have hgs_nil : sf.grpStk = [] := List.eq_nil_of_length_eq_zero (by rw [← hinv.grp_wf.1]; exact hgd0)
    have hsf : evalSpqrM bs sf = some (storeOf sf) := by simp [evalSpqrM, herr0, hm0, hs0, hgs_nil, runWithGroups, hms_nil, runMsgStk, hctx0, hpos_n, hce_n, flatCtx, flatLoopOn_done _ _ _ _ _ _ _ (Nat.lt_irrefl _)]
    rw [hsf] at heval; rw [← heval]; rfl
  · rw [ite_eq_right fun h => hok ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩]; rw [evalSpqrM_at_end_bad bs hinv hend (by omega)] at heval; rw [← heval]; rfl

/-! ### 3.1 Slot-Indexed Store Validity on `flatCtx` (`flatCtx_valid`) -/

def listCost (fs : FlatStore) : Nat :=
  (fs.encPtsRev.length + fs.encPolysRev.length + fs.decPtsRev.length) +
    ((fs.encPtsRev.map SliceRef.len).sum +
      (fs.encPolysRev.map SliceRef.len).sum +
      (fs.decPtsRev.map SliceRef.len).sum)

def slotCapConst : Nat → Option Nat
  | 1 | 6 | 10 | 16 | 20 | 26 | 32 | 38 | 44 | 50 | 56 | 62 | 80 | 84 | 103 => some 1
  | 4 | 5 | 7 | 8 | 11 | 17 | 18 | 21 | 27 | 33 | 39 | 45 | 51 | 57 | 63 | 96 | 100 | 101 =>
    some (2 ^ 32 - 1)
  | 12 | 15 | 83 => some (2 ^ 64 - 1)
  | 19 => some 4
  | 81 => some 11
  | _ => none

def slotCap (vt k : Nat) : Option Nat :=
  if k = 82 then some (if vt = 0 then 0 else 1)
  else if k = 95 then some (if vt = 0 ∨ v1EncTag vt = 0 then 0 else 1)
  else if k = 99 then some (if vt = 0 ∨ v1DecTag vt = 0 then 0 else 1)
  else if k = 90 then if v1MaxBytesTag vt < 3 then some 0 else none
  else if k = 92 then if v1MaxBytesTag vt < 4 then some 0 else none
  else if k = 94 then if v1MaxBytesTag vt < 5 then some 0 else none
  else slotCapConst k

def slotCapIndep (k : Nat) : Bool :=
  k != 82 && k != 90 && k != 92 && k != 94 && k != 95 && k != 99

def isSliceBase : Nat → Bool
  | 2 | 13 | 22 | 24 | 28 | 30 | 34 | 36 | 40 | 42 | 46 | 48
  | 52 | 54 | 58 | 60 | 64 | 66 | 85 | 87 | 89 | 91 | 93 => true
  | _ => false

def scalarCap (m : Nat) : Nat :=
  if m = 4 then 2 ^ 32 - 1 else if m = 5 then 2 ^ 64 - 1 else 1

def okScalar (m t : Nat) : Bool :=
  t != 81 && slotCapIndep t && !isSliceBase t && (t == 0 || !isSliceBase (t - 1)) &&
    (slotCapConst t).all (decide <| scalarCap m ≤ ·)

def okBytes (t : Nat) : Bool :=
  t != 81 && t + 1 != 81 && slotCapIndep t && (slotCapConst t).isNone &&
    !isSliceBase (t + 1) && (t == 0 || !isSliceBase (t - 1)) &&
    (t + 1 == 90 || t + 1 == 92 || t + 1 == 94 ||
      (slotCapIndep (t + 1) && (slotCapConst (t + 1)).isNone))

def okFlag (t : Nat) : Bool :=
  t != 81 && t != 90 && t != 92 && t != 94 &&
    !isSliceBase t && (t == 0 || !isSliceBase (t - 1)) &&
    (slotCapConst t).all (decide <| 1 ≤ ·)

abbrev slotOK (vt k v : Nat) : Prop := ∀ c, slotCap vt k = some c → v ≤ c

def SpqrStoreWF (n : Nat) (fs : FlatStore) : Prop :=
  (∀ k, slotOK (fs.slots 81) k (fs.slots k)) ∧
  (∀ s, isSliceBase s = true → fs.slots s + fs.slots (s + 1) ≤ n) ∧
  (∀ r ∈ fs.encPtsRev, r.Valid n) ∧
  (∀ r ∈ fs.encPolysRev, r.Valid n) ∧
  (∀ r ∈ fs.decPtsRev, r.Valid n)

private theorem slotCap_of_indep {vt k : Nat} (h : slotCapIndep k = true) :
    slotCap vt k = slotCapConst k := by
  simp only [slotCapIndep, Bool.and_eq_true, bne_iff_ne] at h
  unfold slotCap; split_ifs <;> first | rfl | omega

private theorem storeWF_init (n : Nat) : SpqrStoreWF n {} :=
  ⟨fun _ _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _,
   (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩

private theorem storeWF_setSlot {n t v : Nat} {fs : FlatStore} (hwf : SpqrStoreWF n fs)
    (ht81 : t ≠ 81) (hns : isSliceBase t = false ∧ (t = 0 ∨ isSliceBase (t - 1) = false))
    (hb : slotOK (fs.slots 81) t v) : SpqrStoreWF n { fs with slots := setSlot fs.slots t v } := by
  have h81 : setSlot fs.slots t v 81 = fs.slots 81 := by rw [setSlot_apply, ite_eq_right ht81.symm]
  refine ⟨fun k => ?_, fun s hs => ?_, hwf.2.2⟩
  · dsimp only; rw [h81, setSlot_apply]; split_ifs with h
    · exact h ▸ hb
    · exact hwf.1 k
  · dsimp only
    rw [setSlot_apply, setSlot_apply,
      ite_eq_right (fun h => by subst h; simp [hs] at hns),
      ite_eq_right (fun h => by subst h; simp [hs] at hns)]
    exact hwf.2.1 s hs

private theorem storeWF_clearRange {n lo cnt : Nat} {fs : FlatStore} (hwf : SpqrStoreWF n fs)
    (h81 : ¬ (lo ≤ 81 ∧ 81 < lo + cnt)) :
    SpqrStoreWF n { fs with slots := clearRange fs.slots lo cnt } := by
  have he81 : clearRange fs.slots lo cnt 81 = fs.slots 81 := ite_eq_right h81
  refine ⟨fun k => ?_, fun s hs => ?_, hwf.2.2⟩
  · dsimp only; rw [he81]; dsimp only [clearRange]; split_ifs
    · exact fun _ _ => Nat.zero_le _
    · exact hwf.1 k
  · have := hwf.2.1 s hs; dsimp only [clearRange]; split_ifs <;> omega

private theorem storeWF_reset_v1 {n nv : Nat} {fs : FlatStore} (hwf : SpqrStoreWF n fs)
    (hnv11 : nv ≤ 11) :
    SpqrStoreWF n
      { slots := setSlot (clearRange fs.slots 82 22) 81 nv,
        encPtsRev := [], encPolysRev := [], decPtsRev := [] } := by
  have h81 : setSlot (clearRange fs.slots 82 22) 81 nv 81 = nv := by simp
  refine ⟨fun k => ?_, fun s hs => ?_,
    (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩
  · dsimp only; rw [h81, setSlot_apply]; split_ifs with hk
    · subst hk; intro c hc; simp [slotCap, slotCapConst] at hc; omega
    · dsimp only [clearRange]; split_ifs with hcl
      · exact fun _ _ => Nat.zero_le _
      · have hind : slotCapIndep k = true := by
          simp only [slotCapIndep, Bool.and_eq_true, bne_iff_ne]; omega
        intro c hc; rw [slotCap_of_indep hind] at hc
        exact hwf.1 k c (by rw [slotCap_of_indep hind]; exact hc)
  · have := hwf.2.1 s hs
    have hne : s ≠ 81 ∧ s + 1 ≠ 81 :=
      ⟨fun h => by subst h; simp [isSliceBase] at hs,
       fun h => by
         have hs80 : s = 80 := by omega
         subst hs80; simp [isSliceBase] at hs⟩
    dsimp only; rw [setSlot_apply, ite_eq_right hne.1, setSlot_apply, ite_eq_right hne.2]
    dsimp only [clearRange]; split_ifs <;> omega

private theorem toFlat_valid_of_storeWF {n : Nat} {fs : FlatStore}
    (hwf : SpqrStoreWF n fs) (hlc : listCost fs ≤ n) : fs.toFlat.Valid n := by
  obtain ⟨hB, hS, hepts, hepolys, hdpts⟩ := hwf
  have h1 : ∀ k, slotCap (fs.slots 81) k = some 1 → fs.slots k ≤ 1 := fun k h => hB k 1 h
  have h32 : ∀ k, slotCap (fs.slots 81) k = some (2 ^ 32 - 1) → fs.slots k < 2 ^ 32 :=
    fun k h => by have := hB k _ h; omega
  have h64 : ∀ k, slotCap (fs.slots 81) k = some (2 ^ 64 - 1) → fs.slots k < 2 ^ 64 :=
    fun k h => by have := hB k _ h; omega
  have hdir : ∀ b,
      (b = 20 ∨ b = 26 ∨ b = 32 ∨ b = 38 ∨ b = 44 ∨ b = 50 ∨ b = 56 ∨ b = 62) →
      (readDirAt fs.slots b).Valid n := fun b hb => by
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨h1 _ rfl, h32 _ rfl, hS _ rfl, hS _ rfl⟩
  have h82 := hB 82 (if fs.slots 81 = 0 then 0 else 1) (by simp [slotCap])
  have h95 := hB 95 (if fs.slots 81 = 0 ∨ v1EncTag (fs.slots 81) = 0 then 0 else 1) (by simp [slotCap])
  have h99 := hB 99 (if fs.slots 81 = 0 ∨ v1DecTag (fs.slots 81) = 0 then 0 else 1) (by simp [slotCap])
  have hsum_rev : ∀ xs : List SliceRef, (xs.reverse.map SliceRef.len).sum = (xs.map SliceRef.len).sum :=
    fun xs => by rw [List.map_reverse, List.sum_reverse]
  unfold listCost at hlc
  dsimp only [FlatStore.toFlat, slotsToFlat, FlatPqState.Valid, FlatVn.Valid,
    FlatChain.Valid, FlatLink.Valid, FlatDir.Valid, FlatParams.Valid, FlatV1.Valid, SliceRef.Valid]
  exact
    ⟨⟨h1 1 rfl, hS 2 rfl, h32 4 rfl, h32 5 rfl, h1 6 rfl, h32 7 rfl, h32 8 rfl⟩,
     ⟨h1 10 rfl, h32 11 rfl, h64 12 rfl, hS 13 rfl, h64 15 rfl, h1 16 rfl,
      ⟨h32 17 rfl, h32 18 rfl⟩, hB 19 4 rfl,
      ⟨hdir 20 (by omega), hdir 26 (by omega)⟩, ⟨hdir 32 (by omega), hdir 38 (by omega)⟩,
      ⟨hdir 44 (by omega), hdir 50 (by omega)⟩, ⟨hdir 56 (by omega), hdir 62 (by omega)⟩⟩,
     ⟨h1 80 rfl, hB 81 11 rfl,
      fun h0 => ⟨by simp [h0] at h82; omega, by simp [h0] at h95; omega, by simp [h0] at h99; omega⟩,
      by split_ifs at h82 <;> omega, h64 83 rfl, h1 84 rfl,
      hS 85 rfl, hS 87 rfl, hS 89 rfl, hS 91 rfl, hS 93 rfl,
      fun h => by have := hB 90 0 (by simp [slotCap, h]); omega,
      fun h => by have := hB 92 0 (by simp [slotCap, h]); omega,
      fun h => by have := hB 94 0 (by simp [slotCap, h]); omega,
      by split_ifs at h95 <;> omega,
      fun h => by simp [h] at h95; omega, h32 96 rfl,
      fun s hs => hepts s (List.mem_reverse.mp hs),
      fun s hs => hepolys s (List.mem_reverse.mp hs),
      by split_ifs at h99 <;> omega,
      fun h => by simp [h] at h99; omega, h32 100 rfl, h32 101 rfl,
      fun s hs => hdpts s (List.mem_reverse.mp hs), h1 103 rfl,
      by simp only [List.length_reverse]; omega,
      by simp only [hsum_rev]; omega⟩⟩

private theorem storeWF_okScalar {n m t val : Nat} {fs : FlatStore} (hwf : SpqrStoreWF n fs)
    (hok : okScalar m t = true) (hval : val < 2 ^ 64) :
    SpqrStoreWF n (applyScalarStore m t val fs) ∧ t ≠ 81 := by
  simp only [okScalar, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    bne_iff_ne, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨h81, hind⟩, hns1⟩, hns2⟩, hall⟩ := hok
  refine ⟨storeWF_setSlot hwf h81 ⟨hns1, hns2⟩ fun c hc => ?_, h81⟩
  rw [slotCap_of_indep hind] at hc; rw [hc] at hall
  have hcap : scalarCap m ≤ c := by simpa using hall
  unfold scalarCap at hcap
  have hmod : val % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
  split_ifs at hcap ⊢ <;> omega

private theorem storeWF_okBytes {n t p2 val : Nat} {fs : FlatStore} (hwf : SpqrStoreWF n fs)
    (hok : okBytes t = true) (hbnd : p2 + val ≤ n)
    (h90 : t + 1 = 90 → 3 ≤ v1MaxBytesTag (fs.slots 81))
    (h92 : t + 1 = 92 → 4 ≤ v1MaxBytesTag (fs.slots 81))
    (h94 : t + 1 = 94 → 5 ≤ v1MaxBytesTag (fs.slots 81)) :
    SpqrStoreWF n (applyBytesStore t p2 val fs) ∧ t ≠ 81 ∧ t + 1 ≠ 81 := by
  simp only [okBytes, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    bne_iff_ne, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨h81, h81'⟩, hind⟩, hnone⟩, hns1⟩, hns2⟩, h1⟩ := hok
  have hcap0 : slotCap (fs.slots 81) t = none := by
    rw [slotCap_of_indep hind]; exact Option.isNone_iff_eq_none.mp hnone
  have hcap1 : slotCap (fs.slots 81) (t + 1) = none := by
    rcases h1 with ((h | h) | h) | ⟨hi1, hn1⟩
    · have := h90 h; rw [h]; unfold slotCap; simp [show ¬ v1MaxBytesTag (fs.slots 81) < 3 by omega]
    · have := h92 h; rw [h]; unfold slotCap; simp [show ¬ v1MaxBytesTag (fs.slots 81) < 4 by omega]
    · have := h94 h; rw [h]; unfold slotCap; simp [show ¬ v1MaxBytesTag (fs.slots 81) < 5 by omega]
    · rw [slotCap_of_indep hi1]; exact Option.isNone_iff_eq_none.mp hn1
  have he81 : (applyBytesStore t p2 val fs).slots 81 = fs.slots 81 := by
    dsimp only [applyBytesStore]
    rw [setSlot_apply, ite_eq_right h81'.symm, setSlot_apply, ite_eq_right h81.symm]
  refine ⟨⟨fun k => ?_, fun s hs => ?_, hwf.2.2⟩, h81, h81'⟩
  · rw [he81]; dsimp only [applyBytesStore]; rw [setSlot_apply]; split_ifs with h
    · intro c hc; subst h; rw [hcap1] at hc; cases hc
    · rw [setSlot_apply]; split_ifs with h'
      · intro c hc; subst h'; rw [hcap0] at hc; cases hc
      · exact hwf.1 k
  · dsimp only [applyBytesStore]; by_cases hst : s = t
    · subst hst; simp +decide only [setSlot_apply, ↓reduceIte, show s ≠ s + 1 by omega]; exact hbnd
    · simp only [setSlot_apply,
        ite_eq_right (fun h : s = t + 1 => by subst h; simp [hs] at hns1),
        ite_eq_right hst, ite_eq_right (by omega : s + 1 ≠ t + 1),
        ite_eq_right (fun h : s + 1 = t => by subst h; simp [hs] at hns2)]
      exact hwf.2.1 s hs

private theorem storeWF_okFlag {n t : Nat} {fs : FlatStore} (hwf : SpqrStoreWF n fs)
    (hok : okFlag t = true)
    (hz : (t = 82 ∨ t = 95 ∨ t = 99) → fs.slots 81 ≠ 0)
    (he : t = 95 → v1EncTag (fs.slots 81) ≠ 0)
    (hd : t = 99 → v1DecTag (fs.slots 81) ≠ 0) :
    SpqrStoreWF n { fs with slots := setSlot fs.slots t 1 } := by
  simp only [okFlag, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    bne_iff_ne, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨h81, h90⟩, h92⟩, h94⟩, hns1⟩, hns2⟩, hall⟩ := hok
  refine storeWF_setSlot hwf h81 ⟨hns1, hns2⟩ fun c hc => ?_
  unfold slotCap at hc
  simp only [h90, h92, h94, ↓reduceIte] at hc
  by_cases h82 : t = 82
  · have hnz := hz (Or.inl h82); simp only [h82, hnz, ↓reduceIte, Option.some.injEq] at hc; omega
  · by_cases h95 : t = 95
    · have hnz := hz (Or.inr (Or.inl h95)); have he1 := he h95
      simp only [h95, hnz, he1, or_self, ↓reduceIte, Nat.reduceEqDiff, Option.some.injEq] at hc; omega
    · by_cases h99 : t = 99
      · have hnz := hz (Or.inr (Or.inr h99)); have hd1 := hd h99
        simp only [h99, hnz, hd1, or_self, ↓reduceIte, Nat.reduceEqDiff, Option.some.injEq] at hc; omega
      · simp only [h82, h95, h99, ↓reduceIte] at hc; rw [hc] at hall; simpa using hall

abbrev CliCtx (c : Nat) : Prop := c = 6 ∨ c = 8 ∨ c = 9
abbrev VtCtx (c : Nat) : Prop := c = 7 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 13
abbrev ValidPost (n curEnd ctx cli : Nat) (fs : FlatStore) (cli' : Nat) (fs' : FlatStore) : Prop :=
  SpqrStoreWF n fs' ∧ listCost fs' ≤ curEnd ∧
  (CliCtx ctx → cli' = cli) ∧ (VtCtx ctx → fs'.slots 81 = fs.slots 81)

private theorem schemaOf_valid {ctx cli vt tag : Nat} (hctx : ctx ≤ 13)
    (hcli : CliCtx ctx → cli ≤ 4) :
    match schemaOf ctx cli vt tag with
    | .skip => True
    | .scalar m tgt => okScalar m tgt = true
    | .repBytes _ => True
    | .bytes tgt =>
      okBytes tgt = true ∧
        (tgt + 1 = 90 → 3 ≤ v1MaxBytesTag vt) ∧
        (tgt + 1 = 92 → 4 ≤ v1MaxBytesTag vt) ∧
        (tgt + 1 = 94 → 5 ≤ v1MaxBytesTag vt)
    | .subMsg nextCtx nv =>
      nextCtx ≤ 13 ∧ ValidParent ctx nextCtx ∧ (nextCtx = 7 → 1 ≤ nv ∧ nv ≤ 11) ∧
        (nextCtx = 11 → v1EncTag vt ≠ 0) ∧ (nextCtx = 12 → v1DecTag vt ≠ 0) := by
  unfold CliCtx at hcli
  interval_cases ctx <;>
  · simp only [schemaOf]; split_ifs <;> dsimp only
    all_goals first
      | exact True.intro | rfl | exact ⟨rfl, by omega, by omega, by omega⟩
      | exact ⟨by decide, by simp [ValidParent], by omega, by omega, by omega⟩
      | (have h4 := hcli (by omega)
         interval_cases cli <;> first | rfl | exact ⟨rfl, by omega, by omega, by omega⟩)

private theorem flatCtx_valid (bs : Bytes) :
    ∀ (rk ctx cli pos curEnd : Nat) (fs : FlatStore),
      curEnd ≤ bs.length → pos ≤ curEnd → ctx ≤ 13 →
      SpqrStoreWF bs.length fs → listCost fs ≤ pos →
      (CliCtx ctx → cli ≤ 4) → (VtCtx ctx → 1 ≤ fs.slots 81 ∧ fs.slots 81 ≤ 11) →
      ∀ cli' fs', flatCtx rk bs ctx cli pos curEnd fs = some (cli', fs') →
        ValidPost bs.length curEnd ctx cli fs cli' fs'
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => by cases h
  | rk + 1, ctx, cli, pos, curEnd, fs, he, hp, hctx, hwf, hlc, hcli, hvt, cli', fs', h => by
    suffices hloop : ∀ (rem pos cli : Nat) (fs : FlatStore),
        curEnd - pos ≤ rem → pos ≤ curEnd → SpqrStoreWF bs.length fs → listCost fs ≤ pos →
        (CliCtx ctx → cli ≤ 4) → (VtCtx ctx → 1 ≤ fs.slots 81 ∧ fs.slots 81 ≤ 11) →
        ∀ cli' fs', flatLoopOn (flatCtx rk bs) bs ctx cli pos curEnd fs = some (cli', fs') →
          ValidPost bs.length curEnd ctx cli fs cli' fs' from
      hloop (curEnd - pos) pos cli fs le_rfl hp hwf hlc hcli hvt cli' fs' h
    intro rem; induction rem with
    | zero =>
      intro pos cli fs hrem _ hwf hlc _ _ cli' fs' hl
      rw [flatLoopOn_done _ _ _ _ _ _ _ (by omega)] at hl
      simp only [Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl; exact ⟨hwf, by omega, fun _ => rfl, fun _ => rfl⟩
    | succ rem ih =>
      intro pos cli fs hrem hp hwf hlc hcli hvt cli' fs' hl
      by_cases hpos : pos < curEnd
      · rw [flatLoopOn_step _ bs fs he hpos] at hl
        cases hdk : (decodeKey (subSlice bs pos curEnd)).toOption with
        | none => simp [hdk] at hl
        | some pr =>
          rcases pr with ⟨⟨tagBV, wt⟩, rest⟩; rw [hdk] at hl; dsimp only at hl
          obtain ⟨hp1_gt, hp1_le, _, _, _⟩ := decodeKey_slice he hp hdk
          set p1 := curEnd - rest.length
          cases hst : flatFieldStep (flatCtx rk bs) bs ctx cli p1 curEnd tagBV wt fs with
          | none => simp [hst] at hl
          | some res =>
            rcases res with ⟨p2, cli1, fs1⟩; rw [hst] at hl; dsimp only at hl
            have hp2_gt := flatFieldStep_pos_gt hp1_gt hst
            have hstep : p2 ≤ curEnd ∧ ValidPost bs.length p2 ctx cli fs cli1 fs1 := by
              unfold flatFieldStep at hst
              have hsv := schemaOf_valid (tag := tagBV.toNat) (vt := fs.slots 81) hctx hcli
              cases hsc : schemaOf ctx cli (fs.slots 81) tagBV.toNat <;>
                rw [hsc] at hst hsv <;> dsimp only at hst hsv
              · cases hsf : (skipField wt tagBV (subSlice bs p1 curEnd) (ctxDepth ctx)).toOption with
                | none => simp [hsf] at hst
                | some r' =>
                  rw [hsf] at hst; dsimp only at hst; split_ifs at hst
                  simp only [Option.some.injEq, Prod.mk.injEq] at hst; obtain ⟨rfl, rfl, rfl⟩ := hst
                  obtain ⟨_, hle2, _⟩ := skipField_slice he hp1_le hsf
                  exact ⟨hle2, hwf, by omega, fun _ => rfl, fun _ => rfl⟩
              · rename_i mode tgt; split_ifs at hst
                cases hdv : (decodeVarint (subSlice bs p1 curEnd)).toOption with
                | none => simp [hdv] at hst
                | some pr0 =>
                  rcases pr0 with ⟨valBV, r'⟩; rw [hdv] at hst; dsimp only at hst; split_ifs at hst
                  simp only [Option.some.injEq, Prod.mk.injEq] at hst; obtain ⟨rfl, rfl, rfl⟩ := hst
                  obtain ⟨_, hle2, _⟩ := decodeVarint_slice he hp1_le hdv
                  obtain ⟨hw1, h81⟩ := storeWF_okScalar hwf hsv valBV.isLt
                  exact ⟨hle2, hw1, by change listCost fs ≤ _; omega, fun _ => rfl,
                    fun _ => by dsimp only [applyScalarStore]; rw [setSlot_apply, ite_eq_right h81.symm]⟩
              · rename_i tgt
                obtain ⟨p0, val, _, hp0v, rfl, hk⟩ := flatLenStep_elim hst
                simp only [Option.some.injEq, Prod.mk.injEq] at hk; obtain ⟨rfl, rfl⟩ := hk
                obtain ⟨hw1, h81a, h81b⟩ :=
                  storeWF_okBytes hwf hsv.1 (le_trans hp0v he) hsv.2.1 hsv.2.2.1 hsv.2.2.2
                exact ⟨hp0v, hw1, by change listCost fs ≤ _; omega, fun _ => rfl,
                  fun _ => by
                    dsimp only [applyBytesStore]
                    rw [setSlot_apply, ite_eq_right h81b.symm, setSlot_apply, ite_eq_right h81a.symm]⟩
              · rename_i tgt
                obtain ⟨p0, val, hp0_gt, hp0v, rfl, hk⟩ := flatLenStep_elim hst
                simp only [Option.some.injEq, Prod.mk.injEq] at hk; obtain ⟨rfl, rfl⟩ := hk
                have hbnd : (⟨p0, val⟩ : SliceRef).Valid bs.length := le_trans hp0v he
                obtain ⟨hB, hS, he1, he2, hd1⟩ := hwf
                refine ⟨hp0v, ?_, ?_, fun _ => rfl,
                  fun _ => by dsimp only [applyRepBytesStore]; split_ifs <;> rfl⟩
                · unfold applyRepBytesStore
                  split_ifs
                  · exact ⟨hB, hS, fun r hr => (List.mem_cons.mp hr).elim (fun h => h ▸ hbnd) (he1 r), he2, hd1⟩
                  · exact ⟨hB, hS, he1, fun r hr => (List.mem_cons.mp hr).elim (fun h => h ▸ hbnd) (he2 r), hd1⟩
                  · exact ⟨hB, hS, he1, he2, fun r hr => (List.mem_cons.mp hr).elim (fun h => h ▸ hbnd) (hd1 r)⟩
                · unfold listCost at hlc; unfold applyRepBytesStore listCost
                  split_ifs <;> simp only [List.length_cons, List.map_cons, List.sum_cons] <;> omega
              · rename_i nextCtx nv
                obtain ⟨p0, val, hp0_gt, hp0v, rfl, hk⟩ := flatLenStep_elim hst
                obtain ⟨hnc13, hvp, hnv7, henc11, hdec12⟩ := hsv
                set pSub := enterSubStore nextCtx nv cli fs
                have hent : SpqrStoreWF bs.length pSub.2 ∧ listCost pSub.2 ≤ p0 ∧
                    (CliCtx nextCtx → pSub.1 ≤ 4) ∧
                    (VtCtx nextCtx → 1 ≤ pSub.2.slots 81 ∧ pSub.2.slots 81 ≤ 11) ∧
                    (CliCtx ctx → pSub.1 = cli ∧ CliCtx nextCtx) ∧
                    (VtCtx ctx → pSub.2.slots 81 = fs.slots 81 ∧ VtCtx nextCtx) := by
                  have mkFlag : ∀ (t : Nat), okFlag t = true →
                      ((t = 82 ∨ t = 95 ∨ t = 99) → fs.slots 81 ≠ 0) →
                      (t = 95 → v1EncTag (fs.slots 81) ≠ 0) → (t = 99 → v1DecTag (fs.slots 81) ≠ 0) →
                      SpqrStoreWF bs.length { fs with slots := setSlot fs.slots t 1 } ∧
                      listCost { fs with slots := setSlot fs.slots t 1 } ≤ p0 :=
                    fun t hok hz he hd => ⟨storeWF_okFlag hwf hok hz he hd, by change listCost fs ≤ _; omega⟩
                  unfold CliCtx at hcli; unfold VtCtx at hvt
                  rcases hvp with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ |
                    ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩ <;>
                    dsimp only [pSub, enterSubStore]
                  · have ⟨h1, h2⟩ := mkFlag 1 rfl (by omega) (by omega) (by omega)
                    exact ⟨h1, h2, fun h => by simp [CliCtx] at h, fun h => by simp [VtCtx] at h, fun h => by simp [CliCtx] at h, fun h => by simp [VtCtx] at h⟩
                  · have ⟨h1, h2⟩ := mkFlag 10 rfl (by omega) (by omega) (by omega)
                    exact ⟨h1, h2, fun h => by simp [CliCtx] at h, fun h => by simp [VtCtx] at h, fun h => by simp [CliCtx] at h, fun h => by simp [VtCtx] at h⟩
                  · have ⟨h1, h2⟩ := mkFlag 80 rfl (by omega) (by omega) (by omega)
                    exact ⟨h1, h2, fun h => by simp [CliCtx] at h, fun h => by simp [VtCtx] at h, fun h => by simp [CliCtx] at h, fun h => by simp [VtCtx] at h⟩
                  · have ⟨h1, h2⟩ := mkFlag 6 rfl (by omega) (by omega) (by omega)
                    exact ⟨h1, h2, fun h => by simp [CliCtx] at h, fun h => by simp [VtCtx] at h, fun h => by simp [CliCtx] at h, fun h => by simp [VtCtx] at h⟩
                  · have ⟨h1, h2⟩ := mkFlag 16 rfl (by omega) (by omega) (by omega)
                    exact ⟨h1, h2, fun h => by simp [CliCtx] at h, fun h => by simp [VtCtx] at h, fun h => by simp [CliCtx] at h, fun h => by simp [VtCtx] at h⟩
                  · set cnt := fs.slots 19; set idx := if cnt < 4 then cnt else 4
                    set cnt' := if cnt < 4 then cnt + 1 else 4
                    have hidx4 : idx ≤ 4 := by dsimp only [idx]; split_ifs <;> omega
                    have hcnt4 : cnt' ≤ 4 := by dsimp only [cnt']; split_ifs <;> omega
                    exact ⟨storeWF_clearRange
                      (storeWF_setSlot hwf (t := 19) (v := cnt') (by decide) (by decide)
                        fun c hc => by simp [slotCap, slotCapConst] at hc; omega) (by omega),
                      by change listCost fs ≤ _; omega, fun _ => hidx4, fun h => by simp [VtCtx] at h,
                      fun h => by simp [CliCtx] at h, fun h => by simp [VtCtx] at h⟩
                  · obtain ⟨h1, h11⟩ := hnv7 rfl
                    by_cases hsame : fs.slots 81 = nv <;> simp only [hsame, ↓reduceIte]
                    · exact ⟨hwf, by omega, fun h => by simp [CliCtx] at h, fun _ => by omega, fun h => by simp [CliCtx] at h, fun h => by simp [VtCtx] at h⟩
                    · exact ⟨storeWF_reset_v1 hwf h11, by simp [listCost], fun h => by simp [CliCtx] at h,
                        fun _ => by simp [setSlot_apply]; omega, fun h => by simp [CliCtx] at h, fun h => by simp [VtCtx] at h⟩
                  · have hcli4 := hcli (Or.inl rfl)
                    interval_cases cli <;>
                      exact ⟨(mkFlag _ rfl (by omega) (by omega) (by omega)).1, by change listCost fs ≤ _; omega,
                        fun _ => by omega, fun h => by simp [VtCtx] at h, fun _ => ⟨rfl, by simp [CliCtx]⟩, fun h => by simp [VtCtx] at h⟩
                  · have hcli4 := hcli (Or.inl rfl)
                    interval_cases cli <;>
                      exact ⟨(mkFlag _ rfl (by omega) (by omega) (by omega)).1, by change listCost fs ≤ _; omega,
                        fun _ => by omega, fun h => by simp [VtCtx] at h, fun _ => ⟨rfl, by simp [CliCtx]⟩, fun h => by simp [VtCtx] at h⟩
                  · have hvt_c := hvt (Or.inl rfl)
                    have ⟨h1, h2⟩ := mkFlag 82 rfl (fun _ => by omega) (by omega) (by omega)
                    exact ⟨h1, h2, fun h => by simp [CliCtx] at h,
                      fun _ => by simp +decide only [setSlot_apply, ↓reduceIte]; exact hvt_c,
                      fun h => by simp [CliCtx] at h,
                      fun _ => ⟨by simp +decide only [setSlot_apply, ↓reduceIte], by simp [VtCtx]⟩⟩
                  · have hvt_c := hvt (Or.inl rfl)
                    have ⟨h1, h2⟩ := mkFlag 95 rfl (fun _ => by omega) (fun _ => henc11 rfl) (by omega)
                    exact ⟨h1, h2, fun h => by simp [CliCtx] at h,
                      fun _ => by simp +decide only [setSlot_apply, ↓reduceIte]; exact hvt_c,
                      fun h => by simp [CliCtx] at h,
                      fun _ => ⟨by simp +decide only [setSlot_apply, ↓reduceIte], by simp [VtCtx]⟩⟩
                  · have hvt_c := hvt (Or.inl rfl)
                    have ⟨h1, h2⟩ := mkFlag 99 rfl (fun _ => by omega) (by omega) (fun _ => hdec12 rfl)
                    exact ⟨h1, h2, fun h => by simp [CliCtx] at h,
                      fun _ => by simp +decide only [setSlot_apply, ↓reduceIte]; exact hvt_c,
                      fun h => by simp [CliCtx] at h,
                      fun _ => ⟨by simp +decide only [setSlot_apply, ↓reduceIte], by simp [VtCtx]⟩⟩
                  · have hvt_c := hvt (Or.inr (Or.inl rfl))
                    have ⟨h1, h2⟩ := mkFlag 84 rfl (by omega) (by omega) (by omega)
                    exact ⟨h1, h2, fun h => by simp [CliCtx] at h,
                      fun _ => by simp +decide only [setSlot_apply, ↓reduceIte]; exact hvt_c,
                      fun h => by simp [CliCtx] at h,
                      fun _ => ⟨by simp +decide only [setSlot_apply, ↓reduceIte], by simp [VtCtx]⟩⟩
                obtain ⟨hwf_s, hlc_s, hcli_s, hvt_s, hcl_p, hvt_p⟩ := hent
                obtain ⟨hwf1, hlc1, hcl1, hvt1⟩ :=
                  flatCtx_valid bs rk nextCtx pSub.1 p0 (p0 + val) pSub.2
                    (le_trans hp0v he) (Nat.le_add_right p0 val) hnc13 hwf_s hlc_s hcli_s hvt_s cli1 fs1 hk
                exact ⟨hp0v, hwf1, hlc1,
                  fun hc => (hcl1 (hcl_p hc).2).trans (hcl_p hc).1,
                  fun hv => (hvt1 (hvt_p hv).2).trans (hvt_p hv).1⟩
            obtain ⟨hp2_le, hwf1, hlc1, hcl1, hvt1⟩ := hstep
            obtain ⟨hwf2, hlc2, hcl2, hvt2⟩ :=
              ih p2 cli1 fs1 (by omega) hp2_le hwf1 hlc1
                (fun hc => by rw [hcl1 hc]; exact hcli hc)
                (fun hv => by rw [hvt1 hv]; exact hvt hv) cli' fs' hl
            exact ⟨hwf2, hlc2,
              fun hc => (hcl2 hc).trans (hcl1 hc),
              fun hv => (hvt2 hv).trans (hvt1 hv)⟩
      · rw [flatLoopOn_done _ _ _ _ _ _ _ hpos] at hl
        simp only [Option.some.injEq, Prod.mk.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl; exact ⟨hwf, by omega, fun _ => rfl, fun _ => rfl⟩
end StageA

/-! ## 4. Stage B: Equivalence of `flatCtx` with `LibsignalSpqrV1.Proto` & `spqrSplitEval` -/

section StageB
open CryptoVerification.LibsignalSpqrV1.V1State (Unchunked Chunked InnerState)

abbrev bv32 (sl : Nat → Nat) (k : Nat) : BitVec 32 := BitVec.ofNat 32 (sl k)
abbrev bv64 (sl : Nat → Nat) (k : Nat) : BitVec 64 := BitVec.ofNat 64 (sl k)
abbrev slB (bs : Bytes) (sl : Nat → Nat) (p l : Nat) : Bytes := (⟨sl p, sl l⟩ : SliceRef).bytes bs
abbrev SlotEq (P : Nat → Prop) (a b : FlatStore) : Prop := ∀ k, P k → a.slots k = b.slots k

private theorem tag_beq_iff {tagBV : BitVec 32} {k : Nat} (hk : k < 2 ^ 32) :
    (tagBV == BitVec.ofNat 32 k) = true ↔ tagBV.toNat = k := by
  rw [beq_iff_eq]
  exact ⟨fun h => by rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk],
    fun h => BitVec.eq_of_toNat_eq (by rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk])⟩

private theorem tag_beq_eq {tagBV : BitVec 32} {n : Nat} (hn : n < 2 ^ 32) :
    (tagBV == BitVec.ofNat 32 n) = decide (tagBV.toNat = n) :=
  Bool.eq_iff_iff.mpr (by rw [tag_beq_iff hn, decide_eq_true_iff])

private theorem tag_beq_lit {tagBV : BitVec 32} :
    ((tagBV == 1#32) = decide (tagBV.toNat = 1)) ∧ ((tagBV == 2#32) = decide (tagBV.toNat = 2)) ∧
    ((tagBV == 3#32) = decide (tagBV.toNat = 3)) ∧ ((tagBV == 4#32) = decide (tagBV.toNat = 4)) ∧
    ((tagBV == 5#32) = decide (tagBV.toNat = 5)) ∧ ((tagBV == 6#32) = decide (tagBV.toNat = 6)) :=
  ⟨tag_beq_eq (by decide), tag_beq_eq (by decide), tag_beq_eq (by decide),
   tag_beq_eq (by decide), tag_beq_eq (by decide), tag_beq_eq (by decide)⟩

private theorem bv32_mod_eq_truncate (v : BitVec 64) :
    BitVec.ofNat 32 (v.toNat % 2 ^ 32) = v.truncate 32 :=
  BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_ofNat, BitVec.toNat_setWidth])

private theorem bool_slot_eq_bne (v : BitVec 64) :
    decide ((if v.toNat = 0 then (0 : Nat) else 1) = 1) = (v != 0#64) := by
  by_cases h0 : v.toNat = 0
  · obtain rfl : v = 0#64 := BitVec.eq_of_toNat_eq (by simpa using h0); rfl
  · rw [ite_eq_right h0, bne_iff_ne.mpr fun h => h0 (by subst h; rfl)]; decide

private theorem sliceRef_zero_bytes (bs : Bytes) (p : Nat) :
    ({ pos := p, len := 0 } : SliceRef).bytes bs = [] := by simp [SliceRef.bytes]

private theorem encodeOptMessage_eq_if {M : Type} (f : M → Bytes) (tag : BitVec 32) (p : Nat) (m : M) :
    encodeOptMessage f tag (if p = 1 then some m else none) =
      if p = 1 then encodeMessage id tag (f m) else [] := by
  by_cases hp : p = 1 <;> simp [hp, encodeOptMessage, encodeMessage]

private theorem setSlot_frame {sl sl0 : Nat → Nat} {t v k : Nat} (hne : k ≠ t) (h : sl k = sl0 k) :
    setSlot sl t v k = sl0 k := by rw [setSlot_apply, ite_eq_right hne, h]

private theorem bytesStore_frame {fs fs0 : FlatStore} {t p0 val k : Nat} (h1 : k ≠ t) (h2 : k ≠ t + 1)
    (h : fs.slots k = fs0.slots k) : (applyBytesStore t p0 val fs).slots k = fs0.slots k := by
  dsimp only [applyBytesStore]; rw [setSlot_apply, ite_eq_right h2, setSlot_apply, ite_eq_right h1, h]

/-! ### 4.1 `Proto` Merger `toOption` & Length-Monotonicity Lemmas -/

private theorem bind_ok_map {ε α β : Type} (x : Except ε α) (f : α → β) :
    (x >>= fun a => .ok (f a)).toOption = x.toOption.map f := by cases x <;> rfl

private theorem bind_chk {α : Type} (e a : WireType) (k : Except DecodeErr α) :
    (checkWireType e a >>= fun _ => k).toOption = if a == e then k.toOption else none := by
  rw [except_bind_toOption]
  have hc : (checkWireType e a).toOption = if a == e then some () else none := by
    unfold checkWireType; cases e <;> cases a <;> rfl
  rw [hc]; split_ifs <;> rfl

private theorem mergeUint32_toOption (wt : WireType) (s : Bytes) :
    (mergeUint32 wt s).toOption =
      if wt == .varint then (decodeVarint s).toOption.map fun (v, r) => (v.truncate 32, r) else none := by
  unfold mergeUint32; rw [bind_chk, bind_ok_map]

private theorem mergeUint64_toOption (wt : WireType) (s : Bytes) :
    (mergeUint64 wt s).toOption = if wt == .varint then (decodeVarint s).toOption else none :=
  bind_chk .varint wt _

private theorem mergeInt32_toOption (wt : WireType) (s : Bytes) :
    (mergeInt32 wt s).toOption =
      if wt == .varint then (decodeVarint s).toOption.map fun (v, r) => (v.truncate 32, r) else none := by
  unfold mergeInt32; rw [bind_chk, bind_ok_map]

private theorem mergeBool_toOption (wt : WireType) (s : Bytes) :
    (mergeBool wt s).toOption =
      if wt == .varint then (decodeVarint s).toOption.map fun (v, r) => (v != 0#64, r) else none := by
  unfold mergeBool; rw [bind_chk, bind_ok_map]

private theorem mergeBytes_toOption (wt : WireType) (s : Bytes) :
    (mergeBytes wt s).toOption =
      if wt == .lengthDelimited then match (decodeVarint s).toOption with
        | none => none
        | some (lenBV, r0) =>
          if r0.length < lenBV.toNat then none else some (r0.take lenBV.toNat, r0.drop lenBV.toNat)
      else none := by
  unfold mergeBytes; rw [bind_chk]; split_ifs <;> try rfl
  rw [except_bind_toOption]; rcases (decodeVarint s).toOption with _ | ⟨lenBV, r0⟩
  · rfl
  · exact takeExact_toOption lenBV.toNat r0

private theorem mergeMessage_toOption {M : Type} (mf : MergeFn M) (wt : WireType) (m0 : M)
    (s : Bytes) (d : Nat) :
    (mergeMessage mf wt m0 s d).toOption =
      if wt == .lengthDelimited then match d with
        | 0 => none
        | d' + 1 => match (decodeVarint s).toOption with
          | none => none
          | some (lenBV, r0) =>
            if r0.length < lenBV.toNat then none
            else (mergeFieldsLoop mf (r0.take lenBV.toNat).length m0
              (r0.take lenBV.toNat) d').toOption.map fun m' => (m', r0.drop lenBV.toNat)
      else none := by
  unfold mergeMessage; rw [bind_chk]; split_ifs <;> try rfl
  cases d with
  | zero => rfl
  | succ d' =>
    rw [except_bind_toOption]; rcases (decodeVarint s).toOption with _ | ⟨lenBV, r0⟩
    · rfl
    · dsimp only [Option.bind]; rw [except_bind_toOption, takeExact_toOption]
      split_ifs <;> try rfl
      rw [Option.bind_some, bind_ok_map]

private theorem map_snd_len_le {A B : Type} {x : Option (A × Bytes)} {f : A × Bytes → B × Bytes}
    {b r : Bytes} {v : B} (h : x.map f = some (v, r))
    (hl : ∀ a r0, x = some (a, r0) → r0.length ≤ b.length)
    (hf : ∀ a r0, (f (a, r0)).2 = r0 := by intro _ _; rfl) : r.length ≤ b.length := by
  rw [Option.map_eq_some_iff] at h; obtain ⟨⟨a, r0⟩, hx, heq⟩ := h
  exact (by simpa [hf] using congrArg Prod.snd heq : r0 = r) ▸ hl a r0 hx

private theorem mergeBytes_len_le {wt : WireType} {b v r : Bytes}
    (h : (mergeBytes wt b).toOption = some (v, r)) : r.length ≤ b.length := by
  rw [mergeBytes_toOption] at h; split_ifs at h
  cases hdv : (decodeVarint b).toOption with
  | none => simp [hdv] at h
  | some pr =>
    rcases pr with ⟨lenBV, r0⟩; rw [hdv] at h; dsimp only at h; split_ifs at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    have := decodeVarint_length_lt hdv; rw [← h.2, List.length_drop]; omega

private theorem mergeMessage_len_le {M : Type} {mf : MergeFn M} {wt : WireType} {m0 m' : M}
    {b r : Bytes} {d : Nat} (h : (mergeMessage mf wt m0 b d).toOption = some (m', r)) :
    r.length ≤ b.length := by
  rw [mergeMessage_toOption] at h; split_ifs at h
  cases d with
  | zero => simp at h
  | succ d' =>
    cases hdv : (decodeVarint b).toOption with
    | none => simp [hdv] at h
    | some pr =>
      rcases pr with ⟨lenBV, r0⟩; rw [hdv] at h; dsimp only at h; split_ifs at h
      rw [Option.map_eq_some_iff] at h; obtain ⟨_, _, heq⟩ := h
      have := decodeVarint_length_lt hdv
      rw [← (Prod.mk.inj heq).2, List.length_drop]; omega

private theorem mf_bind_len_le {A M : Type} {x : Except DecodeErr (A × Bytes)}
    {k : A × Bytes → Except DecodeErr (M × Bytes)} {m' : M} {b r : Bytes}
    (h : (x >>= k).toOption = some (m', r))
    (hlen : ∀ a r0, x.toOption = some (a, r0) → r0.length ≤ b.length)
    (hk : ∀ a r0, ∃ m1, k (a, r0) = .ok (m1, r0) := by exact fun _ _ => ⟨_, rfl⟩) : r.length ≤ b.length := by
  rw [except_bind_toOption] at h
  cases hx : x.toOption with
  | none => simp [hx] at h
  | some pr =>
    rcases pr with ⟨a, r0⟩; obtain ⟨m1, hm1⟩ := hk a r0
    rw [hx, Option.bind_some, hm1] at h
    simp only [Except.toOption, Option.some.injEq, Prod.mk.injEq] at h
    exact h.2 ▸ hlen a r0 hx

private theorem skip_bind_len_le {M : Type} {wt : WireType} {tag : BitVec 32} {b r : Bytes} {d : Nat}
    {m m' : M} (h : (skipField wt tag b d >>= fun bs' => .ok (m, bs')).toOption = some (m', r)) :
    r.length ≤ b.length := by
  rw [bind_ok_map, Option.map_eq_some_iff] at h
  obtain ⟨_, hx, heq⟩ := h; exact (Prod.mk.inj heq).2 ▸ skipField_length_le hx

private theorem ite_toOption_len_le {A : Type} {c : Prop} [Decidable c]
    {x y : Except DecodeErr (A × Bytes)} {a : A} {b r : Bytes}
    (h : (if c then x else y).toOption = some (a, r))
    (hx : x.toOption = some (a, r) → r.length ≤ b.length)
    (hy : y.toOption = some (a, r) → r.length ≤ b.length) : r.length ≤ b.length := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; exact hx h
  · rw [ite_eq_right hc] at h; exact hy h

private theorem mergeVar_len_le {A : Type} {wt : WireType} {b r : Bytes} {a : A} {f : BitVec 64 → A}
    {x : Except DecodeErr (A × Bytes)}
    (hx : x.toOption = if wt == .varint then (decodeVarint b).toOption.map fun (v, r) => (f v, r) else none)
    (h : x.toOption = some (a, r)) : r.length ≤ b.length := by
  rw [hx] at h; split_ifs at h
  exact map_snd_len_le h fun _ _ hdv => Nat.le_of_lt (decodeVarint_length_lt hdv)

local macro "close_mf_len" h:ident : tactic =>
  `(tactic| (
    revert $h; split_ifs <;> intro h <;>
    (first
      | exact skip_bind_len_le h
      | exact mf_bind_len_le h (fun _ _ => mergeVar_len_le (mergeUint32_toOption _ _))
      | exact mf_bind_len_le h (fun _ _ => mergeVar_len_le (mergeInt32_toOption _ _))
      | exact mf_bind_len_le h (fun _ _ => mergeVar_len_le (f := (· != 0#64)) (mergeBool_toOption _ _))
      | exact mf_bind_len_le h (fun _ _ h0 => by
          rw [mergeUint64_toOption] at h0; split_ifs at h0; exact Nat.le_of_lt (decodeVarint_length_lt h0))
      | exact mf_bind_len_le h (fun _ _ => mergeBytes_len_le)
      | exact mf_bind_len_le h (fun _ _ h0 => by
          unfold mergeRepeatedBytes at h0; rw [bind_ok_map] at h0
          exact map_snd_len_le h0 fun _ _ => mergeBytes_len_le)
      | exact mf_bind_len_le h (fun _ _ h0 => by
          unfold mergeOptMessage at h0; rw [bind_ok_map] at h0
          exact map_snd_len_le h0 fun _ _ => mergeMessage_len_le)
      | exact mf_bind_len_le h (fun _ _ h0 => by
          unfold mergeRepeatedMessage at h0; rw [bind_ok_map] at h0
          exact map_snd_len_le h0 fun _ _ => mergeMessage_len_le)
      | exact mf_bind_len_le h (fun _ _ => mergeMessage_len_le))))

/-! ### 4.2 Generic Loop-Equivalence Engine & Single-Field Step Combinators -/

abbrev SameLists (a b : FlatStore) : Prop :=
  a.encPtsRev = b.encPtsRev ∧ a.encPolysRev = b.encPolysRev ∧ a.decPtsRev = b.decPtsRev
theorem SameLists.refl (a : FlatStore) : SameLists a a := ⟨rfl, rfl, rfl⟩
theorem SameLists.trans {a b c : FlatStore} (h1 : SameLists a b) (h2 : SameLists b c) :
    SameLists a c := ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩

abbrev OptSim {A B : Type} (R : A → B → Prop) (la : Option A) (lb : Option B) : Prop :=
  (la = none ↔ lb = none) ∧ ∀ a, la = some a → ∃ b, lb = some b ∧ R a b
abbrev PairSim {A B : Type} (R : A → B → Prop) (la : Option (A × Bytes)) (lb : Option (B × Bytes)) : Prop :=
  (la = none ↔ lb = none) ∧ ∀ a r, la = some (a, r) → ∃ b, lb = some (b, r) ∧ R a b
abbrev StepEquiv {M : Type} (bs : Bytes) (curEnd : Nat) (Rel : Nat → FlatStore → M → Prop)
    (lhs : Option (Nat × Nat × FlatStore)) (rhs : Option (M × Bytes)) : Prop :=
  (lhs = none ↔ rhs = none) ∧
    ∀ p2 c' fs', lhs = some (p2, c', fs') →
      ∃ m', rhs = some (m', subSlice bs p2 curEnd) ∧ p2 ≤ curEnd ∧ Rel c' fs' m'
abbrev LoopEquiv {M : Type} (bs : Bytes) (pos curEnd : Nat) (mf : MergeFn M) (d : Nat) (m0 : M)
    (Post : Nat → FlatStore → M → Prop) (lhs : Option (Nat × FlatStore)) : Prop :=
  (lhs = none ↔
      (mergeFieldsLoop mf (subSlice bs pos curEnd).length m0 (subSlice bs pos curEnd) d).toOption = none) ∧
    ∀ cli' fs', lhs = some (cli', fs') →
      ∃ m', (mergeFieldsLoop mf (subSlice bs pos curEnd).length m0
        (subSlice bs pos curEnd) d).toOption = some m' ∧ Post cli' fs' m'
abbrev flatVarStep (bs : Bytes) (mode tgt c p1 curEnd : Nat) (wt : WireType) (fs : FlatStore) :=
  if wt == .varint then match (decodeVarint (subSlice bs p1 curEnd)).toOption with
    | none => none
    | some (valBV, rest') =>
      if p1 < curEnd - rest'.length then some (curEnd - rest'.length, c, applyScalarStore mode tgt valBV.toNat fs)
      else none
  else none

private theorem stepEquiv_none {M : Type} {bs : Bytes} {curEnd : Nat} {Rel : Nat → FlatStore → M → Prop} :
    StepEquiv bs curEnd Rel none none := ⟨by simp, fun _ _ _ h => by cases h⟩
private theorem pairSim_none {A B : Type} {R : A → B → Prop} : PairSim R none none :=
  ⟨by simp, fun _ _ h => by cases h⟩

private theorem flatLoopOn_equiv {M : Type} (sub : SubFn) (bs : Bytes) (ctx d : Nat) (mf : MergeFn M)
    (hmf : ∀ m t wt b d m' r, (mf m t wt b d).toOption = some (m', r) → r.length ≤ b.length)
    (Rel : Nat → FlatStore → M → Prop)
    (hstep : ∀ c p1 curEnd tagBV wt fs m, curEnd ≤ bs.length → p1 ≤ curEnd →
      1 ≤ tagBV.toNat → tagBV.toNat < 2 ^ 29 → Rel c fs m →
      StepEquiv bs curEnd Rel (flatFieldStep sub bs ctx c p1 curEnd tagBV wt fs)
        (mf m tagBV wt (subSlice bs p1 curEnd) d).toOption) :
    ∀ (rem pos curEnd c : Nat) (fs : FlatStore) (m : M), curEnd - pos ≤ rem →
      curEnd ≤ bs.length → pos ≤ curEnd → Rel c fs m →
      LoopEquiv bs pos curEnd mf d m Rel (flatLoopOn sub bs ctx c pos curEnd fs)
  | 0, pos, curEnd, c, fs, m, hrem, _, _, hrel => by
    unfold LoopEquiv; rw [flatLoopOn_done _ _ _ _ _ _ _ (by omega), subSlice_nil bs (by omega)]
    simp only [List.length_nil, mergeFieldsLoop, Except.toOption, Option.some.injEq, Prod.mk.injEq]
    exact ⟨by simp, fun c' fs' ⟨hc, hfs⟩ => ⟨m, rfl, hc ▸ hfs ▸ hrel⟩⟩
  | rem + 1, pos, curEnd, c, fs, m, hrem, he, hpos_le, hrel => by
    unfold LoopEquiv; by_cases hpos : pos < curEnd
    · rw [flatLoopOn_step sub bs fs he hpos]; have hcons := subSlice_cons he hpos
      have hunroll :
          (mergeFieldsLoop mf (subSlice bs pos curEnd).length m (subSlice bs pos curEnd) d).toOption =
          match (decodeKey (subSlice bs pos curEnd)).toOption with
          | none => none
          | some ((tag, wt), rest) => match (mf m tag wt rest d).toOption with
            | none => none
            | some (m', rest') => (mergeFieldsLoop mf rest'.length m' rest' d).toOption := by
        conv_lhs => rw [hcons]
        rw [mergeFieldsLoop_unroll mf hmf m (bs.getD pos 0#8) (subSlice bs (pos + 1) curEnd) d, ← hcons]
      rw [hunroll]
      cases hdk : (decodeKey (subSlice bs pos curEnd)).toOption with
      | none => exact ⟨by simp, fun _ _ h => by cases h⟩
      | some pr =>
        rcases pr with ⟨⟨tagBV, wt⟩, rest⟩
        obtain ⟨hp1_gt, hp1_le, hrest_eq, htag1, htag29⟩ := decodeKey_slice he hpos_le hdk
        set p1 := curEnd - rest.length; dsimp only; rw [show curEnd - rest.length = p1 from rfl, hrest_eq]
        obtain ⟨hst_none, hst_some⟩ := hstep c p1 curEnd tagBV wt fs m he hp1_le htag1 htag29 hrel
        cases hfs : flatFieldStep sub bs ctx c p1 curEnd tagBV wt fs with
        | none => rw [hst_none.mp hfs]; exact ⟨by simp, fun _ _ h => by cases h⟩
        | some res =>
          rcases res with ⟨p2, c', fs'⟩; have hp2_gt := flatFieldStep_pos_gt hp1_gt hfs
          obtain ⟨m', hmf_some, hp2_le, hrel'⟩ := hst_some p2 c' fs' hfs; rw [hmf_some]
          exact flatLoopOn_equiv sub bs ctx d mf hmf Rel hstep rem p2 curEnd c' fs' m' (by omega) he hp2_le hrel'
    · rw [flatLoopOn_done _ _ _ _ _ _ _ hpos, subSlice_nil bs (by omega)]
      simp only [List.length_nil, mergeFieldsLoop, Except.toOption, Option.some.injEq, Prod.mk.injEq]
      exact ⟨by simp, fun c' fs' ⟨hc, hfs⟩ => ⟨m, rfl, hc ▸ hfs ▸ hrel⟩⟩

private theorem flatCtx_equiv {M : Type} {rk ctx cli pos curEnd : Nat} {bs : Bytes} {mf : MergeFn M}
    (Rel : Nat → FlatStore → M → Prop) {fs0 : FlatStore} {m0 : M}
    (he : curEnd ≤ bs.length) (hpos : pos ≤ curEnd) (hrel0 : Rel cli fs0 m0)
    (hmf : ∀ m t wt b d m' r, (mf m t wt b d).toOption = some (m', r) → r.length ≤ b.length)
    (hstep : ∀ c p1 curEnd tagBV wt fs m, curEnd ≤ bs.length → p1 ≤ curEnd →
      1 ≤ tagBV.toNat → tagBV.toNat < 2 ^ 29 → Rel c fs m →
      StepEquiv bs curEnd Rel (flatFieldStep (flatCtx rk bs) bs ctx c p1 curEnd tagBV wt fs)
        (mf m tagBV wt (subSlice bs p1 curEnd) (ctxDepth ctx)).toOption) :
    LoopEquiv bs pos curEnd mf (ctxDepth ctx) m0 Rel (flatCtx (rk + 1) bs ctx cli pos curEnd fs0) :=
  flatLoopOn_equiv (flatCtx rk bs) bs ctx (ctxDepth ctx) mf hmf Rel hstep
    (curEnd - pos) pos curEnd cli fs0 m0 le_rfl he hpos hrel0

private theorem mergeFieldsLoop_sim {A B : Type} (mfA : MergeFn A)
    (hmfA : ∀ a t wt s d a' r, (mfA a t wt s d).toOption = some (a', r) → r.length ≤ s.length)
    (mfB : MergeFn B)
    (hmfB : ∀ b t wt s d b' r, (mfB b t wt s d).toOption = some (b', r) → r.length ≤ s.length)
    (R : A → B → Prop)
    (hstep : ∀ a b t wt s d, R a b → PairSim R (mfA a t wt s d).toOption (mfB b t wt s d).toOption) :
    ∀ (rem : Nat) (s : Bytes), s.length ≤ rem → ∀ (a : A) (b : B) (d : Nat), R a b →
      OptSim R (mergeFieldsLoop mfA s.length a s d).toOption (mergeFieldsLoop mfB s.length b s d).toOption
  | 0, s, hs, a, b, _, hr => by
    obtain rfl : s = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp only [OptSim, List.length_nil, mergeFieldsLoop, Except.toOption, Option.some.injEq]
    exact ⟨by simp, fun _ ha => ⟨b, rfl, ha ▸ hr⟩⟩
  | _ + 1, [], _, a, b, _, hr => by
    simp only [OptSim, List.length_nil, mergeFieldsLoop, Except.toOption, Option.some.injEq]
    exact ⟨by simp, fun _ ha => ⟨b, rfl, ha ▸ hr⟩⟩
  | rem + 1, x :: tl, hs, a, b, d, hr => by
    rw [mergeFieldsLoop_unroll mfA hmfA a x tl d, mergeFieldsLoop_unroll mfB hmfB b x tl d]
    cases hdk : (decodeKey (x :: tl)).toOption with
    | none => exact ⟨by simp, fun _ h => by cases h⟩
    | some pr =>
      rcases pr with ⟨⟨t, wt⟩, rest⟩; have hr_lt := decodeKey_length_lt hdk; dsimp only
      obtain ⟨hnone, hsome⟩ := hstep a b t wt rest d hr
      cases hma : (mfA a t wt rest d).toOption with
      | none => rw [hnone.mp hma]; exact ⟨by simp, fun _ h => by cases h⟩
      | some pa =>
        rcases pa with ⟨a', rest'⟩; have hr'_le := hmfA a t wt rest d a' rest' hma
        obtain ⟨b', hmb, hr'⟩ := hsome a' rest' hma; rw [hmb]
        exact mergeFieldsLoop_sim mfA hmfA mfB hmfB R hstep rem rest' (by simp at hs hr_lt; omega) a' b' d hr'

private theorem step_skip {M : Type} {bs : Bytes} {c p1 curEnd d : Nat} {tagBV : BitVec 32} {wt : WireType}
    {fs : FlatStore} {m : M} {Rel : Nat → FlatStore → M → Prop}
    (he : curEnd ≤ bs.length) (hp1 : p1 ≤ curEnd) (hrel : Rel c fs m) :
    StepEquiv bs curEnd Rel
      (match (skipField wt tagBV (subSlice bs p1 curEnd) d).toOption with
       | none => none
       | some rest' => let p2 := curEnd - rest'.length; if p1 ≤ p2 then some (p2, c, fs) else none)
      (skipField wt tagBV (subSlice bs p1 curEnd) d >>= fun bs' => .ok (m, bs')).toOption := by
  rw [bind_ok_map]
  cases hsf : (skipField wt tagBV (subSlice bs p1 curEnd) d).toOption with
  | none => exact stepEquiv_none
  | some rest' =>
    obtain ⟨hp1_p2, hp2_le, hrest_eq⟩ := skipField_slice he hp1 hsf
    dsimp only [StepEquiv]; rw [ite_eq_left hp1_p2]
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
    exact ⟨by simp, fun p2 c' fs' ⟨hp, hc, hfs⟩ => ⟨m, ⟨rfl, hp ▸ hrest_eq⟩, hp ▸ hp2_le, hc ▸ hfs ▸ hrel⟩⟩

private theorem step_scalar {X M : Type} {bs : Bytes} {mode c tgt p1 curEnd : Nat} {wt : WireType}
    {fs : FlatStore} (mfX : WireType → Bytes → Except DecodeErr (X × Bytes)) (decX : BitVec 64 → X)
    (upd : X → M) {Rel : Nat → FlatStore → M → Prop} (he : curEnd ≤ bs.length) (hp1 : p1 ≤ curEnd)
    (hmfX : (mfX wt (subSlice bs p1 curEnd)).toOption =
      if wt == .varint then (decodeVarint (subSlice bs p1 curEnd)).toOption.map fun (v, r) => (decX v, r) else none)
    (hrel : ∀ valBV : BitVec 64, Rel c (applyScalarStore mode tgt valBV.toNat fs) (upd (decX valBV))) :
    StepEquiv bs curEnd Rel (flatVarStep bs mode tgt c p1 curEnd wt fs)
      (mfX wt (subSlice bs p1 curEnd) >>= fun x => .ok (upd x.1, x.2)).toOption := by
  unfold flatVarStep; rw [bind_ok_map, hmfX]
  by_cases hw : (wt == .varint) = true
  · simp only [hw, ↓reduceIte]
    cases hdv : (decodeVarint (subSlice bs p1 curEnd)).toOption with
    | none => exact stepEquiv_none
    | some pr =>
      rcases pr with ⟨valBV, rest'⟩; obtain ⟨hp1_p2, hp2_le, hrest_eq⟩ := decodeVarint_slice he hp1 hdv
      dsimp only [StepEquiv]; rw [ite_eq_left hp1_p2]
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
      exact ⟨by simp, fun p2 c' fs' ⟨hp, hc, hfs⟩ =>
        ⟨upd (decX valBV), ⟨rfl, hp ▸ hrest_eq⟩, hp ▸ hp2_le, hc ▸ hfs ▸ hrel valBV⟩⟩
  · simp only [hw, Bool.false_eq_true, ↓reduceIte, Option.map_none]; exact stepEquiv_none

private theorem step_u32 {M : Type} {bs : Bytes} {c tgt p1 curEnd : Nat} {wt : WireType} {fs : FlatStore}
    (upd : BitVec 32 → M) {Rel : Nat → FlatStore → M → Prop} (he : curEnd ≤ bs.length) (hp1 : p1 ≤ curEnd)
    (hrel : ∀ v : BitVec 64, Rel c { fs with slots := setSlot fs.slots tgt (v.toNat % 2 ^ 32) } (upd (v.truncate 32))) :
    StepEquiv bs curEnd Rel (flatVarStep bs 4 tgt c p1 curEnd wt fs)
      (mergeUint32 wt (subSlice bs p1 curEnd) >>= fun x => .ok (upd x.1, x.2)).toOption :=
  step_scalar mergeUint32 (·.truncate 32) upd he hp1 (mergeUint32_toOption wt _) hrel

private theorem step_u64 {M : Type} {bs : Bytes} {c tgt p1 curEnd : Nat} {wt : WireType} {fs : FlatStore}
    (upd : BitVec 64 → M) {Rel : Nat → FlatStore → M → Prop} (he : curEnd ≤ bs.length) (hp1 : p1 ≤ curEnd)
    (hrel : ∀ v : BitVec 64, Rel c { fs with slots := setSlot fs.slots tgt v.toNat } (upd v)) :
    StepEquiv bs curEnd Rel (flatVarStep bs 5 tgt c p1 curEnd wt fs)
      (mergeUint64 wt (subSlice bs p1 curEnd) >>= fun x => .ok (upd x.1, x.2)).toOption :=
  step_scalar mergeUint64 id upd he hp1
    (by rw [mergeUint64_toOption]; split_ifs <;> cases (decodeVarint (subSlice bs p1 curEnd)).toOption <;> rfl) hrel

private theorem step_bool {M : Type} {bs : Bytes} {c tgt p1 curEnd : Nat} {wt : WireType} {fs : FlatStore}
    (upd : Bool → M) {Rel : Nat → FlatStore → M → Prop} (he : curEnd ≤ bs.length) (hp1 : p1 ≤ curEnd)
    (hrel : ∀ v : BitVec 64, Rel c { fs with slots := setSlot fs.slots tgt (if v.toNat = 0 then 0 else 1) } (upd (v != 0#64))) :
    StepEquiv bs curEnd Rel (flatVarStep bs 6 tgt c p1 curEnd wt fs)
      (mergeBool wt (subSlice bs p1 curEnd) >>= fun x => .ok (upd x.1, x.2)).toOption :=
  step_scalar mergeBool (· != 0#64) upd he hp1 (mergeBool_toOption wt _) hrel

private theorem step_lenDelim {A M : Type} {bs : Bytes} {p1 curEnd : Nat} {wt : WireType}
    (kL : Nat → Nat → Option (Nat × FlatStore)) (kR : Bytes → Option A) (upd : A → M)
    {Rel : Nat → FlatStore → M → Prop} (he : curEnd ≤ bs.length) (hp1 : p1 ≤ curEnd)
    (hk : ∀ p0 val, p0 + val ≤ curEnd →
      (kL p0 val = none ↔ kR (subSlice bs p0 (p0 + val)) = none) ∧
      ∀ c' fs', kL p0 val = some (c', fs') → ∃ a, kR (subSlice bs p0 (p0 + val)) = some a ∧ Rel c' fs' (upd a)) :
    StepEquiv bs curEnd Rel (flatLenStep bs p1 curEnd wt kL)
      (if wt == .lengthDelimited then match (decodeVarint (subSlice bs p1 curEnd)).toOption with
        | none => none
        | some (lenBV, r0) =>
          if r0.length < lenBV.toNat then none
          else (kR (r0.take lenBV.toNat)).map fun a => (upd a, r0.drop lenBV.toNat)
      else none) := by
  unfold flatLenStep; by_cases hw : (wt == .lengthDelimited) = true
  · simp only [hw, ↓reduceIte]
    cases hdv : (decodeVarint (subSlice bs p1 curEnd)).toOption with
    | none => exact stepEquiv_none
    | some pr =>
      rcases pr with ⟨lenBV, r0⟩; obtain ⟨hp1_p0, _, hr0_eq⟩ := decodeVarint_slice he hp1 hdv
      set p0 := curEnd - r0.length; have hr0_len : r0.length = curEnd - p0 := by rw [hr0_eq, subSlice_length he]
      dsimp only; by_cases hlt : curEnd - p0 < lenBV.toNat
      · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; exact stepEquiv_none
      · rw [ite_eq_left ⟨hp1_p0, by omega⟩, ite_eq_right (by omega),
          show r0.take lenBV.toNat = subSlice bs p0 (p0 + lenBV.toNat) by rw [hr0_eq, subSlice_take_sub (by omega)],
          show r0.drop lenBV.toNat = subSlice bs (p0 + lenBV.toNat) curEnd by rw [hr0_eq, subSlice_drop]]
        obtain ⟨hkn, hks⟩ := hk p0 lenBV.toNat (by omega)
        cases hl : kL p0 lenBV.toNat with
        | none => rw [hkn.mp hl]; exact stepEquiv_none
        | some pr1 =>
          rcases pr1 with ⟨c1, fs1⟩; obtain ⟨a, ha, hrel1⟩ := hks c1 fs1 hl
          rw [ha]; dsimp only [StepEquiv]; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
          exact ⟨by simp, fun p2 c' fs' ⟨hp, hc, hfs⟩ => ⟨upd a, ⟨rfl, hp ▸ rfl⟩, by omega, hc ▸ hfs ▸ hrel1⟩⟩
  · simp only [hw, Bool.false_eq_true, ↓reduceIte]; exact stepEquiv_none

private theorem step_bytes_gen {A M : Type} {bs : Bytes} {c p1 curEnd : Nat} {wt : WireType}
    (f : Bytes → A) (kFS : Nat → Nat → FlatStore) (upd : A → M) {Rel : Nat → FlatStore → M → Prop}
    (he : curEnd ≤ bs.length) (hp1 : p1 ≤ curEnd)
    (hrel : ∀ p0 val, p0 + val ≤ bs.length → Rel c (kFS p0 val) (upd (f ((⟨p0, val⟩ : SliceRef).bytes bs)))) :
    StepEquiv bs curEnd Rel (flatLenStep bs p1 curEnd wt fun p2 val => some (c, kFS p2 val))
      ((mergeBytes wt (subSlice bs p1 curEnd)).toOption.map fun x => (upd (f x.1), x.2)) := by
  have hrhs :
      ((mergeBytes wt (subSlice bs p1 curEnd)).toOption.map fun x => (upd (f x.1), x.2)) =
      if wt == .lengthDelimited then match (decodeVarint (subSlice bs p1 curEnd)).toOption with
        | none => none
        | some (lenBV, r0) =>
          if r0.length < lenBV.toNat then none else some (upd (f (r0.take lenBV.toNat)), r0.drop lenBV.toNat)
      else none := by
    rw [mergeBytes_toOption]; split_ifs <;> try rfl
    rcases (decodeVarint (subSlice bs p1 curEnd)).toOption with _ | ⟨_, _⟩ <;> try rfl
    dsimp only; split_ifs <;> rfl
  rw [hrhs]
  exact step_lenDelim _ (fun b => some (f b)) upd he hp1 fun p0 val hp0v =>
    ⟨by simp, fun _ _ h => by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨_, rfl, by rw [subSlice_eq_sliceRef]; exact hrel p0 val (le_trans hp0v he)⟩⟩

private theorem step_bytes {M : Type} {bs : Bytes} {c tgt p1 curEnd : Nat} {wt : WireType} {fs : FlatStore}
    (upd : Bytes → M) {Rel : Nat → FlatStore → M → Prop} (he : curEnd ≤ bs.length) (hp1 : p1 ≤ curEnd)
    (hrel : ∀ p0 val, p0 + val ≤ bs.length → Rel c (applyBytesStore tgt p0 val fs) (upd ((⟨p0, val⟩ : SliceRef).bytes bs))) :
    StepEquiv bs curEnd Rel (flatLenStep bs p1 curEnd wt fun p2 val => some (c, applyBytesStore tgt p2 val fs))
      (mergeBytes wt (subSlice bs p1 curEnd) >>= fun x => .ok (upd x.1, x.2)).toOption := by
  rw [bind_ok_map]; exact step_bytes_gen id (fun p2 val => applyBytesStore tgt p2 val fs) upd he hp1 hrel

private theorem step_repBytes {M : Type} {bs : Bytes} {c tgt p1 curEnd : Nat} {wt : WireType}
    {fs : FlatStore} {vals : List Bytes} (upd : List Bytes → M) {Rel : Nat → FlatStore → M → Prop}
    (he : curEnd ≤ bs.length) (hp1 : p1 ≤ curEnd)
    (hrel : ∀ p0 val, p0 + val ≤ bs.length →
      Rel c (applyRepBytesStore tgt p0 val fs) (upd (vals ++ [(⟨p0, val⟩ : SliceRef).bytes bs]))) :
    StepEquiv bs curEnd Rel (flatLenStep bs p1 curEnd wt fun p2 val => some (c, applyRepBytesStore tgt p2 val fs))
      (mergeRepeatedBytes wt vals (subSlice bs p1 curEnd) >>= fun x => .ok (upd x.1, x.2)).toOption := by
  unfold mergeRepeatedBytes; rw [bind_ok_map, bind_ok_map, Option.map_map]
  exact step_bytes_gen (fun b => vals ++ [b]) (fun p2 val => applyRepBytesStore tgt p2 val fs) upd he hp1 hrel

private theorem step_subMsg {C M : Type} (sub : SubFn) {bs : Bytes} {nextCtx nv c p1 curEnd childD : Nat}
    {wt : WireType} {fs : FlatStore} (childMf : MergeFn C) (m0 : C) (upd : C → M)
    {Rel : Nat → FlatStore → M → Prop} (he : curEnd ≤ bs.length) (hp1 : p1 ≤ curEnd)
    (hchild : ∀ p0 val, p0 + val ≤ curEnd →
      let (cli1, fs1) := enterSubStore nextCtx nv c fs
      LoopEquiv bs p0 (p0 + val) childMf childD m0 (fun cli2 fs2 v => Rel cli2 fs2 (upd v))
        (sub nextCtx cli1 p0 (p0 + val) fs1)) :
    StepEquiv bs curEnd Rel
      (flatLenStep bs p1 curEnd wt fun p2 val =>
        let (cli1, fs1) := enterSubStore nextCtx nv c fs; sub nextCtx cli1 p2 (p2 + val) fs1)
      ((mergeMessage childMf wt m0 (subSlice bs p1 curEnd) (childD + 1)).toOption.map fun x => (upd x.1, x.2)) := by
  have hrhs :
      ((mergeMessage childMf wt m0 (subSlice bs p1 curEnd) (childD + 1)).toOption.map fun x => (upd x.1, x.2)) =
      if wt == .lengthDelimited then match (decodeVarint (subSlice bs p1 curEnd)).toOption with
        | none => none
        | some (lenBV, r0) =>
          if r0.length < lenBV.toNat then none
          else ((mergeFieldsLoop childMf (r0.take lenBV.toNat).length m0
            (r0.take lenBV.toNat) childD).toOption).map fun a => (upd a, r0.drop lenBV.toNat)
      else none := by
    rw [mergeMessage_toOption]; split_ifs <;> try rfl
    rcases (decodeVarint (subSlice bs p1 curEnd)).toOption with _ | ⟨lenBV, r0⟩ <;> try rfl
    dsimp only; split_ifs <;> try rfl
    rw [Option.map_map]; rfl
  rw [hrhs]; exact step_lenDelim _ (fun s => (mergeFieldsLoop childMf s.length m0 s childD).toOption) upd he hp1 hchild

private theorem optMsg_bind_toOption {C M : Type} [Inhabited C] (mf : MergeFn C) (wt : WireType)
    (opt : Option C) (s : Bytes) (d : Nat) (upd : Option C → M) :
    (mergeOptMessage mf wt opt s d >>= fun x => .ok (upd x.1, x.2)).toOption =
      (mergeMessage mf wt (opt.getD default) s d).toOption.map fun x => (upd (some x.1), x.2) := by
  unfold mergeOptMessage; rw [bind_ok_map, bind_ok_map, Option.map_map]; rfl

private theorem repMsg_bind_toOption {C M : Type} [Inhabited C] (mf : MergeFn C) (wt : WireType)
    (ms : List C) (s : Bytes) (d : Nat) (upd : List C → M) :
    (mergeRepeatedMessage mf wt ms s d >>= fun x => .ok (upd x.1, x.2)).toOption =
      (mergeMessage mf wt default s d).toOption.map fun x => (upd (ms ++ [x.1]), x.2) := by
  unfold mergeRepeatedMessage; rw [bind_ok_map, bind_ok_map, Option.map_map]; rfl

private theorem step_optSub_flag {C M : Type} [Inhabited C] (sub : SubFn) {bs : Bytes}
    {nextCtx flagSlot c p1 ce childD : Nat} {wt : WireType} {fs : FlatStore}
    (childMf : MergeFn C) (opt : Option C) (upd : Option C → M)
    {Rel : Nat → FlatStore → M → Prop} {ChildPost : Nat → FlatStore → C → Prop}
    (Out : Nat → Prop) (he : ce ≤ bs.length) (hp1 : p1 ≤ ce)
    (hchild : ∀ p0 val, p0 + val ≤ bs.length → p0 ≤ p0 + val →
      LoopEquiv bs p0 (p0 + val) childMf childD (opt.getD default) ChildPost
        (sub nextCtx c p0 (p0 + val) { fs with slots := setSlot fs.slots flagSlot 1 }))
    (hout_cp : ∀ cli2 fs2 v, ChildPost cli2 fs2 v → ∀ k, Out k → fs2.slots k = setSlot fs.slots flagSlot 1 k)
    (hpost : ∀ cli2 fs2 v, ChildPost cli2 fs2 v → fs2.slots flagSlot = 1 →
      (∀ k, Out k → k ≠ flagSlot → fs2.slots k = fs.slots k) → Rel cli2 fs2 (upd (some v)))
    (henter : enterSubStore nextCtx 0 c fs = (c, { fs with slots := setSlot fs.slots flagSlot 1 }) := by rfl)
    (hflag : Out flagSlot := by decide) :
    StepEquiv bs ce Rel
      (flatLenStep bs p1 ce wt fun p2 val =>
        let (cli1, fs1) := enterSubStore nextCtx 0 c fs; sub nextCtx cli1 p2 (p2 + val) fs1)
      (mergeOptMessage childMf wt opt (subSlice bs p1 ce) (childD + 1) >>= fun x => .ok (upd x.1, x.2)).toOption := by
  rw [optMsg_bind_toOption]
  refine step_subMsg sub childMf (opt.getD default) (fun v => upd (some v)) he hp1 fun p0 val hp0v => ?_
  rw [henter]; obtain ⟨hn, hs⟩ := hchild p0 val (le_trans hp0v he) (Nat.le_add_right p0 val)
  refine ⟨hn, fun cli2 fs2 hsub => ?_⟩; obtain ⟨v, hmv, hcp⟩ := hs cli2 fs2 hsub
  exact ⟨v, hmv, hpost cli2 fs2 v hcp (by rw [hout_cp cli2 fs2 v hcp flagSlot hflag]; simp)
    fun k ho hne => by rw [hout_cp cli2 fs2 v hcp k ho, setSlot_apply, ite_eq_right hne]⟩

/-! ### 4.3 Leaf & Rank-1/2 Contexts (`ctx = 4, 5, 13, 11, 12, 8, 9, 10`) -/

local macro "dispatch_mf" mf:ident : tactic =>
  `(tactic| (unfold $mf; simp only [tag_beq_lit, decide_eq_true_eq]
             split_ifs <;> (unfold flatFieldStep; conv => arg 4; simp +decide only [schemaOf, *, ↓reduceIte])))
local macro "arm_sc" st:ident f:term "," body:tactic : tactic =>
  `(tactic| (refine $st $f (by assumption) (by assumption) fun _ => ?_; $body))
local macro "arm_by" st:ident f:term "," body:tactic : tactic =>
  `(tactic| (refine $st $f (by assumption) (by assumption) fun _ _ _ => ?_; $body))

private theorem flatCtx_params (bs : Bytes) {rk ctx s1 s2 cli pos curEnd : Nat} (fs0 : FlatStore)
    (m0 : ChainParamsPB) (hctx : (ctx = 4 ∧ s1 = 7 ∧ s2 = 8) ∨ (ctx = 5 ∧ s1 = 17 ∧ s2 = 18))
    (he : curEnd ≤ bs.length) (hpos : pos ≤ curEnd) (hm0 : m0 = ⟨bv32 fs0.slots s1, bv32 fs0.slots s2⟩) :
    LoopEquiv bs pos curEnd ChainParamsPB.mergeField (ctxDepth ctx) m0
      (fun c fs m => c = cli ∧ m = ⟨bv32 fs.slots s1, bv32 fs.slots s2⟩ ∧
        SameLists fs fs0 ∧ SlotEq (fun k => k ≠ s1 ∧ k ≠ s2) fs fs0)
      (flatCtx (rk + 1) bs ctx cli pos curEnd fs0) := by
  refine flatCtx_equiv _ he hpos ⟨rfl, hm0, .refl _, fun _ _ => rfl⟩
    (fun _ _ _ _ _ _ _ h => by unfold ChainParamsPB.mergeField at h; close_mf_len h)
    fun c p1 ce tagBV wt fs m hce hp1 _ _ ⟨hc, hm_eq, hsl, hout⟩ => ?_
  subst c; have hs12 : s1 ≠ s2 := by rcases hctx with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> decide
  have hsc : schemaOf ctx cli (fs.slots 81) tagBV.toNat =
      if tagBV.toNat = 1 then .scalar 4 s1 else if tagBV.toNat = 2 then .scalar 4 s2 else .skip := by
    rcases hctx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> rfl
  unfold ChainParamsPB.mergeField; simp only [tag_beq_lit, decide_eq_true_eq]
  split_ifs <;> (unfold flatFieldStep; rw [hsc]; conv => arg 4; simp +decide only [*, ↓reduceIte])
  · arm_sc step_u32 (fun v => { m with maxJump := v }),
      exact ⟨rfl, by rw [hm_eq]; simp only [bv32, setSlot_apply, ↓reduceIte, hs12.symm, bv32_mod_eq_truncate],
        hsl, fun k hk => setSlot_frame hk.1 (hout k hk)⟩
  · arm_sc step_u32 (fun v => { m with maxOooKeys := v }),
      exact ⟨rfl, by rw [hm_eq]; simp only [bv32, setSlot_apply, ↓reduceIte, hs12, bv32_mod_eq_truncate],
        hsl, fun k hk => setSlot_frame hk.2 (hout k hk)⟩
  · exact step_skip hce hp1 ⟨rfl, hm_eq, hsl, hout⟩

private theorem flatCtx_auth (bs : Bytes) {cli pos curEnd : Nat} (fs0 : FlatStore)
    (m0 : ProtoAuthenticator) (he : curEnd ≤ bs.length) (hpos : pos ≤ curEnd)
    (hm0 : m0 = ⟨slB bs fs0.slots 85 86, slB bs fs0.slots 87 88⟩) :
    LoopEquiv bs pos curEnd ProtoAuthenticator.mergeField 96 m0
      (fun c fs m => c = cli ∧ m = ⟨slB bs fs.slots 85 86, slB bs fs.slots 87 88⟩ ∧
        SameLists fs fs0 ∧ SlotEq (fun k => k < 85 ∨ 88 < k) fs fs0)
      (flatCtx 1 bs 13 cli pos curEnd fs0) := by
  refine flatCtx_equiv (ctx := 13) _ he hpos ⟨rfl, hm0, .refl _, fun _ _ => rfl⟩
    (fun _ _ _ _ _ _ _ h => by unfold ProtoAuthenticator.mergeField at h; close_mf_len h)
    fun c p1 ce tagBV wt fs m hce hp1 _ _ ⟨hc, hm_eq, hsl, hout⟩ => ?_
  subst c; dispatch_mf ProtoAuthenticator.mergeField
  · arm_by step_bytes (fun v => { m with rootKey := v }),
      exact ⟨rfl, by rw [hm_eq]; dsimp only [slB, applyBytesStore]; simp +decide only [setSlot_apply, ↓reduceIte],
        hsl, fun k hk => bytesStore_frame (by omega) (by omega) (hout k hk)⟩
  · arm_by step_bytes (fun v => { m with macKey := v }),
      exact ⟨rfl, by rw [hm_eq]; dsimp only [slB, applyBytesStore]; simp +decide only [setSlot_apply, ↓reduceIte],
        hsl, fun k hk => bytesStore_frame (by omega) (by omega) (hout k hk)⟩
  · exact step_skip hce hp1 ⟨rfl, hm_eq, hsl, hout⟩

private theorem flatCtx_polyEnc (bs : Bytes) {cli pos curEnd : Nat} (fs0 : FlatStore)
    (m0 : PolynomialEncoder) (he : curEnd ≤ bs.length) (hpos : pos ≤ curEnd)
    (hm0 : m0 = ⟨bv32 fs0.slots 96, fs0.encPtsRev.reverse.map (·.bytes bs), fs0.encPolysRev.reverse.map (·.bytes bs)⟩) :
    LoopEquiv bs pos curEnd PolynomialEncoder.mergeField 97 m0
      (fun c fs m => c = cli ∧
        m = ⟨bv32 fs.slots 96, fs.encPtsRev.reverse.map (·.bytes bs), fs.encPolysRev.reverse.map (·.bytes bs)⟩ ∧
        fs.decPtsRev = fs0.decPtsRev ∧ SlotEq (· ≠ 96) fs fs0)
      (flatCtx 2 bs 11 cli pos curEnd fs0) := by
  refine flatCtx_equiv (ctx := 11) _ he hpos ⟨rfl, hm0, rfl, fun _ _ => rfl⟩
    (fun _ _ _ _ _ _ _ h => by unfold PolynomialEncoder.mergeField at h; close_mf_len h)
    fun c p1 ce tagBV wt fs m hce hp1 _ _ ⟨hc, hm_eq, hd1, hout⟩ => ?_
  subst c; dispatch_mf PolynomialEncoder.mergeField
  · arm_sc step_u32 (fun v => { m with idx := v }),
      exact ⟨rfl, by rw [hm_eq]; simp only [bv32, setSlot_apply, ↓reduceIte, bv32_mod_eq_truncate],
        hd1, fun k hk => setSlot_frame hk (hout k hk)⟩
  · arm_by step_repBytes (fun v => { m with pts := v }),
      exact ⟨rfl, by rw [hm_eq]; dsimp only [applyRepBytesStore]; simp [List.reverse_cons], hd1, hout⟩
  · arm_by step_repBytes (fun v => { m with polys := v }),
      exact ⟨rfl, by rw [hm_eq]; dsimp only [applyRepBytesStore]; simp [List.reverse_cons], hd1, hout⟩
  · exact step_skip hce hp1 ⟨rfl, hm_eq, hd1, hout⟩

private theorem flatCtx_polyDec (bs : Bytes) {cli pos curEnd : Nat} (fs0 : FlatStore)
    (m0 : PolynomialDecoder) (he : curEnd ≤ bs.length) (hpos : pos ≤ curEnd)
    (hm0 : m0 = ⟨bv32 fs0.slots 100, bv32 fs0.slots 101,
      fs0.decPtsRev.reverse.map (·.bytes bs), decide (fs0.slots 103 = 1)⟩) :
    LoopEquiv bs pos curEnd PolynomialDecoder.mergeField 97 m0
      (fun c fs m => c = cli ∧
        m = ⟨bv32 fs.slots 100, bv32 fs.slots 101, fs.decPtsRev.reverse.map (·.bytes bs), decide (fs.slots 103 = 1)⟩ ∧
        fs.encPtsRev = fs0.encPtsRev ∧ fs.encPolysRev = fs0.encPolysRev ∧
        SlotEq (fun k => k ≠ 100 ∧ k ≠ 101 ∧ k ≠ 103) fs fs0)
      (flatCtx 2 bs 12 cli pos curEnd fs0) := by
  refine flatCtx_equiv (ctx := 12) _ he hpos ⟨rfl, hm0, rfl, rfl, fun _ _ => rfl⟩
    (fun _ _ _ _ _ _ _ h => by unfold PolynomialDecoder.mergeField at h; close_mf_len h)
    fun c p1 ce tagBV wt fs m hce hp1 _ _ ⟨hc, hm_eq, he1, he2, hout⟩ => ?_
  subst c; dispatch_mf PolynomialDecoder.mergeField
  · arm_sc step_u32 (fun v => { m with ptsNeeded := v }),
      exact ⟨rfl, by rw [hm_eq]; simp +decide only [bv32, setSlot_apply, ↓reduceIte, bv32_mod_eq_truncate],
        he1, he2, fun k hk => setSlot_frame hk.1 (hout k hk)⟩
  · arm_sc step_u32 (fun v => { m with polys := v }),
      exact ⟨rfl, by rw [hm_eq]; simp +decide only [bv32, setSlot_apply, ↓reduceIte, bv32_mod_eq_truncate],
        he1, he2, fun k hk => setSlot_frame hk.2.1 (hout k hk)⟩
  · arm_by step_repBytes (fun v => { m with pts := v }),
      exact ⟨rfl, by rw [hm_eq]; dsimp only [applyRepBytesStore]; simp [List.reverse_cons], he1, he2, hout⟩
  · arm_sc step_bool (fun v => { m with isComplete := v }),
      exact ⟨rfl, by rw [hm_eq]; simp +decide only [bv32, setSlot_apply, ↓reduceIte, bool_slot_eq_bne],
        he1, he2, fun k hk => setSlot_frame hk.2.2 (hout k hk)⟩
  · exact step_skip hce hp1 ⟨rfl, hm_eq, he1, he2, hout⟩

private theorem flatCtx_dir (bs : Bytes) {ctx base cli pos curEnd : Nat} (fs0 : FlatStore)
    (m0 : EpochDirectionPB)
    (hctx : (ctx = 8 ∧ base = 20 + 12 * cli) ∨ (ctx = 9 ∧ base = 26 + 12 * cli))
    (he : curEnd ≤ bs.length) (hpos : pos ≤ curEnd)
    (hm0 : m0 = ⟨bv32 fs0.slots (base + 1), slB bs fs0.slots (base + 2) (base + 3),
      slB bs fs0.slots (base + 4) (base + 5)⟩) :
    LoopEquiv bs pos curEnd EpochDirectionPB.mergeField 97 m0
      (fun c fs m => c = cli ∧
        m = ⟨bv32 fs.slots (base + 1), slB bs fs.slots (base + 2) (base + 3),
          slB bs fs.slots (base + 4) (base + 5)⟩ ∧
        SameLists fs fs0 ∧ SlotEq (fun k => k ≤ base ∨ base + 5 < k) fs fs0)
      (flatCtx 2 bs ctx cli pos curEnd fs0) := by
  rw [show (97 : Nat) = ctxDepth ctx by rcases hctx with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl]
  refine flatCtx_equiv _ he hpos ⟨rfl, hm0, .refl _, fun _ _ => rfl⟩
    (fun _ _ _ _ _ _ _ h => by unfold EpochDirectionPB.mergeField at h; close_mf_len h)
    fun c p1 ce tagBV wt fs m hce hp1 _ _ ⟨hc, hm_eq, hsl, hout⟩ => ?_
  subst c
  have hsc : schemaOf ctx cli (fs.slots 81) tagBV.toNat =
      if tagBV.toNat = 1 then .scalar 4 (base + 1)
      else if tagBV.toNat = 2 then .bytes (base + 2)
      else if tagBV.toNat = 3 then .bytes (base + 4) else .skip := by
    rcases hctx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  unfold EpochDirectionPB.mergeField; simp only [tag_beq_lit, decide_eq_true_eq]
  split_ifs <;> (unfold flatFieldStep; rw [hsc]; conv => arg 4; simp +decide only [*, ↓reduceIte])
  · arm_sc step_u32 (fun v => { m with ctr := v }),
      exact ⟨rfl, by rw [hm_eq]; dsimp only [bv32, slB]
                     simp (discharger := omega) only [setSlot_apply, ↓reduceIte, ite_eq_right, bv32_mod_eq_truncate],
        hsl, fun k hk => setSlot_frame (by omega) (hout k hk)⟩
  · arm_by step_bytes (fun v => { m with next := v }),
      exact ⟨rfl, by rw [hm_eq]; dsimp only [bv32, slB, applyBytesStore]
                     simp (discharger := omega) only [setSlot_apply, ↓reduceIte, ite_eq_right],
        hsl, fun k hk => bytesStore_frame (by omega) (by omega) (hout k hk)⟩
  · arm_by step_bytes (fun v => { m with prev := v }),
      exact ⟨rfl, by rw [hm_eq]; dsimp only [bv32, slB, applyBytesStore]
                     simp (discharger := omega) only [setSlot_apply, ↓reduceIte, ite_eq_right],
        hsl, fun k hk => bytesStore_frame (by omega) (by omega) (hout k hk)⟩
  · exact step_skip hce hp1 ⟨rfl, hm_eq, hsl, hout⟩

/-! ### 4.4 `GenUC` (`ctx = 10`) & Mid-Level Contexts (`ctx = 6, 1, 2`) -/
structure GenUC where
  epoch : BitVec 64 := 0#64
  auth  : Option ProtoAuthenticator := none
  b3    : Bytes := []
  b4    : Bytes := []
  b5    : Bytes := []
  deriving Inhabited
def GenUC.mergeField (mb : Nat) (m : GenUC) (tag : BitVec 32) (wt : WireType)
    (bs : Bytes) (depth : Nat) : Except DecodeErr (GenUC × Bytes) := do
  if tag == 1#32 then let (v, bs') ← mergeUint64 wt bs; .ok ({ m with epoch := v }, bs')
  else if tag == 2#32 then
    let (v, bs') ← mergeOptMessage ProtoAuthenticator.mergeField wt m.auth bs depth
    .ok ({ m with auth := v }, bs')
  else if tag == 3#32 && decide (3 ≤ mb) then let (v, bs') ← mergeBytes wt bs; .ok ({ m with b3 := v }, bs')
  else if tag == 4#32 && decide (4 ≤ mb) then let (v, bs') ← mergeBytes wt bs; .ok ({ m with b4 := v }, bs')
  else if tag == 5#32 && decide (5 ≤ mb) then let (v, bs') ← mergeBytes wt bs; .ok ({ m with b5 := v }, bs')
  else let bs' ← skipField wt tag bs depth; .ok (m, bs')
def GenUC.encodeRaw (m : GenUC) : Bytes :=
  encodeUint64Field 1#32 m.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 m.auth ++
    encodeBytesField 3#32 m.b3 ++ encodeBytesField 4#32 m.b4 ++ encodeBytesField 5#32 m.b5
private theorem genUC_mf_len_le (mb : Nat) :
    ∀ m t wt b d m' r, (GenUC.mergeField mb m t wt b d).toOption = some (m', r) → r.length ≤ b.length :=
  fun _ _ _ _ _ _ _ h => by unfold GenUC.mergeField at h; close_mf_len h
def genUCOfSlots (bs : Bytes) (sl : Nat → Nat) : GenUC :=
  { epoch := bv64 sl 83, auth := if sl 84 = 1 then some ⟨slB bs sl 85 86, slB bs sl 87 88⟩ else none,
    b3 := slB bs sl 89 90, b4 := slB bs sl 91 92, b5 := slB bs sl 93 94 }
private theorem genUCOfSlots_congr (bs : Bytes) {sl1 sl2 : Nat → Nat}
    (h : ∀ k, 83 ≤ k → k ≤ 94 → sl1 k = sl2 k) : genUCOfSlots bs sl1 = genUCOfSlots bs sl2 := by
  unfold genUCOfSlots bv64 slB; simp (discharger := decide) only [h]
private theorem flatCtx_genUC (bs : Bytes) {cli pos curEnd : Nat} (fs0 : FlatStore) (m0 : GenUC)
    (he : curEnd ≤ bs.length) (hpos : pos ≤ curEnd)
    (h84_z : fs0.slots 84 ≠ 1 → fs0.slots 86 = 0 ∧ fs0.slots 88 = 0) (hm0 : m0 = genUCOfSlots bs fs0.slots) :
    LoopEquiv bs pos curEnd (GenUC.mergeField (v1MaxBytesTag (fs0.slots 81))) 97 m0
      (fun c fs m => c = cli ∧ m = genUCOfSlots bs fs.slots ∧
        (fs.slots 84 ≠ 1 → fs.slots 86 = 0 ∧ fs.slots 88 = 0) ∧
        SameLists fs fs0 ∧ SlotEq (fun k => k < 83 ∨ 94 < k) fs fs0)
      (flatCtx 2 bs 10 cli pos curEnd fs0) := by
  refine flatCtx_equiv (ctx := 10) _ he hpos ⟨rfl, hm0, h84_z, .refl _, fun _ _ => rfl⟩
    (genUC_mf_len_le _) fun c p1 ce tagBV wt fs m hce hp1 _ _ ⟨hc, hm_eq, hz84, hsl, hout⟩ => ?_
  subst c; have h81 : fs.slots 81 = fs0.slots 81 := hout 81 (Or.inl (by decide))
  unfold GenUC.mergeField; simp only [tag_beq_lit, Bool.and_eq_true, decide_eq_true_eq]
  split_ifs <;> (unfold flatFieldStep; conv => arg 4; simp +decide only [schemaOf, h81, *, ↓reduceIte])
  · arm_sc step_u64 (fun v => { m with epoch := v }),
      exact ⟨rfl, by rw [hm_eq]; unfold genUCOfSlots bv64 slB
                     simp +decide only [setSlot_apply, ↓reduceIte, BitVec.ofNat_toNat, BitVec.setWidth_eq],
        by simp +decide only [setSlot_apply, ↓reduceIte]; exact hz84,
        hsl, fun k hk => setSlot_frame (by omega) (hout k hk)⟩
  · refine step_optSub_flag (flatCtx 1 bs) ProtoAuthenticator.mergeField m.auth
      (fun v => { m with auth := v }) (fun k => k < 85 ∨ 88 < k) (flagSlot := 84) (childD := 96)
      hce hp1 (fun p0 val hp0v hle => flatCtx_auth (cli := cli) bs { fs with slots := setSlot fs.slots 84 1 } _
        hp0v hle <| by
        rw [hm_eq]; unfold genUCOfSlots slB; simp +decide only [setSlot_apply, ↓reduceIte]
        by_cases h1 : fs.slots 84 = 1
        · simp [h1]
        · obtain ⟨z86, z88⟩ := hz84 h1
          rw [ite_eq_right h1, z86, z88, sliceRef_zero_bytes, sliceRef_zero_bytes]; rfl)
      (fun _ _ _ h => h.2.2.2) ?_
    rintro cli2 fs2 v ⟨rfl, hv_eq, ha_sl, _⟩ h84_2 uo
    exact ⟨rfl, by rw [hm_eq]; unfold genUCOfSlots bv64 slB; rw [h84_2, ite_eq_left rfl, hv_eq]
                   simp (discharger := omega) only [uo],
      fun hne => absurd h84_2 hne, ha_sl.trans hsl, fun k hk => (uo k (by omega) (by omega)).trans (hout k hk)⟩
  all_goals first
    | exact step_skip hce hp1 ⟨rfl, hm_eq, hz84, hsl, hout⟩
    | (first | refine step_bytes (fun v => { m with b3 := v }) hce hp1 fun _ _ _ => ?_
             | refine step_bytes (fun v => { m with b4 := v }) hce hp1 fun _ _ _ => ?_
             | refine step_bytes (fun v => { m with b5 := v }) hce hp1 fun _ _ _ => ?_;
       exact ⟨rfl, by rw [hm_eq]; unfold genUCOfSlots bv64 slB applyBytesStore; simp +decide only [setSlot_apply, ↓reduceIte],
         by dsimp only [applyBytesStore]; simp +decide only [setSlot_apply, ↓reduceIte]; exact hz84,
         hsl, fun k hk => bytesStore_frame (by omega) (by omega) (hout k hk)⟩)
private theorem readDirAt_congr {sl1 sl2 : Nat → Nat} {b : Nat}
    (h : ∀ k, b ≤ k → k ≤ b + 5 → sl1 k = sl2 k) : readDirAt sl1 b = readDirAt sl2 b := by
  unfold readDirAt; simp (discharger := omega) only [h]
private theorem readLinkAt_congr {sl1 sl2 : Nat → Nat} {b : Nat}
    (h : ∀ k, b ≤ k → k ≤ b + 11 → sl1 k = sl2 k) : readLinkAt sl1 b = readLinkAt sl2 b := by
  unfold readLinkAt
  rw [readDirAt_congr (fun k h1 h2 => h k h1 (by omega)), readDirAt_congr (fun k h1 h2 => h k (by omega) (by omega))]
private theorem dir_getD_eq (bs : Bytes) {sl : Nat → Nat} {d : Nat}
    (hz : sl d ≠ 1 → sl (d + 1) = 0 ∧ sl (d + 3) = 0 ∧ sl (d + 5) = 0) :
    ((readDirAt sl d).toOptPB bs).getD default =
      ⟨bv32 (setSlot sl d 1) (d + 1), slB bs (setSlot sl d 1) (d + 2) (d + 3),
        slB bs (setSlot sl d 1) (d + 4) (d + 5)⟩ := by
  unfold FlatDir.toOptPB readDirAt bv32 slB; simp (discharger := omega) only [setSlot_apply, ite_eq_right]
  by_cases h1 : sl d = 1
  · rw [ite_eq_left h1]; rfl
  · obtain ⟨z1, z3, z5⟩ := hz h1; rw [ite_eq_right h1, z1, z3, z5, sliceRef_zero_bytes, sliceRef_zero_bytes]; rfl
private theorem flatCtx_link (bs : Bytes) {cli pos curEnd : Nat} (fs0 : FlatStore) (m0 : ChainEpochPB)
    (he : curEnd ≤ bs.length) (hpos : pos ≤ curEnd)
    (hzS0 : fs0.slots (20 + 12 * cli) ≠ 1 →
      fs0.slots (20 + 12 * cli + 1) = 0 ∧ fs0.slots (20 + 12 * cli + 3) = 0 ∧ fs0.slots (20 + 12 * cli + 5) = 0)
    (hzR0 : fs0.slots (26 + 12 * cli) ≠ 1 →
      fs0.slots (26 + 12 * cli + 1) = 0 ∧ fs0.slots (26 + 12 * cli + 3) = 0 ∧ fs0.slots (26 + 12 * cli + 5) = 0)
    (hm0 : m0 = (readLinkAt fs0.slots (20 + 12 * cli)).toPB bs) :
    let b := 20 + 12 * cli
    LoopEquiv bs pos curEnd ChainEpochPB.mergeField 98 m0
      (fun c fs m => c = cli ∧ m = (readLinkAt fs.slots b).toPB bs ∧
        SameLists fs fs0 ∧ SlotEq (fun k => k < b ∨ b + 11 < k) fs fs0)
      (flatCtx 3 bs 6 cli pos curEnd fs0) := by
  set b := 20 + 12 * cli; have hb6 : b + 6 = 26 + 12 * cli := by omega
  have hzR0' : fs0.slots (b + 6) ≠ 1 →
      fs0.slots (b + 7) = 0 ∧ fs0.slots (b + 9) = 0 ∧ fs0.slots (b + 11) = 0 := fun h => by
    simpa [show 26 + 12 * cli + 1 = b + 7 by omega, show 26 + 12 * cli + 3 = b + 9 by omega,
      show 26 + 12 * cli + 5 = b + 11 by omega] using hzR0 (by rwa [← hb6])
  have hmain := flatCtx_equiv (ctx := 6) (mf := ChainEpochPB.mergeField)
    (fun c fs m => c = cli ∧ m = (readLinkAt fs.slots b).toPB bs ∧
      (fs.slots b ≠ 1 → fs.slots (b + 1) = 0 ∧ fs.slots (b + 3) = 0 ∧ fs.slots (b + 5) = 0) ∧
      (fs.slots (b + 6) ≠ 1 → fs.slots (b + 7) = 0 ∧ fs.slots (b + 9) = 0 ∧ fs.slots (b + 11) = 0) ∧
      SameLists fs fs0 ∧ SlotEq (fun k => k < b ∨ b + 11 < k) fs fs0)
    he hpos ⟨rfl, hm0, hzS0, hzR0', .refl _, fun _ _ => rfl⟩
    (fun _ _ _ _ _ _ _ h => by unfold ChainEpochPB.mergeField at h; close_mf_len h)
    fun c p1 ce tagBV wt fs m hce hp1 _ _ ⟨hc, hm_eq, hzS, hzR, hsl, hout⟩ => by
      subst c; dispatch_mf ChainEpochPB.mergeField
      · refine step_optSub_flag (flatCtx 2 bs) EpochDirectionPB.mergeField m.send
          (fun v => { m with send := v }) (fun k => k ≤ b ∨ b + 5 < k) (flagSlot := b) (childD := 97)
          hce hp1 (fun p0 val hp0v hle => flatCtx_dir (cli := cli) bs { fs with slots := setSlot fs.slots b 1 }
            (m.send.getD default) (Or.inl ⟨rfl, rfl⟩) hp0v hle
            (by rw [hm_eq]; exact dir_getD_eq bs hzS)) (fun _ _ _ h => h.2.2.2) ?_ (hflag := Or.inl le_rfl)
        rintro cli2 fs2 v ⟨hc2, hv_eq, hd_sl, _⟩ hb2 uo
        exact ⟨hc2,
          by rw [hm_eq]; unfold FlatLink.toPB readLinkAt
             rw [readDirAt_congr (b := b + 6) (fun k _ _ => uo k (Or.inr (by omega)) (by omega))]
             unfold FlatDir.toOptPB readDirAt; rw [hb2, ite_eq_left rfl, hv_eq],
          fun hne => absurd hb2 hne,
          by simp (discharger := omega) only [show ∀ k, b + 5 < k → fs2.slots k = fs.slots k from
               fun k hk => uo k (Or.inr hk) (by omega)]; exact hzR,
          hd_sl.trans hsl, fun k hk => (uo k (by omega) (by omega)).trans (hout k hk)⟩
      · refine step_optSub_flag (flatCtx 2 bs) EpochDirectionPB.mergeField m.recv
          (fun v => { m with recv := v }) (fun k => k ≤ b + 6 ∨ b + 6 + 5 < k)
          (flagSlot := b + 6) (childD := 97) hce hp1
          (fun p0 val hp0v hle => flatCtx_dir (cli := cli) bs { fs with slots := setSlot fs.slots (b + 6) 1 }
            (m.recv.getD default) (Or.inr ⟨rfl, hb6⟩) hp0v hle
            (by rw [hm_eq]; exact dir_getD_eq bs (by simpa [Nat.add_assoc] using hzR)))
          (fun _ _ _ h => h.2.2.2) ?_ (henter := by simp only [enterSubStore, ← hb6]) (hflag := Or.inl le_rfl)
        rintro cli2 fs2 v ⟨hc2, hv_eq, hd_sl, _⟩ hb2 uo
        exact ⟨hc2,
          by rw [hm_eq]; unfold FlatLink.toPB readLinkAt
             rw [readDirAt_congr (fun k _ _ => uo k (Or.inl (by omega)) (by omega))]
             unfold FlatDir.toOptPB readDirAt; rw [hb2, ite_eq_left rfl, hv_eq],
          by simp (discharger := omega) only [show ∀ k, k < b + 6 → fs2.slots k = fs.slots k from
               fun k hk => uo k (Or.inl (by omega)) (by omega)]; exact hzS,
          fun hne => absurd hb2 hne, hd_sl.trans hsl,
          fun k hk => (uo k (by omega) (by omega)).trans (hout k hk)⟩
      · exact step_skip hce hp1 ⟨rfl, hm_eq, hzS, hzR, hsl, hout⟩
  exact ⟨hmain.1, fun c f h => by
    obtain ⟨m', hm', hc, hm_eq, _, _, hsl, ho⟩ := hmain.2 c f h; exact ⟨m', hm', hc, hm_eq, hsl, ho⟩⟩
def vnOfSlots (bs : Bytes) (sl : Nat → Nat) : VersionNegotiationPB :=
  { authKey := slB bs sl 2 3, direction := bv32 sl 4, minVersion := bv32 sl 5
    chainParams := if sl 6 = 1 then some ⟨bv32 sl 7, bv32 sl 8⟩ else none }
private theorem flatCtx_vn (bs : Bytes) {cli pos curEnd : Nat} (fs0 : FlatStore)
    (m0 : VersionNegotiationPB) (he : curEnd ≤ bs.length) (hpos : pos ≤ curEnd)
    (hz6_0 : fs0.slots 6 ≠ 1 → fs0.slots 7 = 0 ∧ fs0.slots 8 = 0) (hm0 : m0 = vnOfSlots bs fs0.slots) :
    LoopEquiv bs pos curEnd VersionNegotiationPB.mergeField 99 m0
      (fun c fs m => c = cli ∧ m = vnOfSlots bs fs.slots ∧
        (fs.slots 6 ≠ 1 → fs.slots 7 = 0 ∧ fs.slots 8 = 0) ∧
        SameLists fs fs0 ∧ SlotEq (fun k => k < 2 ∨ 8 < k) fs fs0)
      (flatCtx 4 bs 1 cli pos curEnd fs0) := by
  refine flatCtx_equiv (ctx := 1) _ he hpos ⟨rfl, hm0, hz6_0, .refl _, fun _ _ => rfl⟩
    (fun _ _ _ _ _ _ _ h => by unfold VersionNegotiationPB.mergeField at h; close_mf_len h)
    fun c p1 ce tagBV wt fs m hce hp1 _ _ ⟨hc, hm_eq, hz6, hsl, hout⟩ => ?_
  subst c; dispatch_mf VersionNegotiationPB.mergeField
  · arm_by step_bytes (fun v => { m with authKey := v }),
      exact ⟨rfl, by rw [hm_eq]; unfold vnOfSlots bv32 slB applyBytesStore; simp +decide only [setSlot_apply, ↓reduceIte],
        by dsimp only [applyBytesStore]; simp +decide only [setSlot_apply, ↓reduceIte]; exact hz6,
        hsl, fun k hk => bytesStore_frame (by omega) (by omega) (hout k hk)⟩
  · arm_sc step_u32 (fun v => { m with direction := v }),
      exact ⟨rfl, by rw [hm_eq]; unfold vnOfSlots bv32 slB; simp +decide only [setSlot_apply, ↓reduceIte, bv32_mod_eq_truncate],
        by simp +decide only [setSlot_apply, ↓reduceIte]; exact hz6, hsl, fun k hk => setSlot_frame (by omega) (hout k hk)⟩
  · arm_sc step_u32 (fun v => { m with minVersion := v }),
      exact ⟨rfl, by rw [hm_eq]; unfold vnOfSlots bv32 slB; simp +decide only [setSlot_apply, ↓reduceIte, bv32_mod_eq_truncate],
        by simp +decide only [setSlot_apply, ↓reduceIte]; exact hz6, hsl, fun k hk => setSlot_frame (by omega) (hout k hk)⟩
  · refine step_optSub_flag (flatCtx 3 bs) ChainParamsPB.mergeField m.chainParams
      (fun v => { m with chainParams := v }) (fun k => k ≠ 7 ∧ k ≠ 8) (flagSlot := 6) (childD := 98)
      hce hp1 (fun p0 val hp0v hle => flatCtx_params (rk := 2) (cli := cli) bs
        { fs with slots := setSlot fs.slots 6 1 } _ (Or.inl ⟨rfl, rfl, rfl⟩) hp0v hle <| by
        rw [hm_eq]; unfold vnOfSlots bv32; simp +decide only [setSlot_apply, ↓reduceIte]
        by_cases h1 : fs.slots 6 = 1
        · simp [h1]
        · obtain ⟨z7, z8⟩ := hz6 h1; rw [ite_eq_right h1, z7, z8]; rfl)
      (fun _ _ _ h => h.2.2.2) ?_
    rintro cli2 fs2 v ⟨rfl, hv_eq, hp_sl, _⟩ h6_2 uo
    exact ⟨rfl, by rw [hm_eq]; unfold vnOfSlots bv32 slB; rw [h6_2, ite_eq_left rfl, hv_eq]; simp (discharger := decide) only [uo],
      fun hne => absurd h6_2 hne, hp_sl.trans hsl, fun k hk => (uo k (by omega) (by omega)).trans (hout k hk)⟩
  · exact step_skip hce hp1 ⟨rfl, hm_eq, hz6, hsl, hout⟩
def ChainRel (bs : Bytes) (fs : FlatStore) (m : ChainPB) : Prop :=
  m.direction = bv32 fs.slots 11 ∧ m.currentEpoch = bv64 fs.slots 12 ∧
  m.nextRoot = slB bs fs.slots 13 14 ∧ m.sendEpoch = bv64 fs.slots 15 ∧
  m.params = (if fs.slots 16 = 1 then some ⟨bv32 fs.slots 17, bv32 fs.slots 18⟩ else none) ∧
  fs.slots 19 = min m.links.length 4 ∧ (fs.toFlat.ch.links4).map (·.toPB bs) = m.links.take 4
private theorem links4_congr {fs1 fs2 : FlatStore} (h19 : fs1.slots 19 = fs2.slots 19)
    (hlk : ∀ k, 20 ≤ k → k ≤ 67 → fs1.slots k = fs2.slots k) :
    fs1.toFlat.ch.links4 = fs2.toFlat.ch.links4 := by
  unfold FlatStore.toFlat slotsToFlat FlatChain.links4; dsimp only
  rw [h19, readLinkAt_congr (fun k h1 _ => hlk k h1 (by omega)),
    readLinkAt_congr (fun k _ _ => hlk k (by omega) (by omega)),
    readLinkAt_congr (fun k _ _ => hlk k (by omega) (by omega)),
    readLinkAt_congr (fun k _ h2 => hlk k (by omega) h2)]
private theorem flatCtx_chain (bs : Bytes) {cli pos curEnd : Nat} (fs0 : FlatStore) (m0 : ChainPB)
    (he : curEnd ≤ bs.length) (hpos : pos ≤ curEnd)
    (hz16_0 : fs0.slots 16 ≠ 1 → fs0.slots 17 = 0 ∧ fs0.slots 18 = 0) (hm0 : ChainRel bs fs0 m0) :
    LoopEquiv bs pos curEnd ChainPB.mergeField 99 m0
      (fun _ fs m => ChainRel bs fs m ∧ (fs.slots 16 ≠ 1 → fs.slots 17 = 0 ∧ fs.slots 18 = 0) ∧
        SameLists fs fs0 ∧ SlotEq (fun k => k < 11 ∨ 79 < k) fs fs0)
      (flatCtx 4 bs 2 cli pos curEnd fs0) := by
  refine flatCtx_equiv (ctx := 2) _ he hpos ⟨hm0, hz16_0, .refl _, fun _ _ => rfl⟩
    (fun _ _ _ _ _ _ _ h => by unfold ChainPB.mergeField at h; close_mf_len h)
    fun c p1 ce tagBV wt fs m hce hp1 _ _ ⟨⟨hdir, hcur, hnr, hse, hcp, h19, hlk4⟩, hz16, hsl, hout⟩ => ?_
  have hlk_s : ∀ t v, t < 19 →
      ({ fs with slots := setSlot fs.slots t v } : FlatStore).toFlat.ch.links4 = fs.toFlat.ch.links4 :=
    fun _ _ _ => links4_congr (setSlot_frame (by omega) rfl) fun _ _ _ => setSlot_frame (by omega) rfl
  dispatch_mf ChainPB.mergeField
  · arm_sc step_u32 (fun v => { m with direction := v }),
      exact ⟨by unfold ChainRel bv32 bv64 slB; rw [hlk_s 11 _ (by decide)]
                simp +decide only [setSlot_apply, ↓reduceIte, bv32_mod_eq_truncate]
                exact ⟨trivial, hcur, hnr, hse, hcp, h19, hlk4⟩,
        by simp +decide only [setSlot_apply, ↓reduceIte]; exact hz16, hsl, fun k hk => setSlot_frame (by omega) (hout k hk)⟩
  · arm_sc step_u64 (fun v => { m with currentEpoch := v }),
      exact ⟨by unfold ChainRel bv32 bv64 slB; rw [hlk_s 12 _ (by decide)]
                simp +decide only [setSlot_apply, ↓reduceIte, BitVec.ofNat_toNat, BitVec.setWidth_eq]
                exact ⟨hdir, trivial, hnr, hse, hcp, h19, hlk4⟩,
        by simp +decide only [setSlot_apply, ↓reduceIte]; exact hz16, hsl, fun k hk => setSlot_frame (by omega) (hout k hk)⟩
  · rw [repMsg_bind_toOption ChainEpochPB.mergeField wt m.links (subSlice bs p1 ce) (ctxDepth 2)
      (fun v => ({ m with links := v } : ChainPB))]
    refine step_subMsg (flatCtx 3 bs) (nv := 0) (c := c) ChainEpochPB.mergeField default
      (fun v => { m with links := m.links ++ [v] }) (childD := 98) hce hp1 fun p0 val hp0v => ?_
    set cnt := fs.slots 19; set idx := if cnt < 4 then cnt else 4
    set cnt' := if cnt < 4 then cnt + 1 else 4; set b := 20 + 12 * idx
    set fs1 : FlatStore := { fs with slots := clearRange (setSlot fs.slots 19 cnt') b 12 }
    have hclr (j : Nat) (hj : j < 12 := by decide) : fs1.slots (b + j) = 0 := by
      dsimp only [fs1, clearRange]; exact ite_eq_left (by omega)
    have hm0_lk : (default : ChainEpochPB) = (readLinkAt fs1.slots b).toPB bs := by
      change (⟨none, none⟩ : ChainEpochPB) = _; unfold FlatLink.toPB readLinkAt FlatDir.toOptPB readDirAt
      dsimp only; rw [show b = b + 0 by omega, hclr 0, show b + 0 + 6 = b + 6 by omega, hclr 6]; rfl
    obtain ⟨hln, hls⟩ := flatCtx_link bs fs1 default (le_trans hp0v hce) (Nat.le_add_right p0 val)
      (fun _ => ⟨hclr 1, hclr 3, hclr 5⟩)
      (fun _ => ⟨by simpa [show b + 7 = 26 + 12 * idx + 1 by omega] using hclr 7,
        by simpa [show b + 9 = 26 + 12 * idx + 3 by omega] using hclr 9,
        by simpa [show b + 11 = 26 + 12 * idx + 5 by omega] using hclr 11⟩) hm0_lk
    refine ⟨hln, fun cli2 fs2 hsub => ?_⟩
    obtain ⟨v, hmv, rfl, hv_eq, hl_sl, hl_out⟩ := hls cli2 fs2 hsub
    have uo18 : ∀ k, k ≤ 18 → fs2.slots k = fs.slots k := fun k hk => by
      rw [hl_out k (Or.inl (by omega))]; dsimp only [fs1, clearRange]
      rw [ite_eq_right (by omega), setSlot_apply, ite_eq_right (by omega)]
    have h19_2 : fs2.slots 19 = cnt' := by
      rw [hl_out 19 (Or.inl (by omega))]; dsimp only [fs1, clearRange]
      rw [ite_eq_right (by omega), setSlot_apply, ite_eq_left rfl]
    refine ⟨v, hmv, ?_, by simp (discharger := omega) only [uo18]; exact hz16, hl_sl.trans hsl,
      fun k hk => by
        rw [hl_out k (by dsimp only [b, idx]; split_ifs <;> omega)]; dsimp only [fs1, clearRange]
        rw [ite_eq_right (by dsimp only [b, idx]; split_ifs <;> omega), setSlot_apply, ite_eq_right (by omega)]
        exact hout k hk⟩
    unfold ChainRel bv32 bv64 slB; dsimp only; simp (discharger := omega) only [uo18, h19_2]
    refine ⟨hdir, hcur, hnr, hse, hcp,
      by rw [List.length_append, List.length_singleton]; dsimp only [cnt']; split_ifs <;> omega, ?_⟩
    unfold FlatStore.toFlat slotsToFlat FlatChain.links4 at hlk4 ⊢; dsimp only at hlk4 ⊢; rw [h19_2]
    have hlk_at : ∀ i, i < cnt → readLinkAt fs2.slots (20 + 12 * i) = readLinkAt fs.slots (20 + 12 * i) :=
      fun i hi => readLinkAt_congr fun k _ _ => by
        rw [hl_out k (Or.inl (by dsimp only [b, idx]; split_ifs <;> omega))]
        dsimp only [fs1, clearRange]
        rw [ite_eq_right (by dsimp only [b, idx]; split_ifs <;> omega), setSlot_apply, ite_eq_right (by omega)]
    refine List.ext_getElem (by simp; dsimp only [cnt']; split_ifs <;> omega) fun i hi1 hi2 => ?_
    have hi_lt : i < cnt' := by simp at hi1; omega
    have hi4 : i < 4 := by dsimp only [cnt'] at hi_lt; split_ifs at hi_lt <;> omega
    by_cases hic : i < cnt
    · have hget : ((List.take cnt [readLinkAt fs.slots 20, readLinkAt fs.slots 32,
          readLinkAt fs.slots 44, readLinkAt fs.slots 56]).map (·.toPB bs))[i]'(by simp; omega) =
          (m.links.take 4)[i]'(by simp; omega) := by dsimp only [cnt]; simp only [← hlk4]
      simp only [List.getElem_map, List.getElem_take, List.getElem_append_left (by omega : i < m.links.length)] at hget ⊢
      interval_cases i <;> simpa only [List.getElem_cons_zero, List.getElem_cons_succ, hlk_at _ hic] using hget
    · have hicnt : i = cnt ∧ cnt < 4 := by dsimp only [cnt'] at hi_lt; split_ifs at hi_lt <;> omega
      have hml : m.links.length = i := by omega
      simp only [List.getElem_map, List.getElem_take,
        List.getElem_append_right (Nat.le_of_eq hml), hml, Nat.sub_self, List.getElem_singleton]
      rw [show 20 + 12 * idx = 20 + 12 * i by dsimp only [idx]; rw [ite_eq_left hicnt.2, hicnt.1]] at hv_eq
      interval_cases i <;> simpa only [List.getElem_cons_zero, List.getElem_cons_succ] using hv_eq.symm
  · arm_by step_bytes (fun v => { m with nextRoot := v }),
      exact ⟨by unfold ChainRel bv32 bv64 slB
                rw [links4_congr (fs2 := fs) (bytesStore_frame (by decide) (by decide) rfl)
                  fun _ _ _ => bytesStore_frame (by omega) (by omega) rfl]
                dsimp only [applyBytesStore]; simp +decide only [setSlot_apply, ↓reduceIte]
                exact ⟨hdir, hcur, trivial, hse, hcp, h19, hlk4⟩,
        by dsimp only [applyBytesStore]; simp +decide only [setSlot_apply, ↓reduceIte]; exact hz16,
        hsl, fun k hk => bytesStore_frame (by omega) (by omega) (hout k hk)⟩
  · arm_sc step_u64 (fun v => { m with sendEpoch := v }),
      exact ⟨by unfold ChainRel bv32 bv64 slB; rw [hlk_s 15 _ (by decide)]
                simp +decide only [setSlot_apply, ↓reduceIte, BitVec.ofNat_toNat, BitVec.setWidth_eq]
                exact ⟨hdir, hcur, hnr, trivial, hcp, h19, hlk4⟩,
        by simp +decide only [setSlot_apply, ↓reduceIte]; exact hz16, hsl, fun k hk => setSlot_frame (by omega) (hout k hk)⟩
  · refine step_optSub_flag (flatCtx 3 bs) ChainParamsPB.mergeField m.params
      (fun v => { m with params := v }) (fun k => k ≠ 17 ∧ k ≠ 18) (flagSlot := 16) (childD := 98)
      hce hp1 (fun p0 val hp0v hle => flatCtx_params (rk := 2) (cli := c) bs
        { fs with slots := setSlot fs.slots 16 1 } _ (Or.inr ⟨rfl, rfl, rfl⟩) hp0v hle <| by
        rw [hcp]; unfold bv32; simp +decide only [setSlot_apply, ↓reduceIte]
        by_cases h1 : fs.slots 16 = 1
        · simp [h1]
        · obtain ⟨z17, z18⟩ := hz16 h1; rw [ite_eq_right h1, z17, z18]; rfl)
      (fun _ _ _ h => h.2.2.2) ?_
    rintro cli2 fs2 v ⟨rfl, hv_eq, hp_sl, _⟩ h16_2 uo
    exact ⟨by unfold ChainRel bv32 bv64 slB
              rw [links4_congr (fs1 := fs2) (fs2 := fs) (uo 19 (by decide) (by decide))
                (fun k _ _ => uo k (by omega) (by omega)), h16_2, ite_eq_left rfl, hv_eq]
              simp (discharger := decide) only [uo]; exact ⟨hdir, hcur, hnr, hse, trivial, h19, hlk4⟩,
      fun hne => absurd h16_2 hne, hp_sl.trans hsl, fun k hk => (uo k (by omega) (by omega)).trans (hout k hk)⟩
  · exact step_skip hce hp1 ⟨⟨hdir, hcur, hnr, hse, hcp, h19, hlk4⟩, hz16, hsl, hout⟩

/-! ### 4.5 `GenChunked` (`ctx = 7`) & 11-Variant `V1State` Equivalence (`ctx = 3`) -/
structure GenChunked where
  uc  : Option GenUC := none
  enc : Option PolynomialEncoder := none
  dec : Option PolynomialDecoder := none
  deriving Inhabited
def GenChunked.mergeField (vt : Nat) (m : GenChunked) (tag : BitVec 32) (wt : WireType)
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
def GenChunked.encodeRaw (vt : Nat) (m : GenChunked) : Bytes :=
  encodeOptMessage GenUC.encodeRaw 1#32 m.uc ++
    (if v1EncTag vt ≠ 0 then encodeOptMessage PolynomialEncoder.encodeRaw (BitVec.ofNat 32 (v1EncTag vt)) m.enc else []) ++
    (if v1DecTag vt ≠ 0 then encodeOptMessage PolynomialDecoder.encodeRaw (BitVec.ofNat 32 (v1DecTag vt)) m.dec else [])
private theorem genChunked_mf_len_le (vt : Nat) :
    ∀ m t wt b d m' r, (GenChunked.mergeField vt m t wt b d).toOption = some (m', r) → r.length ≤ b.length :=
  fun _ _ _ _ _ _ _ h => by unfold GenChunked.mergeField at h; close_mf_len h
private theorem v1EncTag_lt (vt : Nat) : v1EncTag vt < 2 ^ 32 := by unfold v1EncTag; split <;> decide
private theorem v1DecTag_lt (vt : Nat) : v1DecTag vt < 2 ^ 32 := by unfold v1DecTag; split <;> decide
def genChunkedOfStore (bs : Bytes) (fs : FlatStore) : GenChunked :=
  { uc := if fs.slots 82 = 1 then some (genUCOfSlots bs fs.slots) else none
    enc := if fs.slots 95 = 1 then
      some ⟨bv32 fs.slots 96, fs.encPtsRev.reverse.map (·.bytes bs), fs.encPolysRev.reverse.map (·.bytes bs)⟩ else none
    dec := if fs.slots 99 = 1 then
      some ⟨bv32 fs.slots 100, bv32 fs.slots 101, fs.decPtsRev.reverse.map (·.bytes bs), decide (fs.slots 103 = 1)⟩ else none }
def GenChunkedInv (vt : Nat) (fs : FlatStore) : Prop :=
  fs.slots 81 = vt ∧
  (fs.slots 82 ≠ 1 → fs.slots 83 = 0 ∧ fs.slots 84 = 0 ∧ fs.slots 90 = 0 ∧ fs.slots 92 = 0 ∧ fs.slots 94 = 0) ∧
  (fs.slots 84 ≠ 1 → fs.slots 86 = 0 ∧ fs.slots 88 = 0) ∧
  (fs.slots 95 ≠ 1 → fs.slots 96 = 0 ∧ fs.encPtsRev = [] ∧ fs.encPolysRev = []) ∧
  (fs.slots 99 ≠ 1 → fs.slots 100 = 0 ∧ fs.slots 101 = 0 ∧ fs.slots 103 = 0 ∧ fs.decPtsRev = []) ∧
  (v1EncTag vt = 0 → fs.slots 95 ≠ 1) ∧ (v1DecTag vt = 0 → fs.slots 99 ≠ 1)
private theorem enc_opt_tag_guard {M : Type} (f : M → Bytes) {t p : Nat} (m : M) (h0 : t = 0 → p ≠ 1) :
    (if t ≠ 0 then encodeOptMessage f (BitVec.ofNat 32 t) (if p = 1 then some m else none) else []) =
      if p = 1 then encodeMessage id (BitVec.ofNat 32 t) (f m) else [] := by
  by_cases ht : t = 0 <;> simp [ht, h0, encodeOptMessage_eq_if]
private theorem genChunked_encodeRaw_eq (bs : Bytes) {vt : Nat} {fs : FlatStore} (hvt0 : vt ≠ 0)
    (hinv : GenChunkedInv vt fs) :
    encodeMessage id (BitVec.ofNat 32 vt) (GenChunked.encodeRaw vt (genChunkedOfStore bs fs)) =
      fs.toFlat.v1.encodeRawBytes bs := by
  obtain ⟨h81, _, _, _, _, henc0, hdec0⟩ := hinv
  unfold FlatStore.toFlat slotsToFlat FlatV1.encodeRawBytes GenChunked.encodeRaw genChunkedOfStore
  dsimp only; rw [h81, ite_eq_right hvt0, encodeOptMessage_eq_if, enc_opt_tag_guard _ _ henc0, enc_opt_tag_guard _ _ hdec0]
  unfold genUCOfSlots GenUC.encodeRaw ProtoAuthenticator.encodeRaw PolynomialEncoder.encodeRaw
    PolynomialDecoder.encodeRaw bv32 bv64 slB
  dsimp only; rw [encodeOptMessage_eq_if]
private theorem flatCtx_genChunked (bs : Bytes) {vt cli pos curEnd : Nat} (fs0 : FlatStore)
    (m0 : GenChunked) (he : curEnd ≤ bs.length) (hpos : pos ≤ curEnd)
    (hinv0 : GenChunkedInv vt fs0) (hm0 : m0 = genChunkedOfStore bs fs0) :
    LoopEquiv bs pos curEnd (GenChunked.mergeField vt) 98 m0
      (fun c fs m => c = cli ∧ m = genChunkedOfStore bs fs ∧ GenChunkedInv vt fs ∧
        SlotEq (fun k => k < 82 ∨ 103 < k) fs fs0)
      (flatCtx 3 bs 7 cli pos curEnd fs0) := by
  refine flatCtx_equiv (ctx := 7) _ he hpos ⟨rfl, hm0, hinv0, fun _ _ => rfl⟩ (genChunked_mf_len_le vt)
    fun c p1 ce tagBV wt fs m hce hp1 _ _ ⟨hc, hm_eq, ⟨h81, hz82, hz84, hz95, hz99, henc0, hdec0⟩, hout⟩ => ?_
  subst c; unfold GenChunked.mergeField
  simp only [tag_beq_lit, tag_beq_eq (v1EncTag_lt vt), tag_beq_eq (v1DecTag_lt vt), Bool.and_eq_true, decide_eq_true_eq]
  split_ifs with h1 h2 h3 <;>
    (unfold flatFieldStep; conv => arg 4; simp +decide only [schemaOf, h81, h1, ↓reduceIte]
     try simp +decide only [h2, ne_eq, not_false_eq_true, and_true, ↓reduceIte]
     try simp +decide only [h3, not_false_eq_true, and_true, ↓reduceIte])
  · have h81s : ({ fs with slots := setSlot fs.slots 82 1 } : FlatStore).slots 81 = vt := by simp +decide [h81]
    refine step_optSub_flag (flatCtx 2 bs) (GenUC.mergeField (v1MaxBytesTag vt)) m.uc
      (fun v => { m with uc := v }) (fun k => k < 83 ∨ 94 < k) (flagSlot := 82) (childD := 97)
      hce hp1 (fun p0 val hp0v hle => h81s ▸ flatCtx_genUC (cli := cli) bs { fs with slots := setSlot fs.slots 82 1 }
        (m.uc.getD default) hp0v hle
        (by simp +decide only [setSlot_apply, ↓reduceIte]; exact hz84) (by
          rw [hm_eq]; unfold genChunkedOfStore genUCOfSlots bv64 slB
          simp +decide only [setSlot_apply, ↓reduceIte]
          by_cases h1 : fs.slots 82 = 1
          · simp [h1]
          · obtain ⟨z83, z84, z90, z92, z94⟩ := hz82 h1
            rw [ite_eq_right h1, z83, z84, ite_eq_right (by decide : (0 : Nat) ≠ 1),
              z90, z92, z94, sliceRef_zero_bytes, sliceRef_zero_bytes, sliceRef_zero_bytes]; rfl))
      (fun _ _ _ h => h.2.2.2.2) ?_
    rintro cli2 fs2 v ⟨rfl, hv_eq, hz84_2, ⟨he1, he2, hd1⟩, _⟩ h82_2 uo
    exact ⟨rfl,
      by rw [hm_eq]; unfold genChunkedOfStore bv32; rw [h82_2, ite_eq_left rfl, hv_eq, he1, he2, hd1]
         simp (discharger := omega) only [uo],
      ⟨(uo 81 (Or.inl (by decide)) (by decide)).trans h81, fun hne => absurd h82_2 hne, hz84_2,
       by simp (discharger := omega) only [uo, he1, he2]; exact hz95,
       by simp (discharger := omega) only [uo, hd1]; exact hz99,
       by rw [uo 95 (Or.inr (by decide)) (by decide)]; exact henc0,
       by rw [uo 99 (Or.inr (by decide)) (by decide)]; exact hdec0⟩,
      fun k hk => (uo k (by omega) (by omega)).trans (hout k hk)⟩
  · refine step_optSub_flag (flatCtx 2 bs) PolynomialEncoder.mergeField m.enc
      (fun v => { m with enc := v }) (· ≠ 96) (flagSlot := 95) (childD := 97) hce hp1
      (fun p0 val hp0v hle => flatCtx_polyEnc (cli := cli) bs { fs with slots := setSlot fs.slots 95 1 } _
        hp0v hle <| by
        rw [hm_eq]; unfold genChunkedOfStore bv32; simp +decide only [setSlot_apply, ↓reduceIte]
        by_cases h1 : fs.slots 95 = 1
        · simp [h1]
        · obtain ⟨z96, zep, zepy⟩ := hz95 h1; rw [ite_eq_right h1, z96, zep, zepy]; rfl)
      (fun _ _ _ h => h.2.2.2) ?_
    rintro cli2 fs2 v ⟨rfl, hv_eq, hd1, _⟩ h95_2 uo
    exact ⟨rfl,
      by rw [hm_eq]; unfold genChunkedOfStore bv32
         rw [genUCOfSlots_congr bs (fun k _ _ => uo k (by omega) (by omega)), h95_2, ite_eq_left rfl, hv_eq, hd1]
         simp (discharger := omega) only [uo],
      ⟨(uo 81 (by decide) (by decide)).trans h81, by simp (discharger := omega) only [uo]; exact hz82,
       by simp (discharger := omega) only [uo]; exact hz84, fun hne => absurd h95_2 hne,
       by simp (discharger := omega) only [uo, hd1]; exact hz99,
       fun h0 => absurd h0 h2.1, by rw [uo 99 (by decide) (by decide)]; exact hdec0⟩,
      fun k hk => (uo k (by omega) (by omega)).trans (hout k hk)⟩
  · refine step_optSub_flag (flatCtx 2 bs) PolynomialDecoder.mergeField m.dec
      (fun v => { m with dec := v }) (fun k => k ≠ 100 ∧ k ≠ 101 ∧ k ≠ 103)
      (flagSlot := 99) (childD := 97) hce hp1
      (fun p0 val hp0v hle => flatCtx_polyDec (cli := cli) bs { fs with slots := setSlot fs.slots 99 1 } _
        hp0v hle <| by
        rw [hm_eq]; unfold genChunkedOfStore bv32; simp +decide only [setSlot_apply, ↓reduceIte]
        by_cases h1 : fs.slots 99 = 1
        · simp [h1]
        · obtain ⟨z100, z101, z103, zdp⟩ := hz99 h1; rw [ite_eq_right h1, z100, z101, z103, zdp]; rfl)
      (fun _ _ _ ⟨_, _, _, _, h⟩ => h) ?_
    rintro cli2 fs2 v ⟨rfl, hv_eq, he1, he2, _⟩ h99_2 uo
    exact ⟨rfl,
      by rw [hm_eq]; unfold genChunkedOfStore bv32
         rw [genUCOfSlots_congr bs (fun k _ _ => uo k (by omega) (by omega)), he1, he2, h99_2, ite_eq_left rfl, hv_eq]
         simp (discharger := omega) only [uo],
      ⟨(uo 81 (by decide) (by decide)).trans h81, by simp (discharger := omega) only [uo]; exact hz82,
       by simp (discharger := omega) only [uo]; exact hz84, by simp (discharger := omega) only [uo, he1, he2]; exact hz95,
       fun hne => absurd h99_2 hne, by rw [uo 95 (by decide) (by decide)]; exact henc0, fun h0 => absurd h0 h3.1⟩,
      fun k hk => (uo k (by omega) (by omega)).trans (hout k hk)⟩
  · exact step_skip hce hp1 ⟨rfl, hm_eq, ⟨h81, hz82, hz84, hz95, hz99, henc0, hdec0⟩, hout⟩
def OptRel {A B : Type} (R : A → B → Prop) : Option A → Option B → Prop
  | none, none => True | some a, some b => R a b | _, _ => False
structure MsgSim {A B : Type} [Inhabited A] [Inhabited B] (mfA : MergeFn A) (mfB : MergeFn B)
    (encA : A → Bytes) (encB : B → Bytes) (R : A → B → Prop) : Prop where
  def_rel : R default default
  enc_eq : ∀ a b, R a b → encA a = encB b
  loop_sim : ∀ (s : Bytes) (a : A) (b : B) (d : Nat), R a b →
    OptSim R (mergeFieldsLoop mfA s.length a s d).toOption (mergeFieldsLoop mfB s.length b s d).toOption
private theorem sim_bind_same {X A B : Type} (mx : Except DecodeErr (X × Bytes)) (fA : X → A) (fB : X → B)
    {R : A → B → Prop} (hR : ∀ x, R (fA x) (fB x)) :
    PairSim R (mx >>= fun (v, bs') => .ok (fA v, bs')).toOption
      (mx >>= fun (v, bs') => .ok (fB v, bs')).toOption := by
  dsimp only [PairSim]; rw [bind_ok_map, bind_ok_map]
  rcases mx.toOption with _ | ⟨x, r0⟩
  · exact pairSim_none
  · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
    exact ⟨by simp, fun _ _ ⟨ha, hr⟩ => ⟨fB x, ⟨rfl, hr⟩, ha ▸ hR x⟩⟩
private theorem sim_skip_same {A B : Type} (wt : WireType) (t : BitVec 32) (s : Bytes) (d : Nat)
    (a : A) (b : B) {R : A → B → Prop} (hr : R a b) :
    PairSim R (skipField wt t s d >>= fun bs' => .ok (a, bs')).toOption
      (skipField wt t s d >>= fun bs' => .ok (b, bs')).toOption := by
  dsimp only [PairSim]; rw [bind_ok_map, bind_ok_map]
  cases (skipField wt t s d).toOption with
  | none => exact pairSim_none
  | some _ =>
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
    exact ⟨by simp, fun _ _ ⟨ha, hr0⟩ => ⟨b, ⟨rfl, hr0⟩, ha ▸ hr⟩⟩
private theorem sim_optMsg_bind {A B P Q : Type} [Inhabited A] [Inhabited B]
    {mfA : MergeFn A} {mfB : MergeFn B} {encA : A → Bytes} {encB : B → Bytes} {R0 : A → B → Prop}
    (hsim : MsgSim mfA mfB encA encB R0) (wt : WireType) (oa : Option A) (ob : Option B)
    (s : Bytes) (d : Nat) (fA : Option A → P) (fB : Option B → Q) {RPQ : P → Q → Prop}
    (hr0 : OptRel R0 oa ob) (hf : ∀ x y, R0 x y → RPQ (fA (some x)) (fB (some y))) :
    PairSim RPQ (mergeOptMessage mfA wt oa s d >>= fun (v, bs') => .ok (fA v, bs')).toOption
      (mergeOptMessage mfB wt ob s d >>= fun (v, bs') => .ok (fB v, bs')).toOption := by
  change PairSim RPQ (mergeOptMessage mfA wt oa s d >>= fun x => .ok (fA x.1, x.2)).toOption
    (mergeOptMessage mfB wt ob s d >>= fun x => .ok (fB x.1, x.2)).toOption
  dsimp only [PairSim]
  rw [optMsg_bind_toOption, optMsg_bind_toOption, mergeMessage_toOption, mergeMessage_toOption]
  by_cases hw : (wt == .lengthDelimited) = true
  · simp only [hw, ↓reduceIte]
    cases d with
    | zero => exact pairSim_none
    | succ d' =>
      rcases (decodeVarint s).toOption with _ | ⟨lenBV, r0⟩
      · exact pairSim_none
      · by_cases hlt : r0.length < lenBV.toNat
        · simp only [hlt, ↓reduceIte]; exact pairSim_none
        · simp only [hlt, ↓reduceIte]
          have hgd : R0 (oa.getD default) (ob.getD default) := by
            cases oa <;> cases ob <;> simp [OptRel] at hr0 ⊢
            · exact hsim.def_rel
            · exact hr0
          obtain ⟨hn, hs⟩ := hsim.loop_sim (r0.take lenBV.toNat) _ _ d' hgd
          cases hma : (mergeFieldsLoop mfA (r0.take lenBV.toNat).length (oa.getD default)
              (r0.take lenBV.toNat) d').toOption with
          | none => rw [hn.mp hma]; exact pairSim_none
          | some x =>
            obtain ⟨y, hmb, hxy⟩ := hs x hma; rw [hmb]
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
            exact ⟨by simp, fun _ _ ⟨hp, hr⟩ => ⟨fB (some y), ⟨rfl, hr⟩, hp ▸ hf x y hxy⟩⟩
  · simp only [hw, Bool.false_eq_true, ↓reduceIte]; exact pairSim_none
def UcRel {U : Type} (maxB : Nat) (mkU : BitVec 64 → Option ProtoAuthenticator → Bytes → Bytes → Bytes → U)
    (g : GenUC) (u : U) : Prop :=
  u = mkU g.epoch g.auth g.b3 g.b4 g.b5 ∧
    (maxB < 3 → g.b3 = []) ∧ (maxB < 4 → g.b4 = []) ∧ (maxB < 5 → g.b5 = [])
def ChunkRel {U C : Type} (RU : GenUC → U → Prop)
    (mkC : Option U → Option PolynomialEncoder → Option PolynomialDecoder → C) (g : GenChunked) (c : C) : Prop :=
  ∃ u, c = mkC u g.enc g.dec ∧ OptRel RU g.uc u
private theorem mk_uc {U : Type} [Inhabited U] (maxB : Nat)
    (mkU : BitVec 64 → Option ProtoAuthenticator → Bytes → Bytes → Bytes → U)
    (mfU : MergeFn U) (encU : U → Bytes) (hsurj : ∀ u, ∃ e a x3 x4 x5, u = mkU e a x3 x4 x5)
    (hdef : (default : U) = mkU 0#64 none [] [] [])
    (hmf_eq : ∀ e a x3 x4 x5 t wt s d, mfU (mkU e a x3 x4 x5) t wt s d = do
      if t == 1#32 then let (v, bs') ← mergeUint64 wt s; .ok (mkU v a x3 x4 x5, bs')
      else if t == 2#32 then
        let (v, bs') ← mergeOptMessage ProtoAuthenticator.mergeField wt a s d; .ok (mkU e v x3 x4 x5, bs')
      else if decide (3 ≤ maxB) && t == 3#32 then let (v, bs') ← mergeBytes wt s; .ok (mkU e a v x4 x5, bs')
      else if decide (4 ≤ maxB) && t == 4#32 then let (v, bs') ← mergeBytes wt s; .ok (mkU e a x3 v x5, bs')
      else if decide (5 ≤ maxB) && t == 5#32 then let (v, bs') ← mergeBytes wt s; .ok (mkU e a x3 x4 v, bs')
      else let bs' ← skipField wt t s d; .ok (mkU e a x3 x4 x5, bs'))
    (henc_eq : ∀ e a x3 x4 x5, (maxB < 3 → x3 = []) → (maxB < 4 → x4 = []) → (maxB < 5 → x5 = []) →
      encU (mkU e a x3 x4 x5) = GenUC.encodeRaw ⟨e, a, x3, x4, x5⟩) :
    MsgSim (GenUC.mergeField maxB) mfU GenUC.encodeRaw encU (UcRel maxB mkU) := by
  have hmfU_le : ∀ u t wt b d u' r, (mfU u t wt b d).toOption = some (u', r) → r.length ≤ b.length :=
    fun u _ _ _ _ _ _ h => by obtain ⟨e, a, x3, x4, x5, rfl⟩ := hsurj u; rw [hmf_eq] at h; close_mf_len h
  refine ⟨⟨hdef, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩,
    fun g _ ⟨h, z3, z4, z5⟩ => by subst h; exact (henc_eq _ _ _ _ _ z3 z4 z5).symm,
    fun s g u d hr => mergeFieldsLoop_sim (GenUC.mergeField maxB) (genUC_mf_len_le maxB)
      mfU hmfU_le (UcRel maxB mkU) (fun a b t wt s d ⟨hb, z3, z4, z5⟩ => by
        subst hb; rw [hmf_eq]; unfold GenUC.mergeField
        simp only [Bool.and_comm (x := t == 3#32), Bool.and_comm (x := t == 4#32), Bool.and_comm (x := t == 5#32)]
        split_ifs with h1 h2 h3 h4 h5
        · exact sim_bind_same (R := UcRel maxB mkU) _ (fun v => { a with epoch := v }) (fun v => mkU v a.auth a.b3 a.b4 a.b5) (fun _ => ⟨rfl, z3, z4, z5⟩)
        · exact sim_bind_same (R := UcRel maxB mkU) _ (fun v => { a with auth := v }) (fun v => mkU a.epoch v a.b3 a.b4 a.b5) (fun _ => ⟨rfl, z3, z4, z5⟩)
        · have := of_decide_eq_true (Bool.and_eq_true_iff.mp h3).1
          exact sim_bind_same (R := UcRel maxB mkU) _ (fun v => { a with b3 := v }) (fun v => mkU a.epoch a.auth v a.b4 a.b5) (fun _ => ⟨rfl, fun _ => by omega, z4, z5⟩)
        · have := of_decide_eq_true (Bool.and_eq_true_iff.mp h4).1
          exact sim_bind_same (R := UcRel maxB mkU) _ (fun v => { a with b4 := v }) (fun v => mkU a.epoch a.auth a.b3 v a.b5) (fun _ => ⟨rfl, z3, fun _ => by omega, z5⟩)
        · have := of_decide_eq_true (Bool.and_eq_true_iff.mp h5).1
          exact sim_bind_same (R := UcRel maxB mkU) _ (fun v => { a with b5 := v }) (fun v => mkU a.epoch a.auth a.b3 a.b4 v) (fun _ => ⟨rfl, z3, z4, fun _ => by omega⟩)
        · exact sim_skip_same wt t s d a _ (R := UcRel maxB mkU) ⟨rfl, z3, z4, z5⟩)
      s.length s le_rfl g u d hr⟩
private theorem mk_chunk {U C : Type} [Inhabited U] [Inhabited C] {vt : Nat} {mfU : MergeFn U}
    {encU : U → Bytes} {RU : GenUC → U → Prop}
    (huc : MsgSim (GenUC.mergeField (v1MaxBytesTag vt)) mfU GenUC.encodeRaw encU RU)
    (mkC : Option U → Option PolynomialEncoder → Option PolynomialDecoder → C)
    (mfC : MergeFn C) (encC : C → Bytes) (hsurj : ∀ c, ∃ u e dc, c = mkC u e dc)
    (hdef : (default : C) = mkC none none none)
    (hmf_eq : ∀ u e dc t wt s d, mfC (mkC u e dc) t wt s d = do
      if t == 1#32 then let (v, bs') ← mergeOptMessage mfU wt u s d; .ok (mkC v e dc, bs')
      else if decide (v1EncTag vt ≠ 0) && t == BitVec.ofNat 32 (v1EncTag vt) then
        let (v, bs') ← mergeOptMessage PolynomialEncoder.mergeField wt e s d; .ok (mkC u v dc, bs')
      else if decide (v1DecTag vt ≠ 0) && t == BitVec.ofNat 32 (v1DecTag vt) then
        let (v, bs') ← mergeOptMessage PolynomialDecoder.mergeField wt dc s d; .ok (mkC u e v, bs')
      else let bs' ← skipField wt t s d; .ok (mkC u e dc, bs'))
    (henc_eq : ∀ u e dc, encC (mkC u e dc) = encodeOptMessage encU 1#32 u ++
      (if v1EncTag vt ≠ 0 then encodeOptMessage PolynomialEncoder.encodeRaw (BitVec.ofNat 32 (v1EncTag vt)) e else []) ++
      (if v1DecTag vt ≠ 0 then encodeOptMessage PolynomialDecoder.encodeRaw (BitVec.ofNat 32 (v1DecTag vt)) dc else [])) :
    MsgSim (GenChunked.mergeField vt) mfC (GenChunked.encodeRaw vt) encC (ChunkRel RU mkC) := by
  have hmfC_le : ∀ c t wt b d c' r, (mfC c t wt b d).toOption = some (c', r) → r.length ≤ b.length :=
    fun c _ _ _ _ _ _ h => by obtain ⟨u, e, dc, rfl⟩ := hsurj c; rw [hmf_eq] at h; close_mf_len h
  refine ⟨⟨none, hdef, trivial⟩,
    fun g _ ⟨u, h, hru⟩ => by
      subst h; unfold GenChunked.encodeRaw; rw [henc_eq]; congr 2
      rcases hguc : g.uc with _ | a <;> rcases u with _ | b <;>
        simp [hguc, OptRel, encodeOptMessage, encodeMessage] at hru ⊢
      rw [huc.enc_eq _ _ hru],
    fun s g c d hr => mergeFieldsLoop_sim (GenChunked.mergeField vt) (genChunked_mf_len_le vt)
      mfC hmfC_le (ChunkRel RU mkC) (fun a b t wt s d ⟨u, hb, hru⟩ => by
        subst hb; rw [hmf_eq]; unfold GenChunked.mergeField; split_ifs
        · exact sim_optMsg_bind (RPQ := ChunkRel RU mkC) huc wt a.uc u s d
            (fun v => ({ a with uc := v } : GenChunked)) (fun v => mkC v a.enc a.dec) hru (fun _ y hxy => ⟨some y, rfl, hxy⟩)
        · exact sim_bind_same (R := ChunkRel RU mkC) _ (fun v => { a with enc := v }) (fun v => mkC u v a.dec) (fun _ => ⟨u, rfl, hru⟩)
        · exact sim_bind_same (R := ChunkRel RU mkC) _ (fun v => { a with dec := v }) (fun v => mkC u a.enc v) (fun _ => ⟨u, rfl, hru⟩)
        · exact sim_skip_same wt t s d a _ (R := ChunkRel RU mkC) ⟨u, rfl, hru⟩)
      s.length s le_rfl g c d hr⟩
abbrev mkU2 {U : Type} (mk : BitVec 64 → Option ProtoAuthenticator → U) := fun e a (_ _ _ : Bytes) => mk e a
abbrev mkU3 {U : Type} (mk : BitVec 64 → Option ProtoAuthenticator → Bytes → U) := fun e a x3 (_ _ : Bytes) => mk e a x3
abbrev mkU4 {U : Type} (mk : BitVec 64 → Option ProtoAuthenticator → Bytes → Bytes → U) := fun e a x3 x4 (_ : Bytes) => mk e a x3 x4
abbrev mkCU {U C : Type} (mk : Option U → C) := fun u (_ : Option PolynomialEncoder) (_ : Option PolynomialDecoder) => mk u
abbrev mkCE {U C : Type} (mk : Option U → Option PolynomialEncoder → C) := fun u e (_ : Option PolynomialDecoder) => mk u e
abbrev mkCD {U C : Type} (mk : Option U → Option PolynomialDecoder → C) := fun u (_ : Option PolynomialEncoder) d => mk u d
abbrev ChunkSim (vt : Nat) {U C : Type} [Inhabited C] (RU : GenUC → U → Prop)
    (mkC : Option U → Option PolynomialEncoder → Option PolynomialDecoder → C) (mfC : MergeFn C) (encC : C → Bytes) :=
  MsgSim (GenChunked.mergeField vt) mfC (GenChunked.encodeRaw vt) encC (ChunkRel RU mkC)
local macro "mk_uc2" mk:term "," mf:term "," enc:ident : term =>
  `(mk_uc 2 (mkU2 $mk) $mf $enc (fun u => ⟨u.1, u.2, [], [], [], rfl⟩) rfl (fun _ _ _ _ _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ z3 z4 z5 => by simp [$enc:ident, GenUC.encodeRaw, z3 (by decide), z4 (by decide), z5 (by decide), encodeBytesField]))
local macro "mk_uc3" mk:term "," mf:term "," enc:ident : term =>
  `(mk_uc 3 (mkU3 $mk) $mf $enc (fun u => ⟨u.1, u.2, u.3, [], [], rfl⟩) rfl (fun _ _ _ _ _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ z4 z5 => by simp [$enc:ident, GenUC.encodeRaw, z4 (by decide), z5 (by decide), encodeBytesField]))
local macro "mk_uc4" mk:term "," mf:term "," enc:ident : term =>
  `(mk_uc 4 (mkU4 $mk) $mf $enc (fun u => ⟨u.1, u.2, u.3, u.4, [], rfl⟩) rfl (fun _ _ _ _ _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ _ z5 => by simp [$enc:ident, GenUC.encodeRaw, z5 (by decide), encodeBytesField]))
local macro "mk_uc5" mk:term "," mf:term "," enc:ident : term =>
  `(mk_uc 5 $mk $mf $enc (fun u => ⟨u.1, u.2, u.3, u.4, u.5, rfl⟩) rfl (fun _ _ _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ => rfl))
local macro "mk_ch" vt:term "," u:term "," mkc:term "," mf:term "," enc:ident "," sj:term : term =>
  `(mk_chunk (vt := $vt) $u $mkc $mf $enc $sj rfl (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ => by simp [$enc:ident, v1EncTag, v1DecTag]))
private theorem ucSim_ekSentCt1Received : MsgSim (GenUC.mergeField 4) Unchunked.EkSentCt1Received.mergeField
    GenUC.encodeRaw Unchunked.EkSentCt1Received.encodeRaw (UcRel 4 (mkU4 Unchunked.EkSentCt1Received.mk)) :=
  mk_uc4 Unchunked.EkSentCt1Received.mk, Unchunked.EkSentCt1Received.mergeField, Unchunked.EkSentCt1Received.encodeRaw
private theorem ucSim_ct1Sent : MsgSim (GenUC.mergeField 5) Unchunked.Ct1Sent.mergeField
    GenUC.encodeRaw Unchunked.Ct1Sent.encodeRaw (UcRel 5 Unchunked.Ct1Sent.mk) :=
  mk_uc5 Unchunked.Ct1Sent.mk, Unchunked.Ct1Sent.mergeField, Unchunked.Ct1Sent.encodeRaw
local macro "def_ch" nm:ident vt:term "," ru:term "," u:term "," mkc:term "," mf:term "," enc:ident "," sj:term : command =>
  `(private theorem $nm : ChunkSim $vt $ru $mkc $mf $enc := mk_ch $vt, $u, _, _, $enc, $sj)
def_ch chunkSim_1 1, (UcRel 2 (mkU2 Unchunked.KeysUnsampled.mk)),
  (mk_uc2 Unchunked.KeysUnsampled.mk, Unchunked.KeysUnsampled.mergeField, Unchunked.KeysUnsampled.encodeRaw),
  (mkCU Chunked.KeysUnsampled.mk), Chunked.KeysUnsampled.mergeField, Chunked.KeysUnsampled.encodeRaw, fun c => ⟨c.1, none, none, rfl⟩
def_ch chunkSim_2 2, (UcRel 4 (mkU4 Unchunked.HeaderSent.mk)),
  (mk_uc4 Unchunked.HeaderSent.mk, Unchunked.HeaderSent.mergeField, Unchunked.HeaderSent.encodeRaw),
  (mkCE Chunked.KeysSampled.mk), Chunked.KeysSampled.mergeField, Chunked.KeysSampled.encodeRaw, fun c => ⟨c.1, c.2, none, rfl⟩
def_ch chunkSim_3 3, (UcRel 3 (mkU3 Unchunked.EkSent.mk)),
  (mk_uc3 Unchunked.EkSent.mk, Unchunked.EkSent.mergeField, Unchunked.EkSent.encodeRaw),
  Chunked.HeaderSent.mk, Chunked.HeaderSent.mergeField, Chunked.HeaderSent.encodeRaw, fun c => ⟨c.1, c.2, c.3, rfl⟩
def_ch chunkSim_4 4, (UcRel 4 (mkU4 Unchunked.EkSentCt1Received.mk)), ucSim_ekSentCt1Received,
  (mkCE Chunked.Ct1Received.mk), Chunked.Ct1Received.mergeField, Chunked.Ct1Received.encodeRaw, fun c => ⟨c.1, c.2, none, rfl⟩
def_ch chunkSim_5 5, (UcRel 4 (mkU4 Unchunked.EkSentCt1Received.mk)), ucSim_ekSentCt1Received,
  (mkCD Chunked.EkSentCt1Received.mk), Chunked.EkSentCt1Received.mergeField, Chunked.EkSentCt1Received.encodeRaw, fun c => ⟨c.1, none, c.2, rfl⟩
def_ch chunkSim_6 6, (UcRel 2 (mkU2 Unchunked.NoHeaderReceived.mk)),
  (mk_uc2 Unchunked.NoHeaderReceived.mk, Unchunked.NoHeaderReceived.mergeField, Unchunked.NoHeaderReceived.encodeRaw),
  (mkCD Chunked.NoHeaderReceived.mk), Chunked.NoHeaderReceived.mergeField, Chunked.NoHeaderReceived.encodeRaw, fun c => ⟨c.1, none, c.2, rfl⟩
def_ch chunkSim_7 7, (UcRel 3 (mkU3 Unchunked.HeaderReceived.mk)),
  (mk_uc3 Unchunked.HeaderReceived.mk, Unchunked.HeaderReceived.mergeField, Unchunked.HeaderReceived.encodeRaw),
  (mkCD Chunked.HeaderReceived.mk), Chunked.HeaderReceived.mergeField, Chunked.HeaderReceived.encodeRaw, fun c => ⟨c.1, none, c.2, rfl⟩
def_ch chunkSim_8 8, (UcRel 5 Unchunked.Ct1Sent.mk), ucSim_ct1Sent,
  Chunked.Ct1Sampled.mk, Chunked.Ct1Sampled.mergeField, Chunked.Ct1Sampled.encodeRaw, fun c => ⟨c.1, c.2, c.3, rfl⟩
def_ch chunkSim_9 9, (UcRel 5 Unchunked.Ct1SentEkReceived.mk),
  (mk_uc5 Unchunked.Ct1SentEkReceived.mk, Unchunked.Ct1SentEkReceived.mergeField, Unchunked.Ct1SentEkReceived.encodeRaw),
  (mkCE Chunked.EkReceivedCt1Sampled.mk), Chunked.EkReceivedCt1Sampled.mergeField, Chunked.EkReceivedCt1Sampled.encodeRaw, fun c => ⟨c.1, c.2, none, rfl⟩
def_ch chunkSim_10 10, (UcRel 5 Unchunked.Ct1Sent.mk), ucSim_ct1Sent,
  (mkCD Chunked.Ct1Acknowledged.mk), Chunked.Ct1Acknowledged.mergeField, Chunked.Ct1Acknowledged.encodeRaw, fun c => ⟨c.1, none, c.2, rfl⟩
def_ch chunkSim_11 11, (UcRel 2 (mkU2 Unchunked.Ct2Sent.mk)),
  (mk_uc2 Unchunked.Ct2Sent.mk, Unchunked.Ct2Sent.mergeField, Unchunked.Ct2Sent.encodeRaw),
  (mkCE Chunked.Ct2Sampled.mk), Chunked.Ct2Sampled.mergeField, Chunked.Ct2Sampled.encodeRaw, fun c => ⟨c.1, c.2, none, rfl⟩
def ChunkedMatch : Nat → GenChunked → InnerState → Prop
  | 1, g, .keysUnsampled v => ChunkRel (UcRel 2 (mkU2 Unchunked.KeysUnsampled.mk)) (mkCU Chunked.KeysUnsampled.mk) g v
  | 2, g, .keysSampled v => ChunkRel (UcRel 4 (mkU4 Unchunked.HeaderSent.mk)) (mkCE Chunked.KeysSampled.mk) g v
  | 3, g, .headerSent v => ChunkRel (UcRel 3 (mkU3 Unchunked.EkSent.mk)) Chunked.HeaderSent.mk g v
  | 4, g, .ct1Received v => ChunkRel (UcRel 4 (mkU4 Unchunked.EkSentCt1Received.mk)) (mkCE Chunked.Ct1Received.mk) g v
  | 5, g, .ekSentCt1Received v => ChunkRel (UcRel 4 (mkU4 Unchunked.EkSentCt1Received.mk)) (mkCD Chunked.EkSentCt1Received.mk) g v
  | 6, g, .noHeaderReceived v => ChunkRel (UcRel 2 (mkU2 Unchunked.NoHeaderReceived.mk)) (mkCD Chunked.NoHeaderReceived.mk) g v
  | 7, g, .headerReceived v => ChunkRel (UcRel 3 (mkU3 Unchunked.HeaderReceived.mk)) (mkCD Chunked.HeaderReceived.mk) g v
  | 8, g, .ct1Sampled v => ChunkRel (UcRel 5 Unchunked.Ct1Sent.mk) Chunked.Ct1Sampled.mk g v
  | 9, g, .ekReceivedCt1Sampled v => ChunkRel (UcRel 5 Unchunked.Ct1SentEkReceived.mk) (mkCE Chunked.EkReceivedCt1Sampled.mk) g v
  | 10, g, .ct1Acknowledged v => ChunkRel (UcRel 5 Unchunked.Ct1Sent.mk) (mkCD Chunked.Ct1Acknowledged.mk) g v
  | 11, g, .ct2Sampled v => ChunkRel (UcRel 2 (mkU2 Unchunked.Ct2Sent.mk)) (mkCE Chunked.Ct2Sampled.mk) g v
  | _, _, _ => False
def V1Rel (bs : Bytes) (fs : FlatStore) (m : V1State) : Prop :=
  (fs.slots 81 = 0 ∧ m.innerState = none) ∨
    (1 ≤ fs.slots 81 ∧ fs.slots 81 ≤ 11 ∧ GenChunkedInv (fs.slots 81) fs ∧
      ∃ is0, m.innerState = some is0 ∧ ChunkedMatch (fs.slots 81) (genChunkedOfStore bs fs) is0)
private theorem v1Rel_encodeRaw_eq (bs : Bytes) {fs : FlatStore} {m : V1State} (h : V1Rel bs fs m) :
    V1State.encodeRaw m = fs.toFlat.v1.encodeRawBytes bs := by
  rcases h with ⟨h0, hnone⟩ | ⟨h1, h11, hinv, is0, his0, hcm⟩
  · unfold V1State.encodeRaw FlatStore.toFlat slotsToFlat FlatV1.encodeRawBytes
    dsimp only; rw [hnone, h0, ite_eq_left rfl]
  · rw [← genChunked_encodeRaw_eq bs (by omega) hinv]
    unfold V1State.encodeRaw; rw [his0]; dsimp only
    generalize hv : fs.slots 81 = vt at h1 h11 hcm ⊢
    interval_cases vt <;>
    · (cases is0 <;> try contradiction); rename_i v
      dsimp only [InnerState.encode, encodeMessage, id]
      first
        | rw [← chunkSim_1.enc_eq _ v hcm] | rw [← chunkSim_2.enc_eq _ v hcm]
        | rw [← chunkSim_3.enc_eq _ v hcm] | rw [← chunkSim_4.enc_eq _ v hcm]
        | rw [← chunkSim_5.enc_eq _ v hcm] | rw [← chunkSim_6.enc_eq _ v hcm]
        | rw [← chunkSim_7.enc_eq _ v hcm] | rw [← chunkSim_8.enc_eq _ v hcm]
        | rw [← chunkSim_9.enc_eq _ v hcm] | rw [← chunkSim_10.enc_eq _ v hcm]
        | rw [← chunkSim_11.enc_eq _ v hcm]
private theorem v1_mf_len_le : ∀ m t wt b d m' r,
    (V1State.mergeField m t wt b d).toOption = some (m', r) → r.length ≤ b.length :=
  fun _ _ _ _ _ _ _ h => by
    unfold V1State.mergeField at h
    refine ite_toOption_len_le h (fun h => mf_bind_len_le h (fun _ _ h0 => ?_) (fun _ _ => ⟨_, rfl⟩)) skip_bind_len_le
    unfold InnerState.merge at h0; revert h0
    repeat' (intro h0; refine ite_toOption_len_le h0 (fun h => mf_bind_len_le h (fun _ _ => mergeMessage_len_le) (fun _ _ => ⟨_, rfl⟩)) ?_)
    exact skip_bind_len_le
private theorem enterSub7_prepare (bs : Bytes) {vt c : Nat} {m : V1State} (fs : FlatStore)
    (hvt1 : 1 ≤ vt) (hvt11 : vt ≤ 11) (hv1 : V1Rel bs fs m) :
    let fs1 := (enterSubStore 7 vt c fs).2
    (enterSubStore 7 vt c fs).1 = c ∧ GenChunkedInv vt fs1 ∧ SlotEq (fun k => k < 81 ∨ 103 < k) fs1 fs ∧
    ((fs.slots 81 = vt ∧ fs1 = fs) ∨ (fs.slots 81 ≠ vt ∧ genChunkedOfStore bs fs1 = default)) := by
  simp only [enterSubStore]; by_cases heq : fs.slots 81 = vt
  · rw [ite_eq_left heq]; rcases hv1 with ⟨h0, _⟩ | ⟨_, _, hinv, _⟩
    · omega
    · exact ⟨rfl, heq ▸ hinv, fun _ _ => rfl, Or.inl ⟨heq, rfl⟩⟩
  · rw [ite_eq_right heq]
    set fs1 : FlatStore :=
      { slots := setSlot (clearRange fs.slots 82 22) 81 vt, encPtsRev := [], encPolysRev := [], decPtsRev := [] }
    have hc (k : Nat) (hk : 82 ≤ k ∧ k ≤ 103 := by decide) : fs1.slots k = 0 := by
      dsimp only [fs1]; rw [setSlot_apply, ite_eq_right (by omega)]; unfold clearRange; exact ite_eq_left (by omega)
    exact ⟨rfl,
      ⟨by simp [fs1], fun _ => ⟨hc 83, hc 84, hc 90, hc 92, hc 94⟩, fun _ => ⟨hc 86, hc 88⟩,
       fun _ => ⟨hc 96, rfl, rfl⟩, fun _ => ⟨hc 100, hc 101, hc 103, rfl⟩,
       fun _ => by rw [hc 95]; decide, fun _ => by rw [hc 99]; decide⟩,
      fun k _ => by dsimp only [fs1]; rw [setSlot_apply, ite_eq_right (by omega)]; unfold clearRange; exact ite_eq_right (by omega),
      Or.inr ⟨heq, by unfold genChunkedOfStore; rw [hc 82, hc 95, hc 99]; rfl⟩⟩
def innerTag : InnerState → Nat
  | .keysUnsampled _ => 1 | .keysSampled _ => 2 | .headerSent _ => 3 | .ct1Received _ => 4
  | .ekSentCt1Received _ => 5 | .noHeaderReceived _ => 6 | .headerReceived _ => 7
  | .ct1Sampled _ => 8 | .ekReceivedCt1Sampled _ => 9 | .ct1Acknowledged _ => 10 | .ct2Sampled _ => 11
private theorem chunkedMatch_tag {vt0 : Nat} {g : GenChunked} {is0 : InnerState}
    (h1 : 1 ≤ vt0) (h11 : vt0 ≤ 11) (h : ChunkedMatch vt0 g is0) : innerTag is0 = vt0 := by
  interval_cases vt0 <;> (cases is0 <;> simp [ChunkedMatch, innerTag] at h ⊢)
private theorem nested_msg_bind_toOption {C I M : Type} (mfC : MergeFn C) (wt : WireType) (prev : C)
    (s : Bytes) (d : Nat) (f : C → I) (g : I → M) :
    (((mergeMessage mfC wt prev s d >>= fun (v, bs') => .ok (f v, bs')) >>=
      fun (v, bs') => .ok (g v, bs')).toOption) =
      (mergeMessage mfC wt prev s d).toOption.map fun x => (g (f x.1), x.2) := by
  rw [bind_ok_map, bind_ok_map, Option.map_map]; rfl
private theorem step_v1_variant {C : Type} [Inhabited C] (bs : Bytes) {vt cli c p1 ce : Nat}
    {wt : WireType} {fs fs0 : FlatStore} {m : V1State} {mfC : MergeFn C} {encC : C → Bytes} {RC : GenChunked → C → Prop}
    (hsim : MsgSim (GenChunked.mergeField vt) mfC (GenChunked.encodeRaw vt) encC RC)
    (ctor : C → InnerState) (extract : Option InnerState → C) (hvt1 : 1 ≤ vt) (hvt11 : vt ≤ 11)
    (hc : c = cli) (hce : ce ≤ bs.length) (hp1 : p1 ≤ ce) (hv1 : V1Rel bs fs m)
    (hout : SlotEq (fun k => k < 81 ∨ 103 < k) fs fs0) (hnone : extract none = default)
    (hsame : ∀ g is0, ChunkedMatch vt g is0 → RC g (extract (some is0)))
    (hdiff : ∀ vt0 g is0, 1 ≤ vt0 → vt0 ≤ 11 → vt0 ≠ vt → ChunkedMatch vt0 g is0 → extract (some is0) = default)
    (hwrap : ∀ g v', RC g v' → ChunkedMatch vt g (ctor v')) :
    StepEquiv bs ce (fun c' fs' m' => c' = cli ∧ V1Rel bs fs' m' ∧ SlotEq (fun k => k < 81 ∨ 103 < k) fs' fs0)
      (flatLenStep bs p1 ce wt fun p2 val =>
        let (cli1, fs1) := enterSubStore 7 vt c fs; flatCtx 3 bs 7 cli1 p2 (p2 + val) fs1)
      ((mergeMessage mfC wt (extract m.innerState) (subSlice bs p1 ce) 99).toOption.map fun x =>
        (({ innerState := some (ctor x.1) } : V1State), x.2)) := by
  refine step_subMsg (flatCtx 3 bs) mfC (extract m.innerState)
    (fun v => ({ innerState := some (ctor v) } : V1State)) (childD := 98) hce hp1 fun p0 val hp0v => ?_
  obtain ⟨hc1, hinv1, hout1, hcases⟩ := enterSub7_prepare bs fs hvt1 hvt11 hv1
  set fs1 := (enterSubStore 7 vt c fs).2
  rw [show enterSubStore 7 vt c fs = (c, fs1) from Prod.ext hc1 rfl]
  have hrc0 : RC (genChunkedOfStore bs fs1) (extract m.innerState) := by
    rcases hcases with ⟨heq81, hfs1_eq⟩ | ⟨hne81, hg1_def⟩
    · rw [hfs1_eq]; rcases hv1 with ⟨h0, _⟩ | ⟨_, _, _, is0, his0, hcm⟩
      · omega
      · rw [his0]; exact hsame _ is0 (heq81 ▸ hcm)
    · rw [hg1_def]; rcases hv1 with ⟨_, hnone_m⟩ | ⟨hlo, hhi, _, is0, his0, hcm⟩
      · rw [hnone_m, hnone]; exact hsim.def_rel
      · rw [his0, hdiff _ _ is0 hlo hhi hne81 hcm]; exact hsim.def_rel
  obtain ⟨hgn, hgs⟩ := flatCtx_genChunked bs fs1 _ (le_trans hp0v hce) (Nat.le_add_right p0 val) hinv1 rfl
  obtain ⟨hsn, hss⟩ := hsim.loop_sim (subSlice bs p0 (p0 + val)) _ _ 98 hrc0
  refine ⟨hgn.trans hsn, fun cli2 fs2 hsub => ?_⟩
  obtain ⟨g', hmg', rfl, hg'_eq, hinv2, hout2⟩ := hgs cli2 fs2 hsub
  obtain ⟨v', hmv', hrc'⟩ := hss g' hmg'
  exact ⟨v', hmv', hc, Or.inr ⟨hinv2.1 ▸ hvt1, hinv2.1 ▸ hvt11, hinv2.1 ▸ hinv2, ctor v', rfl,
    hinv2.1 ▸ hwrap _ v' (hg'_eq ▸ hrc')⟩, fun k hk => by rw [hout2 k (by omega), hout1 k hk]; exact hout k hk⟩
local macro "v1_arm" k:term "," sim:term "," ctor:term "," tb:ident "," ht:ident ","
    bs:ident "," hc:ident "," hce:ident "," hp1:ident "," hv1:ident "," hout:ident : tactic =>
  `(tactic| (
    have htb : $tb = BitVec.ofNat 32 $k := BitVec.eq_of_toNat_eq (by simp [$ht:ident])
    dsimp only; rw [htb]; dsimp only [V1State.mergeField, InnerState.merge]; simp +decide only [↓reduceIte]
    rw [nested_msg_bind_toOption (f := fun v => some ($ctor v)) (g := fun is' => ({ innerState := is' } : V1State))]
    exact step_v1_variant $bs $sim $ctor (fun | some ($ctor x) => x | _ => default)
      (by decide) (by decide) $hc $hce $hp1 $hv1 $hout rfl
      (fun _ is0 h => by cases is0 <;> simp [ChunkedMatch] at h ⊢; exact h)
      (fun vt0 _ is0 h1 h2 hne h => by
        have htg := chunkedMatch_tag h1 h2 h
        cases is0 <;> simp only [innerTag] at htg <;> (first | rfl | omega))
      (fun _ _ h => h)))
private theorem flatCtx_v1 (bs : Bytes) {cli pos curEnd : Nat} (fs0 : FlatStore) (m0 : V1State)
    (he : curEnd ≤ bs.length) (hpos : pos ≤ curEnd) (hm0 : V1Rel bs fs0 m0) :
    LoopEquiv bs pos curEnd V1State.mergeField 99 m0
      (fun c fs m => c = cli ∧ V1Rel bs fs m ∧ SlotEq (fun k => k < 81 ∨ 103 < k) fs fs0)
      (flatCtx 4 bs 3 cli pos curEnd fs0) := by
  refine flatCtx_equiv (ctx := 3) _ he hpos ⟨rfl, hm0, fun _ _ => rfl⟩ v1_mf_len_le
    fun c p1 ce tagBV wt fs m hce hp1 _ _ ⟨hc, hv1, hout⟩ => ?_
  unfold flatFieldStep; simp only [schemaOf, ctxDepth]
  by_cases h11 : 1 ≤ tagBV.toNat ∧ tagBV.toNat ≤ 11
  · rw [ite_eq_left h11]; have hlo := h11.1; have hhi := h11.2
    interval_cases ht : tagBV.toNat
    · v1_arm 1, chunkSim_1, InnerState.keysUnsampled, tagBV, ht, bs, hc, hce, hp1, hv1, hout
    · v1_arm 2, chunkSim_2, InnerState.keysSampled, tagBV, ht, bs, hc, hce, hp1, hv1, hout
    · v1_arm 3, chunkSim_3, InnerState.headerSent, tagBV, ht, bs, hc, hce, hp1, hv1, hout
    · v1_arm 4, chunkSim_4, InnerState.ct1Received, tagBV, ht, bs, hc, hce, hp1, hv1, hout
    · v1_arm 5, chunkSim_5, InnerState.ekSentCt1Received, tagBV, ht, bs, hc, hce, hp1, hv1, hout
    · v1_arm 6, chunkSim_6, InnerState.noHeaderReceived, tagBV, ht, bs, hc, hce, hp1, hv1, hout
    · v1_arm 7, chunkSim_7, InnerState.headerReceived, tagBV, ht, bs, hc, hce, hp1, hv1, hout
    · v1_arm 8, chunkSim_8, InnerState.ct1Sampled, tagBV, ht, bs, hc, hce, hp1, hv1, hout
    · v1_arm 9, chunkSim_9, InnerState.ekReceivedCt1Sampled, tagBV, ht, bs, hc, hce, hp1, hv1, hout
    · v1_arm 10, chunkSim_10, InnerState.ct1Acknowledged, tagBV, ht, bs, hc, hce, hp1, hv1, hout
    · v1_arm 11, chunkSim_11, InnerState.ct2Sampled, tagBV, ht, bs, hc, hce, hp1, hv1, hout
  · have htb : ¬ (tagBV ≥ 1#32 && tagBV ≤ 11#32) = true := by
      simp only [Bool.and_eq_true, ge_iff_le, BitVec.le_def, decide_eq_true_eq]; exact h11
    unfold V1State.mergeField; rw [ite_eq_right h11, ite_eq_right htb]; exact step_skip hce hp1 ⟨hc, hv1, hout⟩

/-! ### 4.6 Top-Level `PqRatchetState` (`ctx = 0`) -/
private theorem top_mf_len_le : ∀ m t wt b d m' r,
    (PqRatchetState.mergeField m t wt b d).toOption = some (m', r) → r.length ≤ b.length :=
  fun _ _ _ _ _ _ _ h => by
    unfold PqRatchetState.mergeField at h
    refine ite_toOption_len_le h (fun h => mf_bind_len_le h (fun _ _ h1 => by unfold mergeOptMessage at h1; exact mf_bind_len_le h1 (fun _ _ => mergeMessage_len_le))) fun h =>
      ite_toOption_len_le h (fun h => mf_bind_len_le h (fun _ _ h1 => by unfold mergeOptMessage at h1; exact mf_bind_len_le h1 (fun _ _ => mergeMessage_len_le))) fun h =>
        ite_toOption_len_le h (fun h => mf_bind_len_le h (fun _ _ h1 => by
          unfold PqRatchetState.Inner.merge at h1
          exact ite_toOption_len_le h1 (fun h => mf_bind_len_le h (fun _ _ => mergeMessage_len_le) (fun _ _ => ⟨_, rfl⟩)) skip_bind_len_le)
          (fun _ _ => ⟨_, rfl⟩)) skip_bind_len_le
private theorem v1Rel_congr (bs : Bytes) {fs1 fs2 : FlatStore} {m : V1State}
    (hsl : ∀ k, 81 ≤ k → k ≤ 103 → fs1.slots k = fs2.slots k) (hsl' : SameLists fs1 fs2)
    (h : V1Rel bs fs1 m) : V1Rel bs fs2 m := by
  obtain ⟨hep, hepy, hdp⟩ := hsl'
  have heq : ∀ k, 81 ≤ k → k ≤ 103 → fs2.slots k = fs1.slots k := fun k h1 h2 => (hsl k h1 h2).symm
  have h81 := heq 81 (by decide) (by decide)
  have hgc : genChunkedOfStore bs fs2 = genChunkedOfStore bs fs1 := by
    unfold genChunkedOfStore genUCOfSlots bv32 bv64 slB; simp (discharger := decide) only [← hep, ← hepy, ← hdp, heq]
  rcases h with ⟨h0, hnone⟩ | ⟨h1, h11, ⟨_, z82, z84, z95, z99, e0, d0⟩, is0, his0, hcm⟩
  · exact Or.inl ⟨h81.trans h0, hnone⟩
  · refine Or.inr ⟨by omega, by omega, ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩, is0, his0, by rw [h81, hgc]; exact hcm⟩ <;>
      simp (discharger := decide) only [heq, ← hep, ← hepy, ← hdp] <;> assumption
private theorem chainRel_congr (bs : Bytes) {fs1 fs2 : FlatStore} {m : ChainPB}
    (hsl : ∀ k, 11 ≤ k → k ≤ 67 → fs1.slots k = fs2.slots k) (h : ChainRel bs fs1 m) : ChainRel bs fs2 m := by
  obtain ⟨hdir, hcur, hnr, hse, hcp, h19, hlk4⟩ := h
  have heq : ∀ k, 11 ≤ k → k ≤ 67 → fs2.slots k = fs1.slots k := fun k h1 h2 => (hsl k h1 h2).symm
  unfold ChainRel bv32 bv64 slB
  rw [links4_congr (fs1 := fs2) (fs2 := fs1) (heq 19 (by decide) (by decide)) (fun k _ h2 => heq k (by omega) h2)]
  simp (discharger := decide) only [heq]; exact ⟨hdir, hcur, hnr, hse, hcp, h19, hlk4⟩
private theorem vn_congr {fs1 fs2 : FlatStore} (hsl : ∀ k, 1 ≤ k → k ≤ 8 → fs1.slots k = fs2.slots k) :
    fs1.toFlat.vn = fs2.toFlat.vn := by unfold FlatStore.toFlat slotsToFlat; dsimp only; simp (discharger := decide) only [hsl]
def TopRel (bs : Bytes) (fs : FlatStore) (m : PqRatchetState) : Prop :=
  (fs.slots 6 ≠ 1 → fs.slots 7 = 0 ∧ fs.slots 8 = 0) ∧
  (fs.slots 1 ≠ 1 → fs.slots 3 = 0 ∧ fs.slots 4 = 0 ∧ fs.slots 5 = 0 ∧ fs.slots 6 = 0) ∧
  m.versionNegotiation = fs.toFlat.vn.toOptPB bs ∧
  (fs.slots 16 ≠ 1 → fs.slots 17 = 0 ∧ fs.slots 18 = 0) ∧
  ((fs.slots 10 = 1 ∧ ∃ chPB, m.chain = some chPB ∧ ChainRel bs fs chPB) ∨
    (fs.slots 10 ≠ 1 ∧ m.chain = none ∧ fs.slots 11 = 0 ∧ fs.slots 12 = 0 ∧ fs.slots 14 = 0 ∧
      fs.slots 15 = 0 ∧ fs.slots 16 = 0 ∧ fs.slots 19 = 0)) ∧
  ((fs.slots 80 = 1 ∧ ∃ v, m.inner = some (.v1 v) ∧ V1Rel bs fs v) ∨
    (fs.slots 80 ≠ 1 ∧ m.inner = none ∧ V1Rel bs fs default))
private theorem topRel_toParts {ℓ : Nat} {Pt : Type} (bs : Bytes) {fs : FlatStore} {m : PqRatchetState}
    (h : TopRel bs fs m) :
    (m.inner.map (fun (.v1 v) => (V1State.encodeRaw v).take 64000),
      (m.versionNegotiation.map (ReductionDsl.spqrVnToV (ℓ := ℓ) (Pt := Pt)),
        m.chain.map (ReductionDsl.spqrChainToV (ℓ := ℓ) (Pt := Pt)))) =
      fs.toFlat.toParts (ℓ := ℓ) (Pt := Pt) bs := by
  obtain ⟨_, _, hvn, _, hch_c, hv1_c⟩ := h; unfold FlatPqState.toParts
  have hv1_eq : m.inner.map (fun (.v1 v) => (V1State.encodeRaw v).take 64000) = fs.toFlat.v1.toOptBytes bs := by
    unfold FlatV1.toOptBytes; change _ = if fs.slots 80 = 1 then _ else none
    rcases hv1_c with ⟨h80, v, hm, hv1⟩ | ⟨h80, hm, _⟩
    · rw [hm, h80, ite_eq_left rfl]; dsimp only [Option.map]; rw [v1Rel_encodeRaw_eq bs hv1]
    · rw [hm, ite_eq_right h80]; rfl
  have hch_eq : m.chain.map (ReductionDsl.spqrChainToV (ℓ := ℓ) (Pt := Pt)) =
      fs.toFlat.ch.toOptChainV (ℓ := ℓ) (Pt := Pt) bs := by
    unfold FlatChain.toOptChainV; change _ = if fs.slots 10 = 1 then _ else none
    rcases hch_c with ⟨h10, chPB, hm, ⟨hdir, hcur, hnr, hse, hcp, _, hlk4⟩⟩ | ⟨h10, hm, _⟩
    · rw [hm, h10, ite_eq_left rfl]; dsimp only [Option.map]; congr 1
      unfold ReductionDsl.spqrChainToV; dsimp only; rw [hlk4, List.take_take, Nat.min_self]
      unfold FlatStore.toFlat slotsToFlat FlatParams.toPB; dsimp only
      dsimp only [bv32, bv64, slB] at hdir hcur hnr hse hcp; rw [hdir, hcur, hnr, hse, hcp]
    · rw [hm, ite_eq_right h10]; rfl
  rw [hv1_eq, hvn, hch_eq]
private theorem flatCtx_top (bs : Bytes) :
    (flatCtx 5 bs 0 0 0 bs.length {} = none ↔ (PqRatchetState.decode bs).toOption = none) ∧
    (∀ cli' fs', flatCtx 5 bs 0 0 0 bs.length {} = some (cli', fs') →
      ∃ stPB, (PqRatchetState.decode bs).toOption = some stPB ∧ TopRel bs fs' stPB) := by
  dsimp only [PqRatchetState.decode, decodeTopLevelMessage, mergeTopLevelMessage]
  rw [show RECURSION_LIMIT = 100 from rfl]
  have hmain := flatCtx_equiv (ctx := 0) (fun _ fs m => TopRel bs fs m) (bs := bs)
    (pos := 0) (curEnd := bs.length) (cli := 0) (fs0 := {}) (m0 := default) le_rfl (Nat.zero_le _)
    ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl, rfl⟩, rfl, fun _ => ⟨rfl, rfl⟩,
     Or.inr ⟨by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, Or.inr ⟨by decide, rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
    top_mf_len_le
    fun c p1 ce tagBV wt fs m hce hp1 _ _ ⟨hz6, hz1, hvn, hz16, hch_c, hv1_c⟩ => by
      have ch_pres : ∀ {fs2 : FlatStore}, (∀ k, 10 ≤ k → k ≤ 67 → fs2.slots k = fs.slots k) →
          (fs2.slots 10 = 1 ∧ ∃ chPB, m.chain = some chPB ∧ ChainRel bs fs2 chPB) ∨
          (fs2.slots 10 ≠ 1 ∧ m.chain = none ∧ fs2.slots 11 = 0 ∧ fs2.slots 12 = 0 ∧
            fs2.slots 14 = 0 ∧ fs2.slots 15 = 0 ∧ fs2.slots 16 = 0 ∧ fs2.slots 19 = 0) := fun h => by
        rcases hch_c with ⟨h10, chPB, hm_ch, hcr⟩ | ⟨h10, hm_ch, z11, z12, z14, z15, z16, z19⟩
        · exact Or.inl ⟨(h 10 (by decide) (by decide)).trans h10, chPB, hm_ch,
            chainRel_congr bs (fun k _ h2 => (h k (by omega) h2).symm) hcr⟩
        · simp (discharger := decide) only [h]; exact Or.inr ⟨h10, hm_ch, z11, z12, z14, z15, z16, z19⟩
      have v1_pres : ∀ {fs2 : FlatStore}, (∀ k, 80 ≤ k → k ≤ 103 → fs2.slots k = fs.slots k) → SameLists fs2 fs →
          (fs2.slots 80 = 1 ∧ ∃ v, m.inner = some (.v1 v) ∧ V1Rel bs fs2 v) ∨
          (fs2.slots 80 ≠ 1 ∧ m.inner = none ∧ V1Rel bs fs2 default) := fun {fs2} h hsl => by
        have hsl' : SameLists fs fs2 := ⟨hsl.1.symm, hsl.2.1.symm, hsl.2.2.symm⟩
        rcases hv1_c with ⟨h80, v0, hm_in, hv1⟩ | ⟨h80, hm_in, hv1⟩
        · exact Or.inl ⟨(h 80 (by decide) (by decide)).trans h80, v0, hm_in,
            v1Rel_congr bs (fun k _ h2 => (h k (by omega) h2).symm) hsl' hv1⟩
        · exact Or.inr ⟨by rw [h 80 (by decide) (by decide)]; exact h80, hm_in,
            v1Rel_congr bs (fun k _ h2 => (h k (by omega) h2).symm) hsl' hv1⟩
      dispatch_mf PqRatchetState.mergeField
      · refine step_optSub_flag (flatCtx 4 bs) VersionNegotiationPB.mergeField m.versionNegotiation
          (fun v => { m with versionNegotiation := v }) (fun k => k < 2 ∨ 8 < k)
          (flagSlot := 1) (childD := 99) hce hp1
          (fun p0 val hp0v hle => flatCtx_vn (cli := c) bs { fs with slots := setSlot fs.slots 1 1 } _
            hp0v hle
            (by simp +decide only [setSlot_apply, ↓reduceIte]; exact hz6) <| by
            rw [hvn]; unfold FlatStore.toFlat slotsToFlat FlatVn.toOptPB FlatParams.toPB vnOfSlots bv32 slB
            simp +decide only [setSlot_apply, ↓reduceIte]
            by_cases h1 : fs.slots 1 = 1
            · rw [ite_eq_left h1]; rfl
            · obtain ⟨z3, z4, z5, z6⟩ := hz1 h1
              rw [ite_eq_right h1, z3, z4, z5, z6, ite_eq_right (by decide : (0 : Nat) ≠ 1), sliceRef_zero_bytes]; rfl)
          (fun _ _ _ ⟨_, _, _, _, h⟩ => h) ?_
        rintro cli2 fs2 v ⟨rfl, hv_eq, hz6_2, hsl, _⟩ h1_2 uo
        exact ⟨hz6_2, fun hne => absurd h1_2 hne,
          by unfold FlatStore.toFlat slotsToFlat FlatVn.toOptPB FlatParams.toPB; dsimp only; rw [h1_2, ite_eq_left rfl, hv_eq]; rfl,
          by simp (discharger := omega) only [show ∀ k, 8 < k → fs2.slots k = fs.slots k from fun k hk => uo k (Or.inr hk) (by omega)]; exact hz16,
          ch_pres fun k _ _ => uo k (Or.inr (by omega)) (by omega),
          v1_pres (fun k _ _ => uo k (Or.inr (by omega)) (by omega)) hsl⟩
      · refine step_optSub_flag (flatCtx 4 bs) ChainPB.mergeField m.chain
          (fun v => { m with chain := v }) (fun k => k < 11 ∨ 79 < k)
          (flagSlot := 10) (childD := 99) hce hp1
          (fun p0 val hp0v hle => flatCtx_chain (cli := c) bs { fs with slots := setSlot fs.slots 10 1 } _
            hp0v hle
            (by simp +decide only [setSlot_apply, ↓reduceIte]; exact hz16) <|
            chainRel_congr bs (fs1 := fs) (fun k _ _ => (setSlot_frame (by omega) rfl).symm) <| by
              rcases hch_c with ⟨_, chPB, hm_ch, hcr⟩ | ⟨_, hm_ch, z11, z12, z14, z15, z16, z19⟩
              · rw [hm_ch]; exact hcr
              · rw [hm_ch]; unfold ChainRel FlatStore.toFlat slotsToFlat FlatChain.links4 bv32 bv64 slB
                dsimp only; rw [z11, z12, z14, z15, z16, z19, ite_eq_right (by decide : (0 : Nat) ≠ 1), sliceRef_zero_bytes]
                exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
          (fun _ _ _ h => h.2.2.2) ?_
        rintro cli2 fs2 v ⟨hcr2, hz16_2, hsl, _⟩ h10_2 uo
        exact ⟨by simp (discharger := omega) only [show ∀ k, k ≤ 8 → fs2.slots k = fs.slots k from fun k hk => uo k (Or.inl (by omega)) (by omega)]; exact hz6,
          by simp (discharger := omega) only [show ∀ k, k ≤ 8 → fs2.slots k = fs.slots k from fun k hk => uo k (Or.inl (by omega)) (by omega)]; exact hz1,
          by rw [vn_congr (fun k _ _ => uo k (Or.inl (by omega)) (by omega))]; exact hvn,
          hz16_2, Or.inl ⟨h10_2, v, rfl, hcr2⟩, v1_pres (fun k _ _ => uo k (Or.inr (by omega)) (by omega)) hsl⟩
      · have htb3 : (tagBV == 3#32) = true := (tag_beq_iff (by decide)).mpr (by assumption)
        obtain ⟨prev0, hprev_m, hv1_fs⟩ :
            ∃ prev0 : V1State, PqRatchetState.Inner.merge m.inner tagBV wt (subSlice bs p1 ce) 100 =
              (do let (v, bs') ← mergeMessage V1State.mergeField wt prev0 (subSlice bs p1 ce) 100
                  .ok (some (.v1 v), bs')) ∧ V1Rel bs fs prev0 := by
          rcases hv1_c with ⟨_, v0, hm_in, hv1⟩ | ⟨_, hm_in, hv1⟩
          · exact ⟨v0, by unfold PqRatchetState.Inner.merge; rw [hm_in, ite_eq_left htb3], hv1⟩
          · exact ⟨default, by unfold PqRatchetState.Inner.merge; rw [hm_in, ite_eq_left htb3], hv1⟩
        rw [show ctxDepth 0 = 100 from rfl, hprev_m,
          nested_msg_bind_toOption (f := fun v => some (.v1 v)) (g := fun v => ({ m with inner := v } : PqRatchetState))]
        refine step_subMsg (flatCtx 4 bs) (nv := 0) V1State.mergeField prev0
          (fun v => { m with inner := some (.v1 v) }) (childD := 99) hce hp1 fun p0 val hp0v => ?_
        set fs1 : FlatStore := { fs with slots := setSlot fs.slots 80 1 }
        obtain ⟨hv1n, hv1s⟩ := flatCtx_v1 bs fs1 prev0 (le_trans hp0v hce) (Nat.le_add_right p0 val)
          (v1Rel_congr bs (fun k _ _ => by simp [fs1, show k ≠ 80 by omega]) (.refl _) hv1_fs)
        refine ⟨hv1n, fun cli2 fs2 hsub => ?_⟩
        obtain ⟨v, hmv, rfl, hv1_2, hv1_out⟩ := hv1s cli2 fs2 hsub
        have h80_2 : fs2.slots 80 = 1 := by rw [hv1_out 80 (Or.inl (by decide))]; simp [fs1]
        have uo : ∀ k, k < 80 → fs2.slots k = fs.slots k := fun k hk => by
          rw [hv1_out k (Or.inl (by omega))]; exact setSlot_frame (by omega) rfl
        exact ⟨v, hmv, by simp (discharger := omega) only [uo]; exact hz6,
          by simp (discharger := omega) only [uo]; exact hz1,
          by rw [vn_congr (fun k _ _ => uo k (by omega))]; exact hvn,
          by simp (discharger := omega) only [uo]; exact hz16,
          ch_pres fun k _ _ => uo k (by omega), Or.inl ⟨h80_2, v, rfl, hv1_2⟩⟩
      · exact step_skip hce hp1 ⟨hz6, hz1, hvn, hz16, hch_c, hv1_c⟩
  unfold LoopEquiv at hmain; rw [subSlice_self bs] at hmain; exact hmain
private theorem spqrSplitEval_eq_map {ℓ : Nat} {Pt : Type} (bs : Bytes) :
    ReductionDsl.spqrSplitEval (ℓ := ℓ) (Pt := Pt) bs = ((PqRatchetState.decode bs).toOption).map fun st =>
      (st.inner.map (fun (.v1 v) => (V1State.encodeRaw v).take 64000),
        (st.versionNegotiation.map (ReductionDsl.spqrVnToV (ℓ := ℓ) (Pt := Pt)),
          st.chain.map (ReductionDsl.spqrChainToV (ℓ := ℓ) (Pt := Pt)))) := by
  have hdec : (spqrDecodeState bs).toOption = (PqRatchetState.decode bs).toOption := by
    unfold spqrDecodeState
    cases bs with
    | nil => rfl
    | cons b tl => simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]; cases PqRatchetState.decode (b :: tl) <;> rfl
  unfold ReductionDsl.spqrSplitEval; rw [← hdec]; cases spqrDecodeState bs <;> rfl

end StageB

public section
theorem spqrMDecode_none_iff (bs : CryptoVerification.E2E.Bytes) (ℓ : Nat) (Pt : Type) :
    spqrMDecode bs = none ↔ ReductionDsl.spqrSplitEval (ℓ := ℓ) (Pt := Pt) bs = none := by
  rw [spqrMDecode_eq_flatCtx bs, spqrSplitEval_eq_map bs,
    Option.map_eq_none_iff, Option.map_eq_none_iff, Option.map_eq_none_iff]
  exact (flatCtx_top bs).1
theorem spqrMDecode_some {bs : CryptoVerification.E2E.Bytes} {st : FlatPqState}
    (h : spqrMDecode bs = some st) :
    st.Valid bs.length ∧
    ∀ (ℓ : Nat) (Pt : Type),
      ReductionDsl.spqrSplitEval (ℓ := ℓ) (Pt := Pt) bs = some (st.toParts bs) := by
  rw [spqrMDecode_eq_flatCtx bs] at h
  cases hfc : flatCtx 5 bs 0 0 0 bs.length {} with
  | none => simp [hfc] at h
  | some pr =>
    rcases pr with ⟨cli', fs'⟩; rw [hfc] at h; simp only [Option.map_some, Option.some.injEq] at h
    obtain ⟨hwf, hlc, _, _⟩ := flatCtx_valid bs 5 0 0 0 bs.length {} le_rfl (Nat.zero_le _)
      (by decide) (storeWF_init bs.length) (by simp [listCost]) (by omega) (by omega) cli' fs' hfc
    obtain ⟨stPB, hdec, hrel⟩ := (flatCtx_top bs).2 cli' fs' hfc
    exact ⟨h ▸ toFlat_valid_of_storeWF hwf hlc,
      fun ℓ Pt => by rw [spqrSplitEval_eq_map bs, hdec, Option.map_some, topRel_toParts bs hrel, h]⟩
end

end Computational.Proofs.WordRAM.Compile.Templates.SpqrSplitPure
