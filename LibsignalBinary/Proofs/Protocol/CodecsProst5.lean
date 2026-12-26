/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Specifications.LibsignalSignalMessage
import LibsignalBinary.Proofs.Protocol.CodecsProst2

/-!
# `prost::encoding::skip_field` Pure Lemmas (`Protocol.CodecsProst5`)

Proves pure `skipField`/`skipGroup` suffix & fuel-invariance lemmas and cursor-chaining helpers
for `prostSkipFieldAtom` (`P042`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsProst5

open AtomSep (Dfrac ptsTo ptsTo_append)
open CryptoVerification.LibsignalProtoCodec (
  WireType decodeVarint decodeKey skipBytes skipScalar skipField skipGroup
)
open LibsignalBinary.Proofs.Protocol.CodecsProst2 (decodeVarintAux_suffix)

/-! ## 1. Pure `skipField` / `skipGroup` Suffix & Fuel-Invariance Lemmas -/

theorem drop_chain {bs cur next : List (BitVec 8)} (h1 : cur.length ≤ bs.length)
    (hd1 : cur = bs.drop (bs.length - cur.length)) (h2 : next.length ≤ cur.length)
    (hd2 : next = cur.drop (cur.length - next.length)) :
    next.length ≤ bs.length ∧ next = bs.drop (bs.length - next.length) := by
  refine ⟨by omega, ?_⟩
  have hk : bs.length - cur.length + (cur.length - next.length) = bs.length - next.length := by omega
  calc next = cur.drop (cur.length - next.length) := hd2
    _ = (bs.drop (bs.length - cur.length)).drop (cur.length - next.length) :=
        congrArg (List.drop (cur.length - next.length)) hd1
    _ = bs.drop (bs.length - cur.length + (cur.length - next.length)) := List.drop_drop
    _ = bs.drop (bs.length - next.length) := by rw [hk]

theorem suffix_of_drop_k {s rest : List (BitVec 8)} {k : Nat}
    (hle : k ≤ s.length) (hd : rest = s.drop k) :
    rest.length ≤ s.length ∧ rest = s.drop (s.length - rest.length) := by
  have hl : rest.length = s.length - k := by rw [hd, List.length_drop]
  exact ⟨by omega, by rw [hl, hd]; congr 1; omega⟩

theorem decodeKey_some_drop {bs rest : List (BitVec 8)} {tag : Nat} {wt : WireType}
    (hok : decodeKey bs = some ((tag, wt), rest)) :
    rest.length < bs.length ∧ rest = bs.drop (bs.length - rest.length) := by
  unfold decodeKey at hok
  cases hdv : decodeVarint bs with
  | none => simp [hdv] at hok
  | some p =>
    obtain ⟨key, rest0⟩ := p
    simp only [hdv] at hok
    by_cases h32 : 4294967296 ≤ key.toNat
    · simp [h32] at hok
    · simp only [h32, ite_false] at hok
      cases hwt : WireType.ofNat? (key.toNat % 8) with
      | none => simp [hwt] at hok
      | some wt0 =>
        simp only [hwt] at hok
        by_cases htag : key.toNat / 8 < 1
        · simp [htag] at hok
        · simp only [htag, ite_false, Option.some.injEq, Prod.mk.injEq] at hok
          rcases hok with ⟨_, rfl⟩
          obtain ⟨k, hk1, hkle, hdr⟩ := decodeVarintAux_suffix bs 0 0 key rest0 hdv
          have hl : rest0.length = bs.length - k := by rw [hdr, List.length_drop]
          exact ⟨by omega, by rw [hl, hdr]; congr 1; omega⟩

theorem skipScalar_some_suffix {wt : WireType} {bs bs' : List (BitVec 8)}
    (hok : skipScalar wt bs = some bs') :
    bs'.length ≤ bs.length ∧ bs' = bs.drop (bs.length - bs'.length) := by
  cases wt with
  | varint =>
    simp only [skipScalar, Option.map_eq_some_iff] at hok
    obtain ⟨⟨v, r⟩, hdv, rfl⟩ := hok
    obtain ⟨k, _, hkle, hdr⟩ := decodeVarintAux_suffix bs 0 0 v r hdv
    exact suffix_of_drop_k hkle hdr
  | thirtyTwoBit =>
    simp only [skipScalar, skipBytes] at hok
    by_cases hlt : bs.length < 4
    · simp [hlt] at hok
    · simp only [hlt, ite_false, Option.some.injEq] at hok
      exact suffix_of_drop_k (by omega) hok.symm
  | sixtyFourBit =>
    simp only [skipScalar, skipBytes] at hok
    by_cases hlt : bs.length < 8
    · simp [hlt] at hok
    · simp only [hlt, ite_false, Option.some.injEq] at hok
      exact suffix_of_drop_k (by omega) hok.symm
  | lengthDelimited =>
    simp only [skipScalar] at hok
    cases hdv : decodeVarint bs with
    | none => simp [hdv] at hok
    | some p =>
      obtain ⟨len, rest⟩ := p
      simp only [hdv, skipBytes] at hok
      by_cases hlt : rest.length < len.toNat
      · simp [hlt] at hok
      · simp only [hlt, ite_false, Option.some.injEq] at hok
        obtain ⟨k, _, hkle, hdr⟩ := decodeVarintAux_suffix bs 0 0 len rest hdv
        have hs1 := suffix_of_drop_k hkle hdr
        have hs2 := suffix_of_drop_k (by omega : len.toNat ≤ rest.length) hok.symm
        exact drop_chain hs1.1 hs1.2 hs2.1 hs2.2
  | startGroup => simp [skipScalar] at hok
  | endGroup => simp [skipScalar] at hok

mutual

theorem skipField_some_suffix {fuel depth tag : Nat} {wt : WireType} {bs bs' : List (BitVec 8)}
    (hok : skipField fuel depth tag wt bs = some bs') :
    bs'.length ≤ bs.length ∧ bs' = bs.drop (bs.length - bs'.length) := by
  cases fuel with
  | zero => simp [skipField] at hok
  | succ f =>
    unfold skipField at hok
    by_cases hd : depth = 0
    · simp [hd] at hok
    · simp only [hd, ite_false] at hok
      cases wt with
      | endGroup => simp at hok
      | startGroup => exact skipGroup_some_suffix hok
      | varint | sixtyFourBit | lengthDelimited | thirtyTwoBit =>
        exact skipScalar_some_suffix hok

theorem skipGroup_some_suffix {fuel depth tag : Nat} {bs bs' : List (BitVec 8)}
    (hok : skipGroup fuel depth tag bs = some bs') :
    bs'.length ≤ bs.length ∧ bs' = bs.drop (bs.length - bs'.length) := by
  cases fuel with
  | zero => simp [skipGroup] at hok
  | succ f =>
    unfold skipGroup at hok
    cases hdk : decodeKey bs with
    | none => simp [hdk] at hok
    | some p =>
      obtain ⟨⟨itag, iwt⟩, rest⟩ := p
      have hds := decodeKey_some_drop hdk
      simp only [hdk] at hok
      cases iwt with
      | endGroup =>
        by_cases heq : itag = tag
        · simp only [heq, ite_true, Option.some.injEq] at hok
          subst hok; exact ⟨by omega, hds.2⟩
        · simp [heq] at hok
      | varint =>
        cases hsf : skipField f (depth - 1) itag .varint rest with
        | none => simp [hsf] at hok
        | some rest' =>
          simp only [hsf] at hok
          have hs1 := skipField_some_suffix hsf
          have hs2 := skipGroup_some_suffix hok
          exact drop_chain (by omega) hds.2 (drop_chain hs1.1 hs1.2 hs2.1 hs2.2).1
            (drop_chain hs1.1 hs1.2 hs2.1 hs2.2).2
      | sixtyFourBit =>
        cases hsf : skipField f (depth - 1) itag .sixtyFourBit rest with
        | none => simp [hsf] at hok
        | some rest' =>
          simp only [hsf] at hok
          have hs1 := skipField_some_suffix hsf
          have hs2 := skipGroup_some_suffix hok
          exact drop_chain (by omega) hds.2 (drop_chain hs1.1 hs1.2 hs2.1 hs2.2).1
            (drop_chain hs1.1 hs1.2 hs2.1 hs2.2).2
      | lengthDelimited =>
        cases hsf : skipField f (depth - 1) itag .lengthDelimited rest with
        | none => simp [hsf] at hok
        | some rest' =>
          simp only [hsf] at hok
          have hs1 := skipField_some_suffix hsf
          have hs2 := skipGroup_some_suffix hok
          exact drop_chain (by omega) hds.2 (drop_chain hs1.1 hs1.2 hs2.1 hs2.2).1
            (drop_chain hs1.1 hs1.2 hs2.1 hs2.2).2
      | startGroup =>
        cases hsf : skipField f (depth - 1) itag .startGroup rest with
        | none => simp [hsf] at hok
        | some rest' =>
          simp only [hsf] at hok
          have hs1 := skipField_some_suffix hsf
          have hs2 := skipGroup_some_suffix hok
          exact drop_chain (by omega) hds.2 (drop_chain hs1.1 hs1.2 hs2.1 hs2.2).1
            (drop_chain hs1.1 hs1.2 hs2.1 hs2.2).2
      | thirtyTwoBit =>
        cases hsf : skipField f (depth - 1) itag .thirtyTwoBit rest with
        | none => simp [hsf] at hok
        | some rest' =>
          simp only [hsf] at hok
          have hs1 := skipField_some_suffix hsf
          have hs2 := skipGroup_some_suffix hok
          exact drop_chain (by omega) hds.2 (drop_chain hs1.1 hs1.2 hs2.1 hs2.2).1
            (drop_chain hs1.1 hs1.2 hs2.1 hs2.2).2

end

private theorem skipGroup_step_nonEndGroup {fuel depth tag itag : Nat} {iwt : WireType}
    {bs rest : List (BitVec 8)}
    (hdk : decodeKey bs = some ((itag, iwt), rest)) (hne : iwt ≠ .endGroup) :
    skipGroup (fuel + 1) depth tag bs =
      match skipField fuel (depth - 1) itag iwt rest with
      | none => none
      | some rest' => skipGroup fuel depth tag rest' := by
  cases iwt <;> first
    | exact absurd rfl hne
    | (simp only [skipGroup, hdk]; cases skipField fuel (depth - 1) itag _ rest <;> rfl)

mutual

theorem skipField_fuel_eq : ∀ {f1 f2 depth tag : Nat} {wt : WireType} {bs : List (BitVec 8)},
    2 * bs.length + 2 ≤ f1 → 2 * bs.length + 2 ≤ f2 →
    skipField f1 depth tag wt bs = skipField f2 depth tag wt bs
  | 0, _, _, _, _, _, hf1, _ => absurd hf1 (by omega)
  | _ + 1, 0, _, _, _, _, _, hf2 => absurd hf2 (by omega)
  | f1 + 1, f2 + 1, depth, tag, wt, bs, hf1, hf2 => by
    simp only [skipField]
    by_cases hd : depth = 0
    · simp [hd]
    · simp only [hd, ↓reduceIte]
      cases wt with
      | startGroup => exact skipGroup_fuel_eq (bs := bs) (by omega) (by omega)
      | endGroup | varint | sixtyFourBit | lengthDelimited | thirtyTwoBit => rfl

theorem skipGroup_fuel_eq : ∀ {f1 f2 depth tag : Nat} {bs : List (BitVec 8)},
    2 * bs.length + 1 ≤ f1 → 2 * bs.length + 1 ≤ f2 →
    skipGroup f1 depth tag bs = skipGroup f2 depth tag bs
  | 0, _, _, _, _, hf1, _ => absurd hf1 (by omega)
  | _ + 1, 0, _, _, _, _, hf2 => absurd hf2 (by omega)
  | f1 + 1, f2 + 1, depth, tag, bs, hf1, hf2 => by
    cases hdk : decodeKey bs with
    | none => simp [skipGroup, hdk]
    | some p =>
      obtain ⟨⟨itag, iwt⟩, rest⟩ := p
      have hlt := (decodeKey_some_drop hdk).1
      by_cases heg : iwt = .endGroup
      · subst heg; simp [skipGroup, hdk]
      · rw [skipGroup_step_nonEndGroup hdk heg, skipGroup_step_nonEndGroup hdk heg]
        rw [skipField_fuel_eq (f1 := f1) (f2 := f2) (wt := iwt) (bs := rest) (by omega) (by omega)]
        cases hres : skipField f2 (depth - 1) itag iwt rest with
        | none => rfl
        | some rest' =>
          have := (skipField_some_suffix hres).1
          exact skipGroup_fuel_eq (bs := rest') (by omega) (by omega)

end

theorem skipGroup_of_decodeVarint_none {fuel depth tag : Nat} {curBs : List (BitVec 8)}
    (h : decodeVarint curBs = none) :
    skipGroup (fuel + 1) depth tag curBs = none := by
  unfold skipGroup decodeKey; simp [h]

theorem skipGroup_of_key_ge32 {fuel depth tag : Nat} {curBs rest : List (BitVec 8)}
    {key : BitVec 64} (hdv : decodeVarint curBs = some (key, rest)) (hge : 2 ^ 32 ≤ key.toNat) :
    skipGroup (fuel + 1) depth tag curBs = none := by
  have hge' : 4294967296 ≤ key.toNat := by omega
  unfold skipGroup decodeKey; simp [hdv, hge']

theorem skipGroup_of_wt_none {fuel depth tag : Nat} {curBs rest : List (BitVec 8)}
    {key : BitVec 64} (hdv : decodeVarint curBs = some (key, rest))
    (hlt : key.toNat < 2 ^ 32) (hwt : WireType.ofNat? (key.toNat % 8) = none) :
    skipGroup (fuel + 1) depth tag curBs = none := by
  have hlt' : ¬ (4294967296 ≤ key.toNat) := by omega
  unfold skipGroup decodeKey; simp [hdv, hlt', hwt]

theorem skipGroup_of_tag_zero {fuel depth tag : Nat} {curBs rest : List (BitVec 8)}
    {key : BitVec 64} {iwt : WireType} (hdv : decodeVarint curBs = some (key, rest))
    (hlt : key.toNat < 2 ^ 32) (hwt : WireType.ofNat? (key.toNat % 8) = some iwt)
    (htag : key.toNat / 8 = 0) :
    skipGroup (fuel + 1) depth tag curBs = none := by
  have hlt' : ¬ (4294967296 ≤ key.toNat) := by omega
  unfold skipGroup decodeKey; simp [hdv, hlt', hwt, htag]

theorem skipGroup_endGroup {fuel depth tag : Nat} {curBs rest : List (BitVec 8)}
    {key : BitVec 64} (hdv : decodeVarint curBs = some (key, rest))
    (hlt : key.toNat < 2 ^ 32) (hwt : WireType.ofNat? (key.toNat % 8) = some .endGroup)
    (htag : 1 ≤ key.toNat / 8) :
    skipGroup (fuel + 1) depth tag curBs =
      if key.toNat / 8 = tag then some rest else none := by
  have hlt' : ¬ (4294967296 ≤ key.toNat) := by omega
  have htag' : ¬ (key.toNat < 8) := by omega
  unfold skipGroup decodeKey
  simp [hdv, hlt', hwt, htag']

theorem skipGroup_nonEndGroup {depth' tag : Nat} {curBs rest : List (BitVec 8)}
    {key : BitVec 64} {iwt : WireType} (hdv : decodeVarint curBs = some (key, rest))
    (hlt : key.toNat < 2 ^ 32) (hwt : WireType.ofNat? (key.toNat % 8) = some iwt)
    (hne : iwt ≠ .endGroup) (htag : 1 ≤ key.toNat / 8) :
    skipGroup (2 * curBs.length + 1) (depth' + 1) tag curBs =
      match skipField (2 * rest.length + 2) depth' (key.toNat / 8) iwt rest with
      | none => none
      | some rest' => skipGroup (2 * rest'.length + 1) (depth' + 1) tag rest' := by
  have hlt' : ¬ (4294967296 ≤ key.toNat) := by omega
  have htag' : ¬ (key.toNat < 8) := by omega
  have hdk : decodeKey curBs = some ((key.toNat / 8, iwt), rest) := by
    unfold decodeKey; simp [hdv, hlt', hwt, htag']
  have hrest_lt := (decodeKey_some_drop hdk).1
  conv_lhs => unfold skipGroup
  simp only [hdk, Nat.add_sub_cancel]
  cases iwt with
  | endGroup => exact absurd rfl hne
  | varint =>
    rw [skipField_fuel_eq (f1 := 2 * curBs.length) (f2 := 2 * rest.length + 2) (wt := .varint) (by omega) (by omega)]
    cases hsf : skipField (2 * rest.length + 2) depth' (key.toNat / 8) .varint rest with
    | none => rfl
    | some rest' => have := (skipField_some_suffix hsf).1; exact skipGroup_fuel_eq (by omega) (by omega)
  | sixtyFourBit =>
    rw [skipField_fuel_eq (f1 := 2 * curBs.length) (f2 := 2 * rest.length + 2) (wt := .sixtyFourBit) (by omega) (by omega)]
    cases hsf : skipField (2 * rest.length + 2) depth' (key.toNat / 8) .sixtyFourBit rest with
    | none => rfl
    | some rest' => have := (skipField_some_suffix hsf).1; exact skipGroup_fuel_eq (by omega) (by omega)
  | lengthDelimited =>
    rw [skipField_fuel_eq (f1 := 2 * curBs.length) (f2 := 2 * rest.length + 2) (wt := .lengthDelimited) (by omega) (by omega)]
    cases hsf : skipField (2 * rest.length + 2) depth' (key.toNat / 8) .lengthDelimited rest with
    | none => rfl
    | some rest' => have := (skipField_some_suffix hsf).1; exact skipGroup_fuel_eq (by omega) (by omega)
  | startGroup =>
    rw [skipField_fuel_eq (f1 := 2 * curBs.length) (f2 := 2 * rest.length + 2) (wt := .startGroup) (by omega) (by omega)]
    cases hsf : skipField (2 * rest.length + 2) depth' (key.toNat / 8) .startGroup rest with
    | none => rfl
    | some rest' => have := (skipField_some_suffix hsf).1; exact skipGroup_fuel_eq (by omega) (by omega)
  | thirtyTwoBit =>
    rw [skipField_fuel_eq (f1 := 2 * curBs.length) (f2 := 2 * rest.length + 2) (wt := .thirtyTwoBit) (by omega) (by omega)]
    cases hsf : skipField (2 * rest.length + 2) depth' (key.toNat / 8) .thirtyTwoBit rest with
    | none => rfl
    | some rest' => have := (skipField_some_suffix hsf).1; exact skipGroup_fuel_eq (by omega) (by omega)

/-! ## 2. BitVector, Key-Decode, & Cursor-Chaining Helpers -/

theorem cursor_chain_ptr (dataPtr : BitVec 64) {bsLen curLen nextLen : Nat}
    (hbs_lt : bsLen < 2 ^ 64) (hcur : curLen ≤ bsLen) (hnext : nextLen ≤ curLen) :
    dataPtr + BitVec.ofNat 64 (bsLen - curLen) + BitVec.ofNat 64 (curLen - nextLen) =
      dataPtr + BitVec.ofNat 64 (bsLen - nextLen) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add]
  simp only [BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : bsLen - curLen < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : curLen - nextLen < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : bsLen - curLen + (curLen - nextLen) < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : bsLen - nextLen < 2 ^ 64)]
  omega

theorem ptsTo_split_at_drop {dataPtr : BitVec 64} {dq : Dfrac} {bs curBs : List (BitVec 8)}
    (hbnd : dataPtr.toNat + bs.length ≤ 2 ^ 64) (hle : curBs.length ≤ bs.length)
    (hdrop : curBs = bs.drop (bs.length - curBs.length)) :
    ptsTo dataPtr dq bs = (ptsTo dataPtr dq (bs.take (bs.length - curBs.length)) ∗
      ptsTo (dataPtr + BitVec.ofNat 64 (bs.length - curBs.length)) dq curBs) := by
  have hcat : bs.take (bs.length - curBs.length) ++ curBs = bs := by
    conv_lhs => arg 2; rw [hdrop]
    exact List.take_append_drop _ _
  have htl : (bs.take (bs.length - curBs.length)).length = bs.length - curBs.length :=
    List.length_take_of_le (by omega)
  have hap := ptsTo_append (addr := dataPtr) (dq := dq)
    (bs1 := bs.take (bs.length - curBs.length)) (bs2 := curBs)
    (by rw [htl]; omega)
  rw [hcat, htl] at hap; exact hap

theorem wireType_ofNat_of_lt6 {v : BitVec 64} (hlt : v < 6#64) :
    ∃ wt : WireType, WireType.ofNat? v.toNat = some wt ∧ v = BitVec.ofNat 64 wt.toNat := by
  have hv : v.toNat < 6 := by
    have h := BitVec.lt_def.mp hlt; change v.toNat < 6 at h; exact h
  match hm : v.toNat with
  | 0 => exact ⟨.varint, rfl, BitVec.eq_of_toNat_eq (by rw [hm]; rfl)⟩
  | 1 => exact ⟨.sixtyFourBit, rfl, BitVec.eq_of_toNat_eq (by rw [hm]; rfl)⟩
  | 2 => exact ⟨.lengthDelimited, rfl, BitVec.eq_of_toNat_eq (by rw [hm]; rfl)⟩
  | 3 => exact ⟨.startGroup, rfl, BitVec.eq_of_toNat_eq (by rw [hm]; rfl)⟩
  | 4 => exact ⟨.endGroup, rfl, BitVec.eq_of_toNat_eq (by rw [hm]; rfl)⟩
  | 5 => exact ⟨.thirtyTwoBit, rfl, BitVec.eq_of_toNat_eq (by rw [hm]; rfl)⟩
  | n + 6 => omega

theorem wireType_ofNat_of_ge6 {v : BitVec 64} (hge : 6#64 ≤ v) :
    WireType.ofNat? v.toNat = none := by
  have hv : 6 ≤ v.toNat := by
    have h := BitVec.le_def.mp hge; change 6 ≤ v.toNat at h; exact h
  match hm : v.toNat with
  | 0 | 1 | 2 | 3 | 4 | 5 => omega
  | _ + 6 => rfl

theorem key_and7_toNat (key : BitVec 64) : (key &&& 0x7#64).toNat = key.toNat % 8 := by
  rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod key.toNat 3

theorem key_hi32_iff {key : BitVec 64} :
    ((key >>> 32 == 0#64) = true) ↔ key.toNat < 2 ^ 32 := by
  rw [beq_iff_eq]
  constructor
  · intro h
    have ht := congrArg BitVec.toNat h
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at ht
    change key.toNat / 2 ^ 32 = 0 at ht; omega
  · intro hlt
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    change key.toNat / 2 ^ 32 = 0; omega


end LibsignalBinary.Proofs.Protocol.CodecsProst5
