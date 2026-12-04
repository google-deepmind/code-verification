/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProst2 -- proof-setup: allow-public-import

/-!
# `prost::encoding::skip_field` Pure Lemmas & Shared Epilogues (`Protocol.CodecsProst5`)

Proves pure `skipField`/`skipGroup` suffix & fuel-invariance lemmas, cursor-chaining helpers, and
shared epilogues (`+0x1fc`, `+0x284`, `+0x280`, `+0x2a0`, `+0x1c4`, `+0x26c`) for
`prostSkipFieldAtom` (`P042`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsProst5

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepExists
  ptsTo_append ptsToUninit_add
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalProtoCodec (
  WireType decodeVarint decodeKey skipBytes skipScalar skipField skipGroup
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (speTagBaseWord)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (ProtocolExtWire)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  prostSkipFieldAtom ProstBufCursorOwn ProstDecodeErr0Own prostSkipFieldSpec
)
open LibsignalBinary.Proofs.Protocol.CodecsProst2 (
  Saved23 cursor_advance_bound prostKindNonOwning_of_word prostDecodeErr0Own_of_inner
  ptsToU64_pair_eq slice16_to_uninit
  reaches_to_frame
  reaches_materialize_uninit_from_2nd reaches_replace_from_2nd
  reaches_forget_ptsTo_from_2nd reaches_bupd_from_2nd
  decodeVarintAux_suffix
)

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

/-! ## 3. Stack Frame & Shared Epilogues (`+0x1fc`, `+0x284`, `+0x280`, `+0x2a0`, `+0x1c4`, `+0x26c`) -/

@[expose] def SkipSavedStack (depth sn : Nat) (rb : MachineRegs) : SepProp :=
  StackBelow (rb.sp - 96#64) (96 * (depth + 1) + 192 + sn - 96) ∗
  ptsTo (rb.sp - 96#64 + 48#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsTo (rb.sp - 96#64 + 64#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
  ptsTo (rb.sp - 96#64 + 80#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)

@[expose] def SkipPost (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (wt : WireType) (tag : BitVec 32) (depth : Nat)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (pa sa sn : Nat) (rb : MachineRegs) : BitVec 64 → SepProp :=
  fun pc' => ⌜pc' = rb.x30⌝ ∗ sepExists fun rb' => ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
    StackBelow rb.sp (96 * (depth + 1) + 192 + sn) ∗
    (prostSkipFieldSpec heap block wt tag depth bufPtrPtr slicePtr dataPtr dq bs pa sa sn).post rb rb'

theorem skipPost_some (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (wt : WireType) (tag : BitVec 32) (depth : Nat)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs bs' : List (BitVec 8))
    (pa sa sn : Nat) (rb : MachineRegs)
    (hskip : skipField (2 * bs.length + 2) depth tag.toNat wt bs = some bs') :
    SkipPost heap block wt tag depth bufPtrPtr slicePtr dataPtr dq bs pa sa sn rb =
      fun pc' => ⌜pc' = rb.x30⌝ ∗ sepExists fun rb' => ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb.sp (96 * (depth + 1) + 192 + sn) ∗
        (⌜rb'.x0 = 0#64⌝ ∗
          ProstBufCursorOwn bufPtrPtr slicePtr
            (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
          ptsTo dataPtr dq bs ∗ heap pa sa) := by
  ext pc'; dsimp only [SkipPost, prostSkipFieldSpec]; rw [hskip]

theorem skipPost_none (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (wt : WireType) (tag : BitVec 32) (depth : Nat)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (pa sa sn : Nat) (rb : MachineRegs)
    (hskip : skipField (2 * bs.length + 2) depth tag.toNat wt bs = none) :
    SkipPost heap block wt tag depth bufPtrPtr slicePtr dataPtr dq bs pa sa sn rb =
      fun pc' => ⌜pc' = rb.x30⌝ ∗ sepExists fun rb' => ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb.sp (96 * (depth + 1) + 192 + sn) ∗
        (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
          ptsTo dataPtr dq bs ∗ ProstDecodeErr0Own block rb'.x0 ∗
          heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72)) := by
  ext pc'; dsimp only [SkipPost, prostSkipFieldSpec]; rw [hskip]

theorem sp96_bound_48 {sp : BitVec 64} (hsp_bound : 96 ≤ sp.toNat) :
    (sp - 96#64).toNat + 48 ≤ 2 ^ 64 := by
  have hlt := sp.isLt
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (show (96#64).toNat ≤ sp.toNat from hsp_bound))]
  simp only [BitVec.toNat_ofNat]; omega

theorem skip_ret_err_at_1fc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {heap : Nat → Nat → SepProp}
    {block : BitVec 64 → Nat → SepProp}
    {wt : WireType} {tag : BitVec 32} {depth : Nat}
    {bufPtrPtr slicePtr dataPtr errPtr : BitVec 64}
    {dq : Dfrac} {bs : List (BitVec 8)} {pa sa sn : Nat} {rb rbCur : MachineRegs}
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 96 ≤ rb.sp.toNat)
    (hskip : skipField (2 * bs.length + 2) depth tag.toNat wt bs = none)
    (hcs : Saved23 rb rbCur) (hcode : ctx ⊢ CodeAtomLoaded prostSkipFieldAtom pl)
    (hr : rbCur.x0 = errPtr ∧ rbCur.sp = rb.sp - 96#64) :
    Reaches onExit (pl.atomAddr prostSkipFieldAtom.id + 0x1fc#64)
      (ctx ∗ regsOwn rbCur ∗
        (ptsToUninit (rb.sp - 96#64) 48 ∗ SkipSavedStack depth sn rb ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
          ptsTo dataPtr dq bs ∗ ProstDecodeErr0Own block errPtr ∗
          heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72)))
      (SkipPost heap block wt tag depth bufPtrPtr slicePtr dataPtr dq bs pa sa sn rb) := by
  obtain ⟨hx0, hspCur⟩ := hr
  have _hcs := hcs.toCalleeSaved; cases rbCur; dsimp only at hx0 hspCur _hcs
  rw [hx0, hspCur] at _hcs ⊢
  rw [skipPost_none heap block wt tag depth bufPtrPtr slicePtr dataPtr dq bs pa sa sn rb hskip]
  dsimp only [SkipSavedStack]
  sym_steps; sym_stack_free; sym_ret

theorem skip_err_at_284 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {wt : WireType} {tag : BitVec 32} {depth k : Nat}
    {bufPtrPtr slicePtr dataPtr curPtr curLenWord tagWord : BitVec 64}
    {dq : Dfrac} {bs tail40 : List (BitVec 8)} {pa sa : Nat} {rb rbCur : MachineRegs}
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 96 ≤ rb.sp.toNat)
    (hbudget : mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa)
    (hk : 1 ≤ k ∧ k ≤ 9) (htagw : tagWord = 0x8000000000000000#64 ||| BitVec.ofNat 64 k)
    (htail40 : tail40.length = 40)
    (hskip : skipField (2 * bs.length + 2) depth tag.toNat wt bs = none)
    (hcs : Saved23 rb rbCur) (hcode : ctx ⊢ CodeAtomLoaded prostSkipFieldAtom pl)
    (hven288 : pl.veneerAt prostSkipFieldAtom.id 0x288 = none)
    (hwire : ProtocolExtWire onExit pl ctx m) (hspCur : rbCur.sp = rb.sp - 96#64) :
    Reaches onExit (pl.atomAddr prostSkipFieldAtom.id + 0x284#64)
      (ctx ∗ regsOwn rbCur ∗
        (ptsTo (rb.sp - 96#64) .full (leBytes64 tagWord ++ tail40) ∗
          SkipSavedStack depth m.mallocStackNeed rb ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗
          ptsToU64 slicePtr .full curPtr ∗ ptsToU64 (slicePtr + 8#64) .full curLenWord ∗
          ptsTo dataPtr dq bs ∗ m.Heap pa sa))
      (SkipPost m.Heap m.Block wt tag depth bufPtrPtr slicePtr dataPtr dq bs pa sa m.mallocStackNeed rb) := by
  have _hcs := hcs.toCalleeSaved; cases rbCur; dsimp only at hspCur _hcs; rw [hspCur] at _hcs ⊢
  rw [skipPost_none m.Heap m.Block wt tag depth bufPtrPtr slicePtr dataPtr dq bs pa sa m.mallocStackNeed rb hskip]
  dsimp only [SkipSavedStack]
  sym_steps
  have hpure_err : (rb.sp - 96#64).toNat + 48 ≤ 2 ^ 64 ∧
      (leBytes64 tagWord ++ tail40).length = 48 ∧
      mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa :=
    ⟨sp96_bound_48 hsp_bound, by rw [List.length_append, htail40]; rfl, hbudget.1, hbudget.2⟩
  sym_call (hwire.prost_err_from_ok (rb.sp - 96#64) .full (leBytes64 tagWord ++ tail40) pa sa)
  refine reaches_forget_ptsTo_from_2nd (rb.sp - 96#64) (leBytes64 tagWord ++ tail40) 48
    (by rw [List.length_append, htail40]; rfl) (by sep_frame; exact Entails.rfl) ?_
  have htag_add : tagWord = speTagBaseWord + BitVec.ofNat 64 k := by
    rcases hk with ⟨hk1, hk9⟩
    interval_cases k <;> exact htagw
  refine reaches_replace_from_2nd
    (prostDecodeErr0Own_of_inner m.Block _ _
      (prostKindNonOwning_of_word tail40 htail40 (by omega) htag_add))
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_from_2nd (slice16_to_uninit slicePtr curPtr curLenWord)
    (by sep_frame; exact Entails.rfl) ?_
  sym_steps; sym_stack_free; sym_ret

theorem skip_err_at_280 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {wt : WireType} {tag : BitVec 32} {depth k : Nat}
    {bufPtrPtr slicePtr dataPtr curPtr curLenWord tagWord : BitVec 64}
    {dq : Dfrac} {bs : List (BitVec 8)} {pa sa : Nat} {rb rbCur : MachineRegs}
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 96 ≤ rb.sp.toNat)
    (hbudget : mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa)
    (hk : 1 ≤ k ∧ k ≤ 9) (htagw : tagWord = 0x8000000000000000#64 ||| BitVec.ofNat 64 k)
    (hskip : skipField (2 * bs.length + 2) depth tag.toNat wt bs = none)
    (hcs : Saved23 rb rbCur) (hcode : ctx ⊢ CodeAtomLoaded prostSkipFieldAtom pl)
    (hven288 : pl.veneerAt prostSkipFieldAtom.id 0x288 = none)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hr : rbCur.x8 = tagWord ∧ rbCur.sp = rb.sp - 96#64) :
    Reaches onExit (pl.atomAddr prostSkipFieldAtom.id + 0x280#64)
      (ctx ∗ regsOwn rbCur ∗
        (ptsToUninit (rb.sp - 96#64) 48 ∗
          SkipSavedStack depth m.mallocStackNeed rb ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗
          ptsToU64 slicePtr .full curPtr ∗ ptsToU64 (slicePtr + 8#64) .full curLenWord ∗
          ptsTo dataPtr dq bs ∗ m.Heap pa sa))
      (SkipPost m.Heap m.Block wt tag depth bufPtrPtr slicePtr dataPtr dq bs pa sa m.mallocStackNeed rb) := by
  obtain ⟨hx8, hspCur⟩ := hr
  rcases hcs with ⟨e23, e24, e25, e26, e27, e28, d8, d9, d10, d11, d12, d13, d14, d15⟩
  cases rbCur; dsimp only at hx8 hspCur e23 e24 e25 e26 e27 e28 d8 d9 d10 d11 d12 d13 d14 d15
  rw [hx8, hspCur]
  rw [ptsToUninit_add (addr := rb.sp - 96#64) (m := 8) (n := 40) (by decide)]
  sym_steps to 0x284
  refine reaches_materialize_uninit_from_2nd (rb.sp - 96#64 + 8#64) 40
    (by sep_frame; exact Entails.rfl) fun pad40 hpad40 => ?_
  have hm48 : (ptsTo (rb.sp - 96#64) .full (leBytes64 tagWord) ∗
      ptsTo (rb.sp - 96#64 + 8#64) .full pad40) =
      ptsTo (rb.sp - 96#64) .full (leBytes64 tagWord ++ pad40) := by
    have hl8 : (leBytes64 tagWord).length = 8 := by simp [leBytes64]
    have h := ptsTo_append (addr := rb.sp - 96#64) (dq := .full)
      (bs1 := leBytes64 tagWord) (bs2 := pad40) (by rw [hl8, hpad40]; decide)
    rw [hl8] at h; exact h.symm
  refine reaches_replace_from_2nd (Entails.of_eq hm48) (by sep_frame; exact Entails.rfl) ?_
  apply reaches_to_frame
  refine ⟨_, skip_err_at_284 m (curPtr := curPtr) (curLenWord := curLenWord)
    hsp hsp_bound hbudget hk htagw hpad40 hskip
    ⟨e23, e24, e25, e26, e27, e28, d8, d9, d10, d11, d12, d13, d14, d15⟩
    hcode hven288 hwire rfl, by sep_perm⟩

theorem skip_ok_at_2a0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {heap : Nat → Nat → SepProp}
    {block : BitVec 64 → Nat → SepProp}
    {wt : WireType} {tag : BitVec 32} {depth n : Nat}
    {bufPtrPtr slicePtr dataPtr : BitVec 64}
    {dq : Dfrac} {bs curBs : List (BitVec 8)} {pa sa sn : Nat} {rb rbCur : MachineRegs}
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 96 ≤ rb.sp.toNat) (hbs_lt : bs.length < 2 ^ 64)
    (hbnd_ptr : bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧
      dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hn_le : n ≤ curBs.length) (hcur_le : curBs.length ≤ bs.length)
    (hskip : skipField (2 * bs.length + 2) depth tag.toNat wt bs = some (curBs.drop n))
    (hcs : Saved23 rb rbCur) (hcode : ctx ⊢ CodeAtomLoaded prostSkipFieldAtom pl)
    (hr : rbCur.x0 = BitVec.ofNat 64 n ∧ rbCur.x8 = slicePtr ∧
      rbCur.x9 = BitVec.ofNat 64 curBs.length ∧ rbCur.sp = rb.sp - 96#64) :
    Reaches onExit (pl.atomAddr prostSkipFieldAtom.id + 0x2a0#64)
      (ctx ∗ regsOwn rbCur ∗
        (ptsToUninit (rb.sp - 96#64) 48 ∗ SkipSavedStack depth sn rb ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗
          ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (bs.length - curBs.length)) ∗
          ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 curBs.length) ∗
          ptsTo dataPtr dq bs ∗ heap pa sa))
      (SkipPost heap block wt tag depth bufPtrPtr slicePtr dataPtr dq bs pa sa sn rb) := by
  obtain ⟨hx0, hx8, hx9, hspCur⟩ := hr
  have _hcs := hcs.toCalleeSaved; cases rbCur; dsimp only at hx0 hx8 hx9 hspCur _hcs
  rw [hx0, hx8, hx9, hspCur] at _hcs ⊢
  rw [skipPost_some heap block wt tag depth bufPtrPtr slicePtr dataPtr dq bs (curBs.drop n)
    pa sa sn rb hskip]
  dsimp only [SkipSavedStack]
  refine reaches_replace_from_2nd
    (Entails.of_eq (ptsToU64_pair_eq slicePtr
      (dataPtr + BitVec.ofNat 64 (bs.length - curBs.length))
      (BitVec.ofNat 64 curBs.length)).symm)
    (by sep_frame; exact Entails.rfl) ?_
  sym_steps; sym_stack_free
  have hdlen : (curBs.drop n).length = curBs.length - n := List.length_drop
  have hsub_bv : BitVec.ofNat 64 curBs.length - BitVec.ofNat 64 n =
      BitVec.ofNat 64 (curBs.drop n).length := by
    rw [hdlen]; apply BitVec.eq_of_toNat_eq
    have hle_bv : BitVec.ofNat 64 n ≤ BitVec.ofNat 64 curBs.length := by
      rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hn_le
    rw [BitVec.toNat_sub_of_le hle_bv, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hptr_eq : dataPtr + BitVec.ofNat 64 (bs.length - curBs.length + n) =
      dataPtr + BitVec.ofNat 64 (bs.length - (curBs.drop n).length) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : bs.length - curBs.length + n < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : bs.length - (curBs.drop n).length < 2 ^ 64)]
    omega
  have hnew_bd : (dataPtr + BitVec.ofNat 64 (bs.length - (curBs.drop n).length)).toNat +
      (curBs.drop n).length ≤ 2 ^ 64 := by
    have hc := cursor_advance_bound hbnd_ptr.2.2 (Nat.sub_le bs.length (curBs.drop n).length)
    rw [show bs.length - (bs.length - (curBs.drop n).length) = (curBs.drop n).length by
      rw [hdlen]; omega] at hc
    exact hc
  rw [hsub_bv, hptr_eq, ptsToU64_pair_eq slicePtr]
  sym_ret
  have _ := hnew_bd
  unfold ProstBufCursorOwn
  sep_frame

theorem skip_ok_at_1c4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {heap : Nat → Nat → SepProp}
    {block : BitVec 64 → Nat → SepProp}
    {wt : WireType} {tag : BitVec 32} {depth : Nat}
    {bufPtrPtr slicePtr dataPtr : BitVec 64}
    {dq : Dfrac} {bs curBs : List (BitVec 8)} {pa sa sn : Nat} {rb rbCur : MachineRegs}
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 96 ≤ rb.sp.toNat) (hbs_lt : bs.length < 2 ^ 64)
    (hbnd_ptr : bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧
      dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hcur_le : curBs.length ≤ bs.length)
    (hskip : skipField (2 * bs.length + 2) depth tag.toNat wt bs = some curBs)
    (hcs : Saved23 rb rbCur) (hcode : ctx ⊢ CodeAtomLoaded prostSkipFieldAtom pl)
    (hr : rbCur.x19 = bufPtrPtr ∧ rbCur.sp = rb.sp - 96#64) :
    Reaches onExit (pl.atomAddr prostSkipFieldAtom.id + 0x1c4#64)
      (ctx ∗ regsOwn rbCur ∗
        (ptsToUninit (rb.sp - 96#64) 48 ∗ SkipSavedStack depth sn rb ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗
          ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (bs.length - curBs.length)) ∗
          ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 curBs.length) ∗
          ptsTo dataPtr dq bs ∗ heap pa sa))
      (SkipPost heap block wt tag depth bufPtrPtr slicePtr dataPtr dq bs pa sa sn rb) := by
  obtain ⟨hx19, hspCur⟩ := hr
  rcases hcs with ⟨e23, e24, e25, e26, e27, e28, d8, d9, d10, d11, d12, d13, d14, d15⟩
  cases rbCur; dsimp only at hx19 hspCur e23 e24 e25 e26 e27 e28 d8 d9 d10 d11 d12 d13 d14 d15
  rw [hx19, hspCur]
  sym_steps to 0x2a0
  apply reaches_to_frame
  refine ⟨_, skip_ok_at_2a0 (n := 0) hsp hsp_bound hbs_lt hbnd_ptr (by omega) hcur_le
    (by simpa using hskip)
    ⟨e23, e24, e25, e26, e27, e28, d8, d9, d10, d11, d12, d13, d14, d15⟩
    hcode ⟨rfl, rfl, rfl, rfl⟩, by sep_perm⟩

theorem skip_drop_at_26c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {wt : WireType} {tag : BitVec 32} {depth n : Nat}
    {bufPtrPtr slicePtr dataPtr : BitVec 64}
    {dq : Dfrac} {bs curBs : List (BitVec 8)} {pa sa : Nat} {rb rbCur : MachineRegs}
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 96 ≤ rb.sp.toNat) (hbs_lt : bs.length < 2 ^ 64)
    (hbnd_ptr : bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧
      dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hbudget : mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa)
    (hn_lt : n < 2 ^ 64) (hcur_le : curBs.length ≤ bs.length)
    (hskip_drop : skipField (2 * bs.length + 2) depth tag.toNat wt bs = skipBytes n curBs)
    (hcs : Saved23 rb rbCur) (hcode : ctx ⊢ CodeAtomLoaded prostSkipFieldAtom pl)
    (hven288 : pl.veneerAt prostSkipFieldAtom.id 0x288 = none)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hr : rbCur.x0 = BitVec.ofNat 64 n ∧ rbCur.x19 = bufPtrPtr ∧ rbCur.sp = rb.sp - 96#64) :
    Reaches onExit (pl.atomAddr prostSkipFieldAtom.id + 0x26c#64)
      (ctx ∗ regsOwn rbCur ∗
        (ptsToUninit (rb.sp - 96#64) 48 ∗ SkipSavedStack depth m.mallocStackNeed rb ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗
          ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (bs.length - curBs.length)) ∗
          ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 curBs.length) ∗
          ptsTo dataPtr dq bs ∗ m.Heap pa sa))
      (SkipPost m.Heap m.Block wt tag depth bufPtrPtr slicePtr dataPtr dq bs pa sa m.mallocStackNeed rb) := by
  obtain ⟨hx0, hx19, hspCur⟩ := hr
  rcases hcs with ⟨e23, e24, e25, e26, e27, e28, d8, d9, d10, d11, d12, d13, d14, d15⟩
  cases rbCur; dsimp only at hx0 hx19 hspCur e23 e24 e25 e26 e27 e28 d8 d9 d10 d11 d12 d13 d14 d15
  rw [hx0, hx19, hspCur]
  sym_steps; sym_branch hls
  · have hn_le : n ≤ curBs.length := by
      have h := BitVec.le_def.mp (of_decide_eq_true hls)
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hn_lt, Nat.mod_eq_of_lt (by omega)] at h
      exact h
    have hok : skipField (2 * bs.length + 2) depth tag.toNat wt bs = some (curBs.drop n) := by
      have hnlt : ¬ (curBs.length < n) := by omega
      rw [hskip_drop, skipBytes]; simp [hnlt]
    apply reaches_to_frame
    refine ⟨_, skip_ok_at_2a0 hsp hsp_bound hbs_lt hbnd_ptr hn_le hcur_le hok
      ⟨e23, e24, e25, e26, e27, e28, d8, d9, d10, d11, d12, d13, d14, d15⟩
      hcode ⟨rfl, rfl, rfl, rfl⟩, by sep_perm⟩
  · have hn_gt : curBs.length < n := by
      by_contra hle
      exact (of_decide_eq_false hls) (BitVec.le_def.mpr (by
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hn_lt, Nat.mod_eq_of_lt (by omega)]; omega))
    have hnone : skipField (2 * bs.length + 2) depth tag.toNat wt bs = none := by
      rw [hskip_drop, skipBytes]; simp [hn_gt]
    sym_steps to 0x280
    apply reaches_to_frame
    refine ⟨_, skip_err_at_280 m (k := 7)
      (curPtr := dataPtr + BitVec.ofNat 64 (bs.length - curBs.length))
      (curLenWord := BitVec.ofNat 64 curBs.length)
      hsp hsp_bound hbudget (by omega) rfl hnone
      ⟨e23, e24, e25, e26, e27, e28, d8, d9, d10, d11, d12, d13, d14, d15⟩
      hcode hven288 hwire ⟨rfl, rfl⟩, by sep_perm⟩

end LibsignalBinary.Proofs.Protocol.CodecsProst5
