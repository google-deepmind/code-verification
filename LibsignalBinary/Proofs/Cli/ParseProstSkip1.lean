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
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseProstVarint1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.ProtoVarintSkipBase

/-!
# `libsignal_cli` `prost::encoding::skip_field` Base (`Cli.ParseProstSkip1`)

Defines `cliProstSkipFieldSpec` over `CryptoVerification.LibsignalProtoCodec.skipField` and proves
suffix-preservation, fuel-irrelevance, and `BitVec` key/wire-type helpers. The machine-code
epilogues are transferred from `Spqr.ProtoVarintSkipBase` in `Cli.ParseProstSkip`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.ParseProstSkip1

open Arm64
open Carbon (AbiSpec SepProp Dfrac ptsTo ptsToU64 ptsToUninit)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalProtoCodec (
  WireType decodeVarint decodeKey skipBytes skipScalar skipField skipGroup
)
open LibsignalBinary.Proofs.Cli.ParseProstVarint1 (
  CliProstBufCursorOwn CliProstDecodeErr0Own decodeVarintAux_suffix
)
open LibsignalBinary.Generated.Cli (
  rINvNtCslxaXlBbp2xk_5prost8encoding10skip_fieldQRShECs1I412x8Eqqt_13libsignal_cliAtom
)

abbrev cliSkipFieldAtom :=
  rINvNtCslxaXlBbp2xk_5prost8encoding10skip_fieldQRShECs1I412x8Eqqt_13libsignal_cliAtom

/-! ## 1. `cliProstSkipFieldSpec` & Pure `skipField` / `skipGroup` Lemmas -/

/-- `AbiSpec` for `prost::encoding::skip_field` (`libsignal_cli` instance), stated directly over
`CryptoVerification.LibsignalProtoCodec.skipField (2 * bs.length + 2) depth tag.toNat wt bs`. -/
@[expose] def cliProstSkipFieldSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (wt : WireType) (tag : BitVec 32) (depth : Nat)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail mallocStackNeed : Nat) : AbiSpec where
  stackNeed := 96 * (depth + 1) + 160 + mallocStackNeed
  pre := fun rb =>
    ⌜rb.x0.truncate 8 = BitVec.ofNat 8 wt.toNat ∧
      rb.x1.truncate 32 = tag ∧
      rb.x2 = bufPtrPtr ∧
      rb.x3.truncate 32 = BitVec.ofNat 32 depth ∧
      depth < 2 ^ 32 ∧
      mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail⌝ ∗
    CliProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
    ptsTo dataPtr dq bs ∗
    heap physAvail slotsAvail
  post := fun _ rb' =>
    match skipField (2 * bs.length + 2) depth tag.toNat wt bs with
    | some bs' =>
      ⌜rb'.x0 = 0#64⌝ ∗
      CliProstBufCursorOwn bufPtrPtr slicePtr
        (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
      ptsTo dataPtr dq bs ∗
      heap physAvail slotsAvail
    | none =>
      ptsToU64 bufPtrPtr .full slicePtr ∗
      ptsToUninit slicePtr 16 ∗
      ptsTo dataPtr dq bs ∗
      CliProstDecodeErr0Own block rb'.x0 ∗
      heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72)

theorem cliProstSkipFieldSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (wt : WireType) (tag : BitVec 32) (depth : Nat)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (pa sa sn : Nat) :
    (cliProstSkipFieldSpec heap block wt tag depth bufPtrPtr slicePtr dataPtr dq bs pa sa sn).FrameX16 := by
  refine ⟨fun _ _ => rfl, fun _ _ _ => ?_⟩
  cases skipField (2 * bs.length + 2) depth tag.toNat wt bs <;> rfl

theorem cliProstSkipFieldSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (wt : WireType) (tag : BitVec 32) (depth : Nat)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (pa sa sn : Nat) :
    (cliProstSkipFieldSpec heap block wt tag depth bufPtrPtr slicePtr dataPtr dq bs pa sa sn).FrameX30 := by
  refine ⟨fun _ _ => rfl, fun _ _ _ => ?_⟩
  cases skipField (2 * bs.length + 2) depth tag.toNat wt bs <;> rfl

theorem drop_chain {bs cur next : List (BitVec 8)} (h1 : cur.length ≤ bs.length)
    (hd1 : cur = bs.drop (bs.length - cur.length)) (h2 : next.length ≤ cur.length)
    (hd2 : next = cur.drop (cur.length - next.length)) :
    next.length ≤ bs.length ∧ next = bs.drop (bs.length - next.length) :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintSkipBase.drop_chain h1 hd1 h2 hd2

theorem suffix_of_drop_k {s rest : List (BitVec 8)} {k : Nat}
    (hle : k ≤ s.length) (hd : rest = s.drop k) :
    rest.length ≤ s.length ∧ rest = s.drop (s.length - rest.length) :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintSkipBase.suffix_of_drop_k hle hd

theorem decodeKey_some_drop {bs rest : List (BitVec 8)} {tag : Nat} {wt : WireType}
    (hok : decodeKey bs = some ((tag, wt), rest)) :
    rest.length < bs.length ∧ rest = bs.drop (bs.length - rest.length) := by
  unfold decodeKey at hok; cases hdec : decodeVarint bs with
  | none => simp [hdec] at hok
  | some p =>
    obtain ⟨key, rest0⟩ := p; obtain ⟨k, hk1, hkle, hdrop⟩ := decodeVarintAux_suffix bs 0 0 key rest0 hdec
    simp only [hdec] at hok
    by_cases hgt : 2 ^ 32 ≤ key.toNat
    · simp only [hgt, ↓reduceIte] at hok; cases hok
    · simp only [hgt, ↓reduceIte] at hok; cases hwt : WireType.ofNat? (key.toNat % 8) with
      | none => simp [hwt] at hok
      | some w =>
        simp only [hwt] at hok
        by_cases hlt : key.toNat / 8 < 1
        · simp only [hlt, ↓reduceIte] at hok; cases hok
        · simp only [hlt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hok
          rcases hok with ⟨_, rfl⟩
          exact ⟨by rw [hdrop, List.length_drop]; omega, (suffix_of_drop_k hkle hdrop).2⟩

theorem skipScalar_some_suffix {wt : WireType} {bs bs' : List (BitVec 8)}
    (hok : skipScalar wt bs = some bs') :
    bs'.length ≤ bs.length ∧ bs' = bs.drop (bs.length - bs'.length) := by
  cases wt with
  | varint =>
    dsimp only [skipScalar] at hok
    cases hd : decodeVarint bs with
    | none => simp [hd] at hok
    | some p =>
      simp only [hd, Option.map_some, Option.some.injEq] at hok; subst hok
      obtain ⟨k, _, hkle, hdrop⟩ := decodeVarintAux_suffix bs 0 0 p.1 p.2 hd
      exact suffix_of_drop_k hkle hdrop
  | thirtyTwoBit =>
    dsimp only [skipScalar, skipBytes] at hok
    by_cases h4 : bs.length < 4
    · simp [h4] at hok
    · simp only [h4, ↓reduceIte, Option.some.injEq] at hok; subst hok
      exact suffix_of_drop_k (by omega) rfl
  | sixtyFourBit =>
    dsimp only [skipScalar, skipBytes] at hok
    by_cases h8 : bs.length < 8
    · simp [h8] at hok
    · simp only [h8, ↓reduceIte, Option.some.injEq] at hok; subst hok
      exact suffix_of_drop_k (by omega) rfl
  | lengthDelimited =>
    dsimp only [skipScalar, skipBytes] at hok
    cases hd : decodeVarint bs with
    | none => simp [hd] at hok
    | some p =>
      obtain ⟨len, rest⟩ := p; simp only [hd] at hok
      obtain ⟨k, _, hkle, hdrop⟩ := decodeVarintAux_suffix bs 0 0 len rest hd
      have hs1 := suffix_of_drop_k hkle hdrop
      by_cases hlt : rest.length < len.toNat
      · simp [hlt] at hok
      · simp only [hlt, ↓reduceIte, Option.some.injEq] at hok; subst hok
        have hs2 := suffix_of_drop_k (s := rest) (k := len.toNat) (by omega) rfl
        exact drop_chain hs1.1 hs1.2 hs2.1 hs2.2
  | startGroup | endGroup => simp [skipScalar] at hok

theorem skipGroup_step_nonEndGroup {fuel depth tag itag : Nat} {iwt : WireType}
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

theorem skipField_some_suffix :
    ∀ (fuel depth tag : Nat) (wt : WireType) (bs bs' : List (BitVec 8)),
      skipField fuel depth tag wt bs = some bs' →
      bs'.length ≤ bs.length ∧ bs' = bs.drop (bs.length - bs'.length)
  | 0, _, _, _, _, _, h => by simp [skipField] at h
  | fuel + 1, depth, tag, wt, bs, bs', h => by
    simp only [skipField] at h
    by_cases hd0 : depth = 0
    · simp [hd0] at h
    · simp only [hd0, ↓reduceIte] at h
      cases wt with
      | endGroup => simp at h
      | startGroup => exact skipGroup_some_suffix fuel depth tag bs bs' h
      | varint | sixtyFourBit | lengthDelimited | thirtyTwoBit =>
        exact skipScalar_some_suffix h

theorem skipGroup_some_suffix :
    ∀ (fuel depth tag : Nat) (bs bs' : List (BitVec 8)),
      skipGroup fuel depth tag bs = some bs' →
      bs'.length ≤ bs.length ∧ bs' = bs.drop (bs.length - bs'.length)
  | 0, _, _, _, _, h => by simp [skipGroup] at h
  | fuel + 1, depth, tag, bs, bs', h => by
    cases hdk : decodeKey bs with
    | none => simp [skipGroup, hdk] at h
    | some p =>
      obtain ⟨⟨itag, iwt⟩, rest⟩ := p
      obtain ⟨hlt, hd_rest⟩ := decodeKey_some_drop hdk
      by_cases heg : iwt = .endGroup
      · subst heg; simp only [skipGroup, hdk] at h
        by_cases heq : itag = tag
        · simp only [heq, ↓reduceIte, Option.some.injEq] at h; subst h
          exact ⟨by omega, hd_rest⟩
        · simp [heq] at h
      · rw [skipGroup_step_nonEndGroup hdk heg] at h
        cases hsi : skipField fuel (depth - 1) itag iwt rest with
        | none => simp [hsi] at h
        | some rest' =>
          simp only [hsi] at h
          have hs1 := skipField_some_suffix fuel (depth - 1) itag iwt rest rest' hsi
          have hs1' := drop_chain (by omega) hd_rest hs1.1 hs1.2
          have hs2 := skipGroup_some_suffix fuel depth tag rest' bs' h
          exact drop_chain hs1'.1 hs1'.2 hs2.1 hs2.2

end

mutual

theorem skipField_fuel_irrel :
    ∀ (f1 f2 depth tag : Nat) (wt : WireType) (bs : List (BitVec 8)),
      2 * bs.length + 2 ≤ f1 → 2 * bs.length + 2 ≤ f2 →
      skipField f1 depth tag wt bs = skipField f2 depth tag wt bs
  | 0, _, _, _, _, _, h1, _ => absurd h1 (by omega)
  | _ + 1, 0, _, _, _, _, _, h2 => absurd h2 (by omega)
  | g1 + 1, g2 + 1, depth, tag, wt, bs, h1, h2 => by
    simp only [skipField]
    by_cases hd0 : depth = 0
    · simp [hd0]
    · simp only [hd0, ↓reduceIte]
      cases wt with
      | startGroup => exact skipGroup_fuel_irrel g1 g2 depth tag bs (by omega) (by omega)
      | endGroup | varint | sixtyFourBit | lengthDelimited | thirtyTwoBit => rfl

theorem skipGroup_fuel_irrel :
    ∀ (f1 f2 depth tag : Nat) (bs : List (BitVec 8)),
      2 * bs.length + 1 ≤ f1 → 2 * bs.length + 1 ≤ f2 →
      skipGroup f1 depth tag bs = skipGroup f2 depth tag bs
  | 0, _, _, _, _, h1, _ => absurd h1 (by omega)
  | _ + 1, 0, _, _, _, _, h2 => absurd h2 (by omega)
  | g1 + 1, g2 + 1, depth, tag, bs, h1, h2 => by
    cases hdk : decodeKey bs with
    | none => simp [skipGroup, hdk]
    | some p =>
      obtain ⟨⟨itag, iwt⟩, rest⟩ := p
      have hlt := (decodeKey_some_drop hdk).1
      by_cases heg : iwt = .endGroup
      · subst heg; simp [skipGroup, hdk]
      · rw [skipGroup_step_nonEndGroup hdk heg, skipGroup_step_nonEndGroup hdk heg]
        have hf_eq := skipField_fuel_irrel g1 g2 (depth - 1) itag iwt rest (by omega) (by omega)
        rw [hf_eq]
        cases hsi : skipField g2 (depth - 1) itag iwt rest with
        | none => rfl
        | some rest' =>
          have hle' := (skipField_some_suffix g2 (depth - 1) itag iwt rest rest' hsi).1
          exact skipGroup_fuel_irrel g1 g2 depth tag rest' (by omega) (by omega)

end

/-! ## 2. BitVector, Cursor-Chaining, & Separation-Logic Helpers -/

theorem cursor_chain_ptr (dataPtr : BitVec 64) {bsLen curLen nextLen : Nat}
    (hbs_lt : bsLen < 2 ^ 64) (hcur : curLen ≤ bsLen) (hnext : nextLen ≤ curLen) :
    dataPtr + BitVec.ofNat 64 (bsLen - curLen) + BitVec.ofNat 64 (curLen - nextLen) =
      dataPtr + BitVec.ofNat 64 (bsLen - nextLen) :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintSkipBase.cursor_chain_ptr dataPtr hbs_lt hcur hnext

theorem ptsTo_split_at_drop {dataPtr : BitVec 64} {dq : Dfrac} {bs curBs : List (BitVec 8)}
    (hbnd : dataPtr.toNat + bs.length ≤ 2 ^ 64) (hle : curBs.length ≤ bs.length)
    (hdrop : curBs = bs.drop (bs.length - curBs.length)) :
    ptsTo dataPtr dq bs = (ptsTo dataPtr dq (bs.take (bs.length - curBs.length)) ∗
      ptsTo (dataPtr + BitVec.ofNat 64 (bs.length - curBs.length)) dq curBs) :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintSkipBase.ptsTo_split_at_drop hbnd hle hdrop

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

end LibsignalBinary.Proofs.Cli.ParseProstSkip1
