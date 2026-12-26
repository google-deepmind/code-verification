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
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 -- proof-setup: allow-public-import

/-!
# `SignalMessage::try_from` Pure Codec Bridges, Frame Layout, & Budgets (`Protocol.CodecsWireMsg6b`)

Proves pure `LibsignalProtoCodec` varint / field-merge / `decodeLoop` suffix, fuel-irrelevance, and
field-length lemmas, and defines the `432`-byte stack frame layout and heap/stack budgets for `P035`
(`SignalMessage::try_from`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b

open Arm64
open Arm64.Process (ProcessOutcome)
open Classical
open AtomSep (
  SepProp Dfrac Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU64 sepExists sepExists_intro sepExists_elim
  pure_sepConj_intro_left pure_sepConj_elim_left
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MMAP_THRESHOLD mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost
)
open CryptoGames.LibsignalSession (ProtoSignalMessage)
open CryptoVerification.LibsignalProtoCodec (
  WireType decodeVarintAux decodeVarint decodeKey
  skipBytes skipScalar skipField skipGroup recursionLimit
  mergeBytes mergeUint32 mergeField decodeLoop emptyProtoSignalMessage protoSignalCodec
)
open CryptoVerification.LibsignalTripleRatchet (varintSlowAux varintSlow)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  speTagBaseWord OptVecU8Own
  ProstStackEntry ProstKindNonOwning ProstDecodeErrorInnerOwn ProstDecodeErrorBoxOwn
  ProstStackBufOwn
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProstDecodeErr0Own bytesMergeStepPhys)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (OptU32WordAt)

/-! ## 1. Pure `LibsignalProtoCodec` Varint, Field-Merge, & `decodeLoop` Lemmas -/

@[expose] def bytePayload (b : BitVec 8) : Nat := (b &&& 0x7f#8).toNat

theorem bytePayload_eq_mod (b : BitVec 8) : bytePayload b = b.toNat % 128 := by
  dsimp [bytePayload]; exact Nat.and_two_pow_sub_one_eq_mod b.toNat 7

theorem byte_toNat_of_bit7_false {b : BitVec 8} (hf : b.getLsbD 7 = false) :
    b.toNat = bytePayload b ∧ b.toNat ≤ 0x7F := by
  have hlt256 := b.isLt; have htb : b.toNat.testBit 7 = false := hf
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at htb
  rw [bytePayload_eq_mod]; exact ⟨by omega, by omega⟩

theorem signExtend64_bit63 (b : BitVec 8) : (b.signExtend 64).getLsbD 63 = b.getLsbD 7 := by
  rw [BitVec.getLsbD_signExtend]; simp [BitVec.msb_eq_getLsbD_last]

theorem signExtend32_ze64_bit31 (b : BitVec 8) :
    ((b.signExtend 32).zeroExtend 64).getLsbD 31 = b.getLsbD 7 := by
  simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
  simp [BitVec.msb_eq_getLsbD_last]

theorem signExtend64_of_bit7_false {b : BitVec 8} (hf : b.getLsbD 7 = false) :
    b.signExtend 64 = BitVec.ofNat 64 (bytePayload b) := by
  have hmsb : b.msb = false := by rw [BitVec.msb_eq_getLsbD_last, hf]
  have hse : b.signExtend 64 = b.zeroExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_signExtend, BitVec.zeroExtend, BitVec.getLsbD_setWidth]
    by_cases hi8 : i < 8
    · simp [hi, hi8]
    · rw [BitVec.getLsbD_of_ge b i (by omega)]; simp [hmsb, hi, hi8]
  rw [hse]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.zeroExtend, BitVec.toNat_setWidth, (byte_toNat_of_bit7_false hf).1, BitVec.toNat_ofNat]

theorem decodeVarint_cons_bit7_false {b : BitVec 8} (rest : List (BitVec 8))
    (hf : b.getLsbD 7 = false) :
    decodeVarint (b :: rest) = some (b.signExtend 64, rest) := by
  have hb := byte_toNat_of_bit7_false hf
  have hn : ¬ (0 = 9 ∧ 0x02 ≤ b.toNat) := fun ⟨h0, _⟩ => by cases h0
  unfold decodeVarint decodeVarintAux
  simp only [hb.2, ite_true, hn, ite_false, Nat.mul_zero, BitVec.shiftLeft_zero]
  rw [signExtend64_of_bit7_false hf, show (0 : BitVec 64) = 0#64 from rfl, BitVec.zero_or]
  congr 1; congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; rfl

theorem decodeVarintAux_suffix :
    ∀ (l : List (BitVec 8)) (i : Nat) (acc v : BitVec 64) (r : List (BitVec 8)),
      decodeVarintAux i acc l = some (v, r) → ∃ k, 1 ≤ k ∧ k ≤ l.length ∧ r = l.drop k
  | [], _, _, _, _, h => by simp [decodeVarintAux] at h
  | b :: rest, i, acc, v, r, h => by
    simp only [decodeVarintAux] at h
    by_cases hb : b.toNat ≤ 0x7F
    · simp only [hb, ite_true] at h
      by_cases hi : i = 9 ∧ 0x02 ≤ b.toNat
      · simp [hi] at h
      · simp only [hi, ite_false, Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨1, Nat.le_refl _, by simp, by simp [h.2]⟩
    · simp only [hb, ite_false] at h
      by_cases hi : i = 9
      · simp [hi] at h
      · simp only [hi, ite_false] at h
        obtain ⟨k, hk1, hkl, hr⟩ := decodeVarintAux_suffix rest (i + 1) _ v r h
        exact ⟨k + 1, by omega, by simp; omega, by simp [hr]⟩

private theorem mask7f_eq : (0x7f#8 : BitVec 8) = 0x7F := rfl

private theorem varintSlowAux_eq :
    ∀ (l : List (BitVec 8)) (i : Nat) (acc : BitVec 64), i ≤ 9 →
      varintSlowAux i acc (l.take (10 - i)) =
        (decodeVarintAux i acc l).map (fun p => (p.1, i + (l.length - p.2.length)))
  | [], i, acc, _ => by simp [varintSlowAux, decodeVarintAux]
  | b :: rest, i, acc, hi9 => by
    have h10 : 10 - i = (9 - i) + 1 := by omega
    rw [h10, List.take_succ_cons]; simp only [varintSlowAux, decodeVarintAux, mask7f_eq]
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
        rw [show 9 - i = 10 - (i + 1) by omega, hrec]
        cases hd : decodeVarintAux (i + 1) (acc ||| ((b &&& 0x7F).zeroExtend 64 <<< (7 * i))) rest with
        | none => rfl
        | some p =>
          obtain ⟨k, _, _, hr⟩ := decodeVarintAux_suffix rest (i + 1) _ p.1 p.2 hd
          simp only [Option.map_some, List.length_cons, hr, List.length_drop]; congr 2; omega

theorem varintSlow_some_iff (l : List (BitVec 8)) (v : BitVec 64) (k : Nat) :
    varintSlow l = some (v, k) ↔ 1 ≤ k ∧ k ≤ l.length ∧ decodeVarint l = some (v, l.drop k) := by
  have heq : varintSlow l = (decodeVarint l).map (fun p => (p.1, l.length - p.2.length)) := by
    unfold varintSlow decodeVarint
    simpa [Nat.sub_zero, Nat.zero_add] using varintSlowAux_eq l 0 0#64 (by omega)
  rw [heq]; constructor
  · intro h; cases hd : decodeVarint l with
    | none => simp [hd] at h
    | some p =>
      simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨j, hj1, hjl, hr⟩ := decodeVarintAux_suffix l 0 0 p.1 p.2 hd
      have hk : k = j := by rw [← h.2, hr, List.length_drop]; omega
      subst hk; exact ⟨hj1, hjl, by rw [← h.1, ← hr]⟩
  · rintro ⟨_, hkl, hd⟩; simp only [hd, Option.map_some, List.length_drop]; congr 2; omega

theorem decodeVarint_none_of_varintSlow_none {bs : List (BitVec 8)}
    (hnone : varintSlow bs = none) : decodeVarint bs = none := by
  cases hd : decodeVarint bs with
  | none => rfl
  | some p =>
    obtain ⟨val, rest⟩ := p
    obtain ⟨k, hk1, hkle, rfl⟩ := decodeVarintAux_suffix bs 0 0 val rest hd
    have hsome := (varintSlow_some_iff bs val k).mpr ⟨hk1, hkle, hd⟩
    rw [hnone] at hsome; cases hsome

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

theorem suffix_of_drop_k {s rest : List (BitVec 8)} {k : Nat}
    (hle : k ≤ s.length) (hd : rest = s.drop k) :
    rest.length ≤ s.length ∧ rest = s.drop (s.length - rest.length) := by
  have hlen : rest.length = s.length - k := by rw [hd, List.length_drop]
  exact ⟨by omega, hd.trans (by congr 1; omega)⟩

theorem decodeKey_some_drop {bs rest : List (BitVec 8)} {tag : Nat} {wt : WireType}
    (hok : decodeKey bs = some ((tag, wt), rest)) :
    rest.length < bs.length ∧ rest = bs.drop (bs.length - rest.length) := by
  unfold decodeKey at hok; cases hdec : decodeVarint bs with
  | none => simp [hdec] at hok
  | some p =>
    obtain ⟨key, rest0⟩ := p
    obtain ⟨k, hk1, hkle, hdrop⟩ := decodeVarintAux_suffix bs 0 0 key rest0 hdec
    dsimp only [hdec] at hok; rw [hdec] at hok; dsimp only at hok
    by_cases hgt : 2 ^ 32 ≤ key.toNat
    · simp only [hgt, ite_true] at hok; cases hok
    · simp only [hgt, ite_false] at hok; cases hwt : WireType.ofNat? (key.toNat % 8) with
      | none => rw [hwt] at hok; cases hok
      | some _ =>
        rw [hwt] at hok; dsimp only at hok
        by_cases hlt : key.toNat / 8 < 1
        · simp only [hlt, ite_true] at hok; cases hok
        · simp only [hlt, ite_false] at hok; cases hok
          exact ⟨by rw [hdrop, List.length_drop]; omega, (suffix_of_drop_k hkle hdrop).2⟩

theorem mergeBytes_some_suffix {wt : WireType} {bs valBs rest' : List (BitVec 8)}
    (hok : mergeBytes wt bs = some (valBs, rest')) :
    valBs.length ≤ bs.length ∧ rest'.length ≤ bs.length ∧
      rest' = bs.drop (bs.length - rest'.length) := by
  unfold mergeBytes at hok
  by_cases hwt : wt = .lengthDelimited
  · subst hwt; simp only [ne_eq, not_true_eq_false, ite_false] at hok
    cases hd : decodeVarint bs with
    | none => rw [hd] at hok; cases hok
    | some p =>
      obtain ⟨len, rest⟩ := p; rw [hd] at hok; dsimp only at hok
      obtain ⟨k, _, hkle, hdrop⟩ := decodeVarintAux_suffix bs 0 0 len rest hd
      have hs1 := suffix_of_drop_k hkle hdrop
      by_cases hlt : rest.length < len.toNat
      · simp only [hlt, ite_true] at hok; cases hok
      · simp only [hlt, ite_false] at hok; cases hok
        have hs2 := suffix_of_drop_k (s := rest) (k := len.toNat) (by omega) rfl
        have hdc := drop_chain hs1.1 hs1.2 hs2.1 hs2.2
        exact ⟨by rw [List.length_take]; omega, hdc.1, hdc.2⟩
  · simp only [ne_eq, hwt, not_false_eq_true, ite_true] at hok; cases hok

theorem mergeUint32_some_suffix {wt : WireType} {bs rest' : List (BitVec 8)} {v : BitVec 32}
    (hok : mergeUint32 wt bs = some (v, rest')) :
    rest'.length ≤ bs.length ∧ rest' = bs.drop (bs.length - rest'.length) := by
  unfold mergeUint32 at hok
  by_cases hwt : wt = .varint
  · subst hwt; simp only [ne_eq, not_true_eq_false, ite_false] at hok
    cases hd : decodeVarint bs with
    | none => rw [hd] at hok; cases hok
    | some p =>
      rw [hd] at hok; cases hok
      obtain ⟨k, _, hkle, hdrop⟩ := decodeVarintAux_suffix bs 0 0 p.1 p.2 hd
      exact suffix_of_drop_k hkle hdrop
  · simp only [ne_eq, hwt, not_false_eq_true, ite_true] at hok; cases hok

private theorem skipScalar_some_suffix {wt : WireType} {bs bs' : List (BitVec 8)}
    (hok : skipScalar wt bs = some bs') :
    bs'.length ≤ bs.length ∧ bs' = bs.drop (bs.length - bs'.length) := by
  cases wt with
  | varint =>
    dsimp only [skipScalar] at hok; cases hd : decodeVarint bs with
    | none => simp [hd] at hok
    | some p =>
      simp only [hd, Option.map_some, Option.some.injEq] at hok; subst hok
      obtain ⟨k, _, hkle, hdrop⟩ := decodeVarintAux_suffix bs 0 0 p.1 p.2 hd
      exact suffix_of_drop_k hkle hdrop
  | thirtyTwoBit =>
    dsimp only [skipScalar, skipBytes] at hok
    by_cases h4 : bs.length < 4
    · simp only [h4, ite_true] at hok; cases hok
    · simp only [h4, ite_false] at hok; cases hok; exact suffix_of_drop_k (by omega) rfl
  | sixtyFourBit =>
    dsimp only [skipScalar, skipBytes] at hok
    by_cases h8 : bs.length < 8
    · simp only [h8, ite_true] at hok; cases hok
    · simp only [h8, ite_false] at hok; cases hok; exact suffix_of_drop_k (by omega) rfl
  | lengthDelimited =>
    dsimp only [skipScalar, skipBytes] at hok; cases hd : decodeVarint bs with
    | none => rw [hd] at hok; cases hok
    | some p =>
      obtain ⟨len, rest⟩ := p; rw [hd] at hok; dsimp only at hok
      obtain ⟨k, _, hkle, hdrop⟩ := decodeVarintAux_suffix bs 0 0 len rest hd
      have hs1 := suffix_of_drop_k hkle hdrop
      by_cases hlt : rest.length < len.toNat
      · simp only [hlt, ite_true] at hok; cases hok
      · simp only [hlt, ite_false] at hok; cases hok
        exact drop_chain hs1.1 hs1.2 (by rw [List.length_drop]; omega)
          (suffix_of_drop_k (s := rest) (k := len.toNat) (by omega) rfl).2
  | startGroup | endGroup => simp [skipScalar] at hok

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

theorem skipField_some_suffix :
    ∀ (fuel depth tag : Nat) (wt : WireType) (bs bs' : List (BitVec 8)),
      skipField fuel depth tag wt bs = some bs' →
      bs'.length ≤ bs.length ∧ bs' = bs.drop (bs.length - bs'.length)
  | 0, _, _, _, _, _, h => by simp [skipField] at h
  | fuel + 1, depth, tag, wt, bs, bs', h => by
    simp only [skipField] at h
    by_cases hd0 : depth = 0
    · simp only [hd0, ite_true] at h; cases h
    · simp only [hd0, ite_false] at h; cases wt with
      | endGroup => cases h
      | startGroup => exact skipGroup_some_suffix fuel depth tag bs bs' h
      | varint | sixtyFourBit | lengthDelimited | thirtyTwoBit => exact skipScalar_some_suffix h

theorem skipGroup_some_suffix :
    ∀ (fuel depth tag : Nat) (bs bs' : List (BitVec 8)),
      skipGroup fuel depth tag bs = some bs' →
      bs'.length ≤ bs.length ∧ bs' = bs.drop (bs.length - bs'.length)
  | 0, _, _, _, _, h => by simp [skipGroup] at h
  | fuel + 1, depth, tag, bs, bs', h => by
    cases hdk : decodeKey bs with
    | none => simp [skipGroup, hdk] at h
    | some p =>
      obtain ⟨⟨itag, iwt⟩, rest⟩ := p; obtain ⟨hlt, hd_rest⟩ := decodeKey_some_drop hdk
      by_cases heg : iwt = .endGroup
      · subst heg; simp only [skipGroup, hdk] at h; by_cases heq : itag = tag
        · simp only [heq, ite_true] at h; cases h; exact ⟨by omega, hd_rest⟩
        · simp only [heq, ite_false] at h; cases h
      · rw [skipGroup_step_nonEndGroup hdk heg] at h
        cases hsi : skipField fuel (depth - 1) itag iwt rest with
        | none => rw [hsi] at h; cases h
        | some rest' =>
          rw [hsi] at h
          have hs1 := skipField_some_suffix fuel (depth - 1) itag iwt rest rest' hsi
          have hs1' := drop_chain (by omega) hd_rest hs1.1 hs1.2
          have hs2 := skipGroup_some_suffix fuel depth tag rest' bs' h
          exact drop_chain hs1'.1 hs1'.2 hs2.1 hs2.2

end

/-- Every decoded `Some v` byte field in `ProtoSignalMessage` has length at most `maxLen`. -/
@[expose] def SmFieldsBounded (maxLen : Nat) (p : ProtoSignalMessage) : Prop :=
  (∀ v, p.ratchetKey = some v → v.length ≤ maxLen) ∧
  (∀ v, p.ciphertext = some v → v.length ≤ maxLen) ∧
  (∀ v, p.pqRatchet = some v → v.length ≤ maxLen) ∧
  (∀ v, p.addresses = some v → v.length ≤ maxLen)

theorem smFieldsBounded_empty (maxLen : Nat) : SmFieldsBounded maxLen emptyProtoSignalMessage := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro _ h <;> cases h

theorem sm_mergeField_suffix_only {p p' : ProtoSignalMessage}
    {tag : Nat} {wt : WireType} {rest nextBs : List (BitVec 8)}
    (hok : mergeField p tag wt rest = some (p', nextBs)) :
    nextBs.length ≤ rest.length ∧ nextBs = rest.drop (rest.length - nextBs.length) := by
  match tag with
  | 1 | 4 | 5 | 6 =>
    dsimp only [mergeField] at hok
    cases hm : mergeBytes wt rest with
    | none => rw [hm] at hok; cases hok
    | some _ => rw [hm] at hok; cases hok; exact (mergeBytes_some_suffix hm).2
  | 2 | 3 =>
    dsimp only [mergeField] at hok
    cases hm : mergeUint32 wt rest with
    | none => rw [hm] at hok; cases hok
    | some _ => rw [hm] at hok; cases hok; exact mergeUint32_some_suffix hm
  | 0 =>
    dsimp only [mergeField] at hok
    cases hs : skipField (2 * rest.length + 2) recursionLimit 0 wt rest with
    | none => rw [hs] at hok; cases hok
    | some _ => rw [hs] at hok; cases hok; exact skipField_some_suffix _ _ _ _ _ _ hs
  | n + 7 =>
    dsimp only [mergeField] at hok
    cases hs : skipField (2 * rest.length + 2) recursionLimit (n + 7) wt rest with
    | none => rw [hs] at hok; cases hok
    | some _ => rw [hs] at hok; cases hok; exact skipField_some_suffix _ _ _ _ _ _ hs

theorem sm_mergeField_bounded {maxLen : Nat} {p p' : ProtoSignalMessage}
    {tag : Nat} {wt : WireType} {rest nextBs : List (BitVec 8)}
    (hp : SmFieldsBounded maxLen p) (hrest : rest.length ≤ maxLen)
    (hok : mergeField p tag wt rest = some (p', nextBs)) :
    SmFieldsBounded maxLen p' := by
  match tag with
  | 1 =>
    dsimp only [mergeField] at hok; cases hm : mergeBytes wt rest with
    | none => rw [hm] at hok; cases hok
    | some _ =>
      rw [hm] at hok; cases hok
      exact ⟨fun _ h => by cases h; exact Nat.le_trans (mergeBytes_some_suffix hm).1 hrest,
        hp.2.1, hp.2.2.1, hp.2.2.2⟩
  | 2 | 3 =>
    dsimp only [mergeField] at hok; cases hm : mergeUint32 wt rest with
    | none => rw [hm] at hok; cases hok
    | some _ => rw [hm] at hok; cases hok; exact hp
  | 4 =>
    dsimp only [mergeField] at hok; cases hm : mergeBytes wt rest with
    | none => rw [hm] at hok; cases hok
    | some _ =>
      rw [hm] at hok; cases hok
      exact ⟨hp.1, fun _ h => by cases h; exact Nat.le_trans (mergeBytes_some_suffix hm).1 hrest,
        hp.2.2.1, hp.2.2.2⟩
  | 5 =>
    dsimp only [mergeField] at hok; cases hm : mergeBytes wt rest with
    | none => rw [hm] at hok; cases hok
    | some _ =>
      rw [hm] at hok; cases hok
      exact ⟨hp.1, hp.2.1, fun _ h => by cases h; exact Nat.le_trans (mergeBytes_some_suffix hm).1 hrest,
        hp.2.2.2⟩
  | 6 =>
    dsimp only [mergeField] at hok; cases hm : mergeBytes wt rest with
    | none => rw [hm] at hok; cases hok
    | some _ =>
      rw [hm] at hok; cases hok
      exact ⟨hp.1, hp.2.1, hp.2.2.1,
        fun _ h => by cases h; exact Nat.le_trans (mergeBytes_some_suffix hm).1 hrest⟩
  | 0 =>
    dsimp only [mergeField] at hok
    cases hs : skipField (2 * rest.length + 2) recursionLimit 0 wt rest with
    | none => rw [hs] at hok; cases hok
    | some _ => rw [hs] at hok; cases hok; exact hp
  | n + 7 =>
    dsimp only [mergeField] at hok
    cases hs : skipField (2 * rest.length + 2) recursionLimit (n + 7) wt rest with
    | none => rw [hs] at hok; cases hok
    | some _ => rw [hs] at hok; cases hok; exact hp

theorem sm_decodeLoop_fuel_irrel :
    ∀ (f1 f2 : Nat) (p : ProtoSignalMessage) (bs : List (BitVec 8)),
      bs.length ≤ f1 → bs.length ≤ f2 →
      decodeLoop f1 p bs = decodeLoop f2 p bs
  | f1, f2, _, [], _, _ => by cases f1 <;> cases f2 <;> rfl
  | 0, _, _, _ :: _, h1, _ => absurd h1 (by simp)
  | _ + 1, 0, _, _ :: _, _, h2 => absurd h2 (by simp)
  | f1 + 1, f2 + 1, p, b :: rest0, h1, h2 => by
    dsimp only [decodeLoop]
    cases hdk : decodeKey (b :: rest0) with
    | none => rfl
    | some kr =>
      obtain ⟨⟨tag, wt⟩, rest⟩ := kr; obtain ⟨hlt, _⟩ := decodeKey_some_drop hdk
      dsimp only
      cases hmf : mergeField p tag wt rest with
      | none => rfl
      | some pr =>
        obtain ⟨p', nextBs⟩ := pr; dsimp only
        obtain ⟨hn_le, _⟩ := sm_mergeField_suffix_only hmf
        exact sm_decodeLoop_fuel_irrel f1 f2 p' nextBs
          (by simp at h1 hlt; omega) (by simp at h2 hlt; omega)

theorem sm_decodeLoop_fieldsBounded :
    ∀ (fuel maxLen : Nat) (p out : ProtoSignalMessage) (bs : List (BitVec 8)),
      bs.length ≤ maxLen → SmFieldsBounded maxLen p →
      decodeLoop fuel p bs = some out → SmFieldsBounded maxLen out
  | 0, _, _, _, [], _, hp, h => by simp [decodeLoop] at h; subst h; exact hp
  | _ + 1, _, _, _, [], _, hp, h => by simp [decodeLoop] at h; subst h; exact hp
  | 0, _, _, _, _ :: _, _, _, h => by simp [decodeLoop] at h
  | fuel + 1, maxLen, p, out, b :: rest0, hbs, hp, h => by
    dsimp only [decodeLoop] at h
    cases hdk : decodeKey (b :: rest0) with
    | none => rw [hdk] at h; cases h
    | some kr =>
      obtain ⟨⟨tag, wt⟩, rest⟩ := kr; obtain ⟨hlt, _⟩ := decodeKey_some_drop hdk
      have hrest_le : rest.length ≤ maxLen := by simp at hbs hlt; omega
      rw [hdk] at h; dsimp only at h
      cases hmf : mergeField p tag wt rest with
      | none => rw [hmf] at h; cases h
      | some pr =>
        obtain ⟨p', nextBs⟩ := pr; rw [hmf] at h; dsimp only at h
        exact sm_decodeLoop_fieldsBounded fuel maxLen p' out nextBs
          (Nat.le_trans (sm_mergeField_suffix_only hmf).1 hrest_le)
          (sm_mergeField_bounded hp hrest_le hmf) h

theorem sm_decode_fieldsBounded {maxLen : Nat} {protoBs : List (BitVec 8)} {p : ProtoSignalMessage}
    (hlen : protoBs.length ≤ maxLen) (hdec : protoSignalCodec.decode protoBs = some p) :
    SmFieldsBounded maxLen p :=
  sm_decodeLoop_fieldsBounded protoBs.length maxLen emptyProtoSignalMessage p protoBs
    hlen (smFieldsBounded_empty maxLen) hdec

/-! ## 2. Stack Frame Layout (`432` B), Heap/Stack Budgets, & `ProstDecodeError` Helpers -/

theorem mallocPhysCost_le_stepPhys {req maxReq : Nat} (hle : req ≤ maxReq) :
    mallocPhysCost req ≤ bytesMergeStepPhys maxReq := by
  unfold mallocPhysCost bytesMergeStepPhys
  by_cases hlt : req < MMAP_THRESHOLD
  · simp only [hlt, ↓reduceIte]; exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_max_left _ _)
  · simp only [hlt, ↓reduceIte]; refine Nat.le_trans ?_ (Nat.le_max_right _ _)
    unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega

theorem reallocPhysCost_le_stepPhys {req maxReq : Nat} (hle : req ≤ maxReq) :
    reallocPhysCost req ≤ bytesMergeStepPhys maxReq := mallocPhysCost_le_stepPhys hle

theorem mallocSlotsCost_le_32 (req : Nat) : mallocSlotsCost req ≤ 32 := by
  unfold mallocSlotsCost; split <;> omega

theorem reallocSlotsCost_le_36 (req : Nat) : reallocSlotsCost req ≤ 36 := by
  unfold reallocSlotsCost mallocSlotsCost; split <;> omega

@[expose] def smStepPhys (bsLen : Nat) : Nat :=
  2 * bytesMergeStepPhys (Nat.max 72 (2 * bsLen)) + mallocPhysCost 72 + mallocPhysCost 128

@[expose] def smStepSlots : Nat := 72 + mallocSlotsCost 72 + mallocSlotsCost 128

@[expose] def smPostPhys (bsLen : Nat) : Nat := 3 * bytesMergeStepPhys bsLen

@[expose] def smPostSlots : Nat := 104

@[expose] def smTryFromPhysNeed (bsLen : Nat) : Nat := bsLen * smStepPhys bsLen + smPostPhys bsLen

@[expose] def smTryFromSlotsNeed (bsLen : Nat) : Nat := bsLen * smStepSlots + smPostSlots

@[expose] def smSubStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat :=
  10240 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed

@[expose] def smTryFromStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat :=
  432 + smSubStackNeed m

theorem prostKindNonOwning_of_word {w : BitVec 64} {k : Nat} (padBs : List (BitVec 8))
    (hpad : padBs.length = 40) (hk : k < 11) (hw : w = speTagBaseWord + BitVec.ofNat 64 k) :
    ProstKindNonOwning (leBytes64 w ++ padBs) := by
  have hl8 : (leBytes64 w).length = 8 := by simp [leBytes64]
  refine ⟨by rw [List.length_append, hl8, hpad], k, hk, ?_⟩
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega), hw]

theorem prostDecodeErrorBox4_of_inner {block : BitVec 64 → Nat → SepProp}
    {boxPtr : BitVec 64} {kindBytes : List (BitVec 8)} {cap : Nat} {es : List ProstStackEntry}
    (hk : ProstKindNonOwning kindBytes) (hc : cap ≤ 4) :
    ProstDecodeErrorInnerOwn block boxPtr kindBytes cap es ⊢ ProstDecodeErrorBoxOwn block 4 boxPtr := by
  unfold ProstDecodeErrorBoxOwn
  let G : List (BitVec 8) → Nat → List ProstStackEntry → SepProp := fun kb c es' =>
    ⌜ProstKindNonOwning kb ∧ c ≤ 4⌝ ∗ ProstDecodeErrorInnerOwn block boxPtr kb c es'
  exact Entails.trans (pure_sepConj_intro_left ⟨hk, hc⟩ Entails.rfl)
    (Entails.trans (sepExists_intro (G kindBytes cap) es)
      (Entails.trans (sepExists_intro (fun c => sepExists (G kindBytes c)) cap)
        (sepExists_intro (fun kb => sepExists fun c => sepExists (G kb c)) kindBytes)))

theorem prostDecodeErrorBox4_of_err0 (block : BitVec 64 → Nat → SepProp) (boxPtr : BitVec 64) :
    ProstDecodeErr0Own block boxPtr ⊢ ProstDecodeErrorBoxOwn block 4 boxPtr := by
  unfold ProstDecodeErr0Own; refine sepExists_elim fun _ => pure_sepConj_elim_left fun hk => ?_
  exact prostDecodeErrorBox4_of_inner hk (by decide)

theorem prostDecodeErrorInner_peek_nz (block : BitVec 64 → Nat → SepProp)
    (boxPtr : BitVec 64) (kindBytes : List (BitVec 8)) (cap : Nat) (es : List ProstStackEntry) :
    ProstDecodeErrorInnerOwn block boxPtr kindBytes cap es ⊢
      ⌜boxPtr ≠ 0#64⌝ ∗ ProstDecodeErrorInnerOwn block boxPtr kindBytes cap es := by
  unfold ProstDecodeErrorInnerOwn
  refine sepExists_elim fun sp => pure_sepConj_elim_left fun hbnd => ?_
  refine pure_sepConj_intro_left hbnd.1 ?_
  let body : BitVec 64 → SepProp := fun stackPtr =>
    ⌜boxPtr ≠ 0#64 ∧ boxPtr.toNat % 16 = 0 ∧ boxPtr.toNat + 72 ≤ USER_VA_LIMIT ∧
      boxPtr.toNat + 72 ≤ 2 ^ 64 ∧ kindBytes.length = 48⌝ ∗
    ptsToU64 boxPtr .full (BitVec.ofNat 64 cap) ∗
    ptsToU64 (boxPtr + 8#64) .full stackPtr ∗
    ptsToU64 (boxPtr + 16#64) .full (BitVec.ofNat 64 es.length) ∗
    ptsTo (boxPtr + 24#64) .full kindBytes ∗
    block boxPtr 72 ∗
    ProstStackBufOwn block cap stackPtr es
  exact Entails.trans (pure_sepConj_intro_left hbnd Entails.rfl) (sepExists_intro body sp)

@[expose] def SmCalleeSavedArea (spF : BitVec 64) (rb0 : MachineRegs) : SepProp :=
  ptsToU64 (spF + 0x140#64) .full (rb0.simd.v8.truncate 64) ∗
  ptsTo (spF + 0x150#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (spF + 0x160#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
  ptsTo (spF + 0x170#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
  ptsTo (spF + 0x180#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
  ptsTo (spF + 0x190#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
  ptsTo (spF + 0x1a0#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)

@[expose] def SmProtoFieldsOwn (block : BitVec 64 → Nat → SepProp)
    (spF : BitVec 64) (p : ProtoSignalMessage) : SepProp :=
  OptVecU8Own block (spF + 0x98#64) .full p.ratchetKey ∗
  OptVecU8Own block (spF + 0xb0#64) .full p.ciphertext ∗
  OptVecU8Own block (spF + 0xc8#64) .full p.pqRatchet ∗
  OptVecU8Own block (spF + 0xe0#64) .full p.addresses ∗
  OptU32WordAt (spF + 0xf8#64) .full p.counter ∗
  OptU32WordAt (spF + 0x100#64) .full p.previousCounter

@[expose] def Simd9To15Eq (rb0 r : MachineRegs) : Prop :=
  r.simd.v9.truncate 64 = rb0.simd.v9.truncate 64 ∧
  r.simd.v10.truncate 64 = rb0.simd.v10.truncate 64 ∧
  r.simd.v11.truncate 64 = rb0.simd.v11.truncate 64 ∧
  r.simd.v12.truncate 64 = rb0.simd.v12.truncate 64 ∧
  r.simd.v13.truncate 64 = rb0.simd.v13.truncate 64 ∧
  r.simd.v14.truncate 64 = rb0.simd.v14.truncate 64 ∧
  r.simd.v15.truncate 64 = rb0.simd.v15.truncate 64

@[expose] def SmLoopRegs (rb0 r : MachineRegs)
    (spF sretPtr slicePtr : BitVec 64) (bsLen : Nat) (verByte : BitVec 8) : Prop :=
  r.sp = spF ∧ r.x29 = spF + 0x150#64 ∧ r.x19 = sretPtr ∧
  r.x20 = BitVec.ofNat 64 bsLen ∧ r.x21 = slicePtr ∧ r.x22 = spF + 0x98#64 ∧
  r.x23 = 1#64 ∧ r.x26 = verByte.zeroExtend 64 ∧
  r.simd.v8.truncate 64 = 1#64 ∧ Simd9To15Eq rb0 r

theorem smLoopRegs_after_call {rb0 rPre rPost : MachineRegs}
    {spF sretPtr slicePtr : BitVec 64} {bsLen : Nat} {verByte : BitVec 8}
    (hs : SmLoopRegs rb0 rPre spF sretPtr slicePtr bsLen verByte)
    (hcs : CalleeSavedPreserved rPre rPost) :
    SmLoopRegs rb0 rPost spF sretPtr slicePtr bsLen verByte := by
  rcases hs with ⟨hsp, hx29, hx19, hx20, hx21, hx22, hx23, hx26, hd8,
    hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
  rcases hcs with ⟨e19, e20, e21, e22, e23, _, _, e26, _, _, e29, esp,
    d8', d9', d10', d11', d12', d13', d14', d15'⟩
  exact ⟨esp.trans hsp, e29.trans hx29, e19.trans hx19,
    e20.trans hx20, e21.trans hx21, e22.trans hx22,
    e23.trans hx23, e26.trans hx26, d8'.trans hd8,
    d9'.trans hd9, d10'.trans hd10, d11'.trans hd11,
    d12'.trans hd12, d13'.trans hd13, d14'.trans hd14,
    d15'.trans hd15⟩

end LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b
