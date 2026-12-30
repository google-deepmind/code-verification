/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase
public import LibsignalBinary.Proofs.Spqr.ProtoVarintDecBase -- proof-setup: allow-public-import

/-!
# Shared Suffix, Fuel, & Epilogue Helpers for `prost::encoding::skip_field` (`ProtoVarintSkipBase`)

Proves suffix-preservation and fuel-irrelevance lemmas for `Proto.skipGroupLoop` and
`Proto.skipFieldAux`, together with the `+0x7c`, `+0xc4`, `+0xc0`, `+0x170`, and `+0xac`
continuations of `skipFieldAtom` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoVarintSkipBase

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches sepExists sepExists_intro sepExists_mono
  sepConj_mono_left sepConj_mono_right sepConj_assoc ptsTo_append)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType DecodeErr MIN_TAG decodeVarint decodeKey
  dropExact skipGroupLoop skipFieldNonGroup skipFieldAux skipField)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstBufCursorOwn ProstKindNonOwning
  ProstDecodeErrOwn prostSkipFieldSpec)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (skipFieldAtom)
open LibsignalBinary.Proofs.Spqr.ProtoVarintDecBase (Saved22 ErrFromHyp bv64_ofNat_sub
  cursor_advance_bound prostKindNonOwning_of_word trunc32_and64 trunc32_ze64
  reaches_perm_from_2nd reaches_materialize_uninit_4th reaches_forget_ptsTo_4th
  reaches_forget_slice_at_7th reaches_wrap_err_5th decodeVarintAux_ok_drop)
open LibsignalBinary.Proofs.Wire.Prost (ProstDecodeErrorInnerOwn)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)

/-! ## 1. Pure `dropExact`, `decodeKey`, `skipGroupLoop`, & `skipField` Suffix Lemmas -/

theorem dropExact_ok_of_le :
    ∀ {n : Nat} {bs : List (BitVec 8)}, n ≤ bs.length → dropExact n bs = .ok (bs.drop n)
  | 0, _, _ => rfl
  | _ + 1, [], h => absurd h (by simp)
  | n + 1, _ :: rest, h => dropExact_ok_of_le (n := n) (bs := rest) (by simp at h; omega)

theorem dropExact_err_of_gt :
    ∀ {n : Nat} {bs : List (BitVec 8)}, bs.length < n → dropExact n bs = .error .bufferUnderflow
  | 0, _, h => absurd h (by omega)
  | _ + 1, [], _ => rfl
  | n + 1, _ :: rest, h => dropExact_err_of_gt (n := n) (bs := rest) (by simp at h; omega)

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

theorem decodeKey_ok_drop {bs rest : List (BitVec 8)} {tag : BitVec 32} {wt : WireType}
    (hok : decodeKey bs = .ok ((tag, wt), rest)) :
    rest.length < bs.length ∧ rest = bs.drop (bs.length - rest.length) := by
  unfold decodeKey at hok; cases hdec : decodeVarint bs with
  | error _ => simp [hdec, Bind.bind, Except.bind] at hok
  | ok p =>
    obtain ⟨key, rest0⟩ := p; obtain ⟨k, hk1, hkle, hdrop⟩ := decodeVarintAux_ok_drop 10 0 0#64 bs hdec
    simp only [hdec, Bind.bind, Except.bind] at hok
    by_cases hgt : key > 0xffffffff#64
    · simp [hgt] at hok
    · simp only [hgt, ↓reduceIte] at hok; cases hwt : WireType.ofU64? (key &&& 0x7#64) with
      | none => simp [hwt] at hok
      | some w =>
        simp only [hwt] at hok
        by_cases hlt : (key >>> 3).truncate 32 < MIN_TAG
        · simp [hlt] at hok
        · simp only [hlt, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hok
          rcases hok with ⟨_, rfl⟩
          exact ⟨by rw [hdrop, List.length_drop]; omega, (suffix_of_drop_k hkle hdrop).2⟩

theorem skipGroupLoop_ok_suffix
    {skipInner : WireType → BitVec 32 → List (BitVec 8) → Except DecodeErr (List (BitVec 8))}
    (hinner : ∀ w t s s', skipInner w t s = .ok s' →
      s'.length ≤ s.length ∧ s' = s.drop (s.length - s'.length)) :
    ∀ (fuel : Nat) (groupTag : BitVec 32) (bs bs' : List (BitVec 8)),
      skipGroupLoop skipInner fuel groupTag bs = .ok bs' →
      bs'.length ≤ bs.length ∧ bs' = bs.drop (bs.length - bs'.length)
  | 0, _, _, _, h => by simp [skipGroupLoop] at h
  | fuel + 1, groupTag, bs, bs', h => by
    simp only [skipGroupLoop] at h; cases hdk : decodeKey bs with
    | error _ => simp [hdk, Bind.bind, Except.bind] at h
    | ok p =>
      obtain ⟨⟨innerTag, innerWt⟩, rest⟩ := p; obtain ⟨hlt, hd_rest⟩ := decodeKey_ok_drop hdk
      simp only [hdk, Bind.bind, Except.bind] at h
      by_cases heg : (innerWt == .endGroup) = true
      · simp only [heg, ↓reduceIte] at h
        by_cases hne : (innerTag != groupTag) = true
        · simp [hne] at h
        · simp only [hne] at h; cases h; exact ⟨by omega, hd_rest⟩
      · simp only [heg] at h; cases hsi : skipInner innerWt innerTag rest with
        | error _ => simp [hsi] at h
        | ok rest' =>
          simp only [hsi] at h
          have hs1 := drop_chain (by omega) hd_rest (hinner _ _ _ _ hsi).1 (hinner _ _ _ _ hsi).2
          have hs2 := skipGroupLoop_ok_suffix hinner fuel groupTag rest' bs' h
          exact drop_chain hs1.1 hs1.2 hs2.1 hs2.2

theorem skipFieldAux_ok_suffix :
    ∀ (d : Nat) (wt : WireType) (tag : BitVec 32) (bs bs' : List (BitVec 8)),
      skipFieldAux d wt tag bs = .ok bs' →
      bs'.length ≤ bs.length ∧ bs' = bs.drop (bs.length - bs'.length)
  | 0, _, _, _, _, h => by simp [skipFieldAux] at h
  | d' + 1, wt, tag, bs, bs', h => by
    simp only [skipFieldAux] at h
    cases wt with
    | startGroup =>
      exact skipGroupLoop_ok_suffix (skipFieldAux_ok_suffix d') bs.length tag bs bs' h
    | endGroup => simp [skipFieldNonGroup] at h
    | varint =>
      dsimp only [skipFieldNonGroup] at h; cases hdec : decodeVarint bs with
      | error _ => simp [hdec, Bind.bind, Except.bind] at h
      | ok p =>
        obtain ⟨_, rest⟩ := p; rw [hdec] at h; injection h with h'; subst h'
        obtain ⟨k, _, hkle, hd⟩ := decodeVarintAux_ok_drop 10 0 0#64 bs hdec
        exact suffix_of_drop_k hkle hd
    | ThirtyTwoBit =>
      dsimp only [skipFieldNonGroup] at h
      by_cases h4 : 4 ≤ bs.length
      · rw [dropExact_ok_of_le h4] at h; injection h with h'; subst h'
        exact suffix_of_drop_k h4 rfl
      · rw [dropExact_err_of_gt (by omega)] at h; cases h
    | SixtyFourBit =>
      dsimp only [skipFieldNonGroup] at h
      by_cases h8 : 8 ≤ bs.length
      · rw [dropExact_ok_of_le h8] at h; injection h with h'; subst h'
        exact suffix_of_drop_k h8 rfl
      · rw [dropExact_err_of_gt (by omega)] at h; cases h
    | lengthDelimited =>
      dsimp only [skipFieldNonGroup] at h; cases hdec : decodeVarint bs with
      | error _ => simp [hdec, Bind.bind, Except.bind] at h
      | ok p =>
        obtain ⟨len, rest⟩ := p; rw [hdec] at h; dsimp only [Bind.bind, Except.bind] at h
        obtain ⟨k, _, hkle, hd⟩ := decodeVarintAux_ok_drop 10 0 0#64 bs hdec
        have hs1 := suffix_of_drop_k hkle hd
        by_cases hlen : len.toNat ≤ rest.length
        · rw [dropExact_ok_of_le hlen] at h; injection h with h'; subst h'
          exact drop_chain hs1.1 hs1.2 (suffix_of_drop_k hlen rfl).1 (suffix_of_drop_k hlen rfl).2
        · rw [dropExact_err_of_gt (by omega)] at h; cases h

theorem skipGroupLoop_fuel_irrel
    {skipInner : WireType → BitVec 32 → List (BitVec 8) → Except DecodeErr (List (BitVec 8))}
    (hinner : ∀ w t s s', skipInner w t s = .ok s' → s'.length ≤ s.length) :
    ∀ (n : Nat) (bs : List (BitVec 8)) (fuel : Nat) (groupTag : BitVec 32),
      bs.length ≤ n → bs.length ≤ fuel →
      skipGroupLoop skipInner fuel groupTag bs = skipGroupLoop skipInner bs.length groupTag bs
  | 0, bs, fuel, _, hn, _ => by
    have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by omega); subst hbs; cases fuel <;> rfl
  | n + 1, bs, fuel, groupTag, hn, hfuel => by
    cases bs with
    | nil => cases fuel <;> rfl
    | cons b tl =>
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hfuel; omega⟩
      simp only [List.length_cons, skipGroupLoop]; cases hdk : decodeKey (b :: tl) with
      | error _ => rfl
      | ok p =>
        obtain ⟨⟨innerTag, innerWt⟩, rest⟩ := p
        have hlt := (decodeKey_ok_drop hdk).1; simp only [List.length_cons] at hlt hn hfuel
        simp only [Bind.bind, Except.bind]
        by_cases heg : (innerWt == .endGroup) = true
        · simp [heg]
        · simp only [heg]; cases hsi : skipInner innerWt innerTag rest with
          | error _ => rfl
          | ok rest' =>
            have hle' := hinner _ _ _ _ hsi; simp only
            rw [skipGroupLoop_fuel_irrel hinner n rest' f groupTag (by omega) (by omega),
              skipGroupLoop_fuel_irrel hinner n rest' tl.length groupTag (by omega) (by omega)]

theorem skipGroupLoop_of_decodeVarint_err {d : Nat} {tag : BitVec 32}
    {curBs : List (BitVec 8)} {err : DecodeErr} (h : decodeVarint curBs = .error err) :
    ∃ e, skipGroupLoop (skipFieldAux d) curBs.length tag curBs = .error e := by
  cases curBs with
  | nil => exact ⟨.bufferUnderflow, rfl⟩
  | cons _ _ => exact ⟨err, by simp [skipGroupLoop, decodeKey, h, Bind.bind, Except.bind]⟩

/-! ## 2. BitVector, Cursor-Chaining, & Separation-Logic Framing Helpers -/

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
  have h := ptsTo_append (addr := dataPtr) (dq := dq) (bs1 := bs.take (bs.length - curBs.length))
    (bs2 := curBs) (by rw [hlen_t]; omega)
  rw [← htd, hlen_t] at h; exact h

theorem merge_sp16_pad32 (spBase w0 w1 : BitVec 64) (pad32 : List (BitVec 8))
    (hp32 : pad32.length = 32) :
    (ptsTo spBase .full (leBytes64 w0 ++ leBytes64 w1) ∗ ptsTo (spBase + 16#64) .full pad32) =
      ptsTo spBase .full (leBytes64 w0 ++ (leBytes64 w1 ++ pad32)) := by
  have hl16 : (leBytes64 w0 ++ leBytes64 w1).length = 16 := by simp [leBytes64]
  have h := ptsTo_append (addr := spBase) (dq := .full) (bs1 := leBytes64 w0 ++ leBytes64 w1)
    (bs2 := pad32) (by rw [hl16, hp32]; omega)
  rw [hl16, List.append_assoc] at h; exact h.symm

theorem prostDecodeErrOwn_peek_nz (block : BitVec 64 → Nat → SepProp) (errPtr : BitVec 64) :
    ProstDecodeErrOwn block errPtr 0 ⊢ ⌜errPtr ≠ 0#64⌝ ∗ ProstDecodeErrOwn block errPtr 0 := by
  unfold ProstDecodeErrOwn
  refine AtomSep.sepExists_elim fun kb => AtomSep.sepExists_elim fun sc => AtomSep.sepExists_elim fun es => ?_
  refine AtomSep.pure_sepConj_elim_left fun hp => AtomSep.pure_sepConj_intro_left hp.1 ?_
  let G : List (BitVec 8) → Nat → List _ → SepProp := fun kb' sc' es' =>
    ⌜errPtr ≠ 0#64 ∧ ProstKindNonOwning kb' ∧ es'.length ≤ 0 ∧ sc' ≤ 4 * es'.length⌝ ∗
    ProstDecodeErrorInnerOwn block errPtr kb' sc' es'
  exact Entails.trans (AtomSep.pure_sepConj_intro_left hp Entails.rfl)
    (Entails.trans (sepExists_intro (G kb sc) es)
      (Entails.trans (sepExists_intro (fun sc' => sepExists (G kb sc')) sc)
        (sepExists_intro (fun kb' => sepExists fun sc' => sepExists (G kb' sc')) kb)))

theorem and_w0_ff_wt {x0 : BitVec 64} {wt : WireType} (hx0 : x0.truncate 8 = wt.toU32.truncate 8) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (x0 &&& 1095216660735#64)) = wt.toU32.zeroExtend 64 := by
  have hwt_lt : wt.toU32.toNat < 8 := by cases wt <;> decide
  have h1 : (BitVec.truncate 32 (x0 &&& 1095216660735#64)).toNat = wt.toU32.toNat := by
    rw [trunc32_and64, BitVec.toNat_and,
      show (BitVec.truncate 32 1095216660735#64).toNat = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_setWidth,
      Nat.mod_mod_of_dvd x0.toNat (by decide : 2 ^ 8 ∣ 2 ^ 32),
      ← BitVec.toNat_setWidth 8 x0, show x0.setWidth 8 = x0.truncate 8 from rfl, hx0,
      BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : wt.toU32.toNat < 2 ^ 8)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, h1, BitVec.toNat_setWidth]

theorem wireType_ofU64_of_lt6 {v : BitVec 64} (hlt : v < 6#64) :
    ∃ wt : WireType, WireType.ofU64? v = some wt ∧ v = wt.toU32.zeroExtend 64 := by
  have hv : v.toNat < 6 := BitVec.lt_def.mp hlt
  have hc : v.toNat = 0 ∨ v.toNat = 1 ∨ v.toNat = 2 ∨ v.toNat = 3 ∨ v.toNat = 4 ∨ v.toNat = 5 := by
    omega
  rcases hc with h | h | h | h | h | h
  · rw [BitVec.eq_of_toNat_eq (y := 0#64) h]; exact ⟨.varint, rfl, rfl⟩
  · rw [BitVec.eq_of_toNat_eq (y := 1#64) h]; exact ⟨.SixtyFourBit, rfl, rfl⟩
  · rw [BitVec.eq_of_toNat_eq (y := 2#64) h]; exact ⟨.lengthDelimited, rfl, rfl⟩
  · rw [BitVec.eq_of_toNat_eq (y := 3#64) h]; exact ⟨.startGroup, rfl, rfl⟩
  · rw [BitVec.eq_of_toNat_eq (y := 4#64) h]; exact ⟨.endGroup, rfl, rfl⟩
  · rw [BitVec.eq_of_toNat_eq (y := 5#64) h]; exact ⟨.ThirtyTwoBit, rfl, rfl⟩

theorem wireType_ofU64_of_ge6 {v : BitVec 64} (hge : 6#64 ≤ v) : WireType.ofU64? v = none := by
  have hv : 6 ≤ v.toNat := BitVec.le_def.mp hge
  have hne : ∀ k : Nat, k < 6 → (v == BitVec.ofNat 64 k) = false := fun k hk =>
    beq_false_of_ne fun heq => by
      have ht := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)] at ht; omega
  simp [WireType.ofU64?, hne 0 (by omega), hne 1 (by omega), hne 2 (by omega),
    hne 3 (by omega), hne 4 (by omega), hne 5 (by omega)]

theorem key_hi32_iff {key : BitVec 64} : (key >>> 32 != 0#64) = true ↔ key > 0xffffffff#64 := by
  constructor
  · intro hne
    have hnz : (key >>> 32).toNat ≠ 0 := fun hz => (bne_iff_ne.mp hne) (BitVec.eq_of_toNat_eq hz)
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at hnz
    exact BitVec.lt_def.mpr (by change 4294967295 < key.toNat; omega)
  · intro hgt
    have h : 4294967295 < key.toNat := BitVec.lt_def.mp hgt
    exact bne_iff_ne.mpr fun hz => by
      have ht := congrArg BitVec.toNat hz
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at ht
      change key.toNat / 2 ^ 32 = 0 at ht; omega

theorem lsr_w_3_eq_innerTag {key : BitVec 64} (hle : ¬ (key > 0xffffffff#64)) :
    (key.truncate 32 >>> 3) = (key >>> 3).truncate 32 := by
  have hk : key.toNat < 2 ^ 32 := by
    by_contra hge; exact hle (BitVec.lt_def.mpr (by change 4294967295 < key.toNat; omega))
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt hk, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (by omega : key.toNat / 2 ^ 3 < 2 ^ 32)]

theorem ubfm_lsr3_eq (w : BitVec 32) :
    BitVec.truncate 32 (if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide False) = true then
      BitVec.zeroExtend 64 (BitVec.truncate 32 ((BitVec.zeroExtend 64 w &&&
        BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) <<< 29)) else
      BitVec.zeroExtend 64 (BitVec.truncate 32 ((BitVec.zeroExtend 64 w >>> 3) &&&
        BitVec.ofNat 64 (Nat.shiftLeft 1 29 - 1)))) = w >>> 3 := by
  change BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
    ((BitVec.zeroExtend 64 w >>> 3) &&& BitVec.ofNat 64 (Nat.shiftLeft 1 29 - 1)))) = w >>> 3
  rw [trunc32_ze64, trunc32_and64]
  have hw := w.isLt; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,
    show (BitVec.truncate 32 (BitVec.ofNat 64 (Nat.shiftLeft 1 29 - 1))).toNat = 2 ^ 29 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans hw (by omega)),
    Nat.mod_eq_of_lt (by omega : w.toNat / 2 ^ 3 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : w.toNat / 2 ^ 3 < 2 ^ 29),
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-! ## 3. Stack Frame & Shared Epilogues (`+0x7c`, `+0xc4`, `+0xc0`, `+0x170`, `+0xac`) -/

abbrev SkipSavedStack (depth sn : Nat) (rb : MachineRegs) : SepProp :=
  StackBelow (rb.sp - 96#64) (96 * (depth + 1) + 160 + sn - 96) ∗
    ptsTo (rb.sp - 96#64 + 48#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
    ptsTo (rb.sp - 96#64 + 64#64) .full (leBytes64 rb.x21) ∗
    ptsToUninit (rb.sp - 96#64 + 72#64) 8 ∗
    ptsTo (rb.sp - 96#64 + 80#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)

abbrev SkipPost (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (wt : WireType) (tag : BitVec 32) (depth : Nat)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (pa sa sn : Nat) (rb : MachineRegs) : BitVec 64 → SepProp :=
  fun pc' => ⌜pc' = rb.x30⌝ ∗ sepExists fun rb' => ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
    StackBelow rb.sp (96 * (depth + 1) + 160 + sn) ∗
    (prostSkipFieldSpec heap block wt tag depth bufPtrPtr slicePtr dataPtr dq bs
      pa sa (mallocPhysCost 72) (mallocSlotsCost 72) (96 * (depth + 1) + 160 + sn)).post rb rb'

theorem skipPost_eq (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (wt : WireType) (tag : BitVec 32) (depth : Nat)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (pa sa sn : Nat) (rb : MachineRegs) :
    SkipPost heap block wt tag depth bufPtrPtr slicePtr dataPtr dq bs pa sa sn rb =
      fun pc' => ⌜pc' = rb.x30⌝ ∗ sepExists fun rb' => ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb.sp (96 * (depth + 1) + 160 + sn) ∗
        match skipField wt tag bs depth with
        | .ok bs' =>
          ⌜rb'.x0 = 0#64⌝ ∗
          ProstBufCursorOwn bufPtrPtr slicePtr
            (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
          ptsTo dataPtr dq bs ∗ heap pa sa
        | .error _ =>
          sepExists fun physAfter => sepExists fun slotsAfter =>
            ⌜pa - mallocPhysCost 72 ≤ physAfter ∧ sa - mallocSlotsCost 72 ≤ slotsAfter⌝ ∗
            ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
            ProstDecodeErrOwn block rb'.x0 0 ∗ heap physAfter slotsAfter := rfl

theorem reaches_skip_err_witness {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {S : SepProp} (block : BitVec 64 → Nat → SepProp) (heap : Nat → Nat → SepProp)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (depth pa sa pa' sa' sn : Nat) (rb : MachineRegs)
    (hpa' : pa - mallocPhysCost 72 ≤ pa') (hsa' : sa - mallocSlotsCost 72 ≤ sa')
    (hk : Reaches onExit pc S (fun pc' => ⌜pc' = rb.x30⌝ ∗ sepExists fun rb' =>
      ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp (96 * (depth + 1) + 160 + sn) ∗
        (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
          ProstDecodeErrOwn block rb'.x0 0 ∗ heap pa' sa'))) :
    Reaches onExit pc S (fun pc' => ⌜pc' = rb.x30⌝ ∗ sepExists fun rb' =>
      ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp (96 * (depth + 1) + 160 + sn) ∗
        sepExists fun physAfter => sepExists fun slotsAfter =>
          ⌜pa - mallocPhysCost 72 ≤ physAfter ∧ sa - mallocSlotsCost 72 ≤ slotsAfter⌝ ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
          ProstDecodeErrOwn block rb'.x0 0 ∗ heap physAfter slotsAfter) := by
  refine Reaches.mono_post (fun _ => sepConj_mono_right _ (sepExists_mono fun rb' =>
    sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))) hk
  let F : Nat → Nat → SepProp := fun p s =>
    ⌜pa - mallocPhysCost 72 ≤ p ∧ sa - mallocSlotsCost 72 ≤ s⌝ ∗
    ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
    ProstDecodeErrOwn block rb'.x0 0 ∗ heap p s
  exact Entails.trans (AtomSep.pure_sepConj_intro_left ⟨hpa', hsa'⟩ Entails.rfl)
    (Entails.trans (sepExists_intro (F pa') sa') (sepExists_intro (fun p => sepExists (F p)) pa'))

private theorem reaches_forget_slice_at_10th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C D E F G H I rest : SepProp} (slicePtr d l : BitVec 64) {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ G ∗ H ∗ I ∗ ptsToUninit slicePtr 16 ∗ rest) post) :
    Reaches onExit pc
      (A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ G ∗ H ∗ I ∗
        ptsToU64 slicePtr .full d ∗ ptsToU64 (slicePtr + 8#64) .full l ∗ rest) post :=
  Reaches.mono_pre
    (by sep_perm : (A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ G ∗ H ∗ I ∗
          ptsToU64 slicePtr .full d ∗ ptsToU64 (slicePtr + 8#64) .full l ∗ rest) ⊢
      (A ∗ B ∗ C ∗ D ∗ E ∗ (F ∗ G ∗ H ∗ I) ∗
        ptsToU64 slicePtr .full d ∗ ptsToU64 (slicePtr + 8#64) .full l ∗ rest))
    (reaches_forget_slice_at_7th slicePtr d l (Reaches.mono_pre (by sep_perm) hk))

theorem skip_field_ret_err_at_7c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {wt : WireType} {tag : BitVec 32} {depth : Nat} {bufPtrPtr slicePtr dataPtr errPtr : BitVec 64}
    {dq : Dfrac} {bs : List (BitVec 8)} {err : DecodeErr} {pa sa pa' sa' sn : Nat} {rb rbCur : MachineRegs}
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 96 ≤ rb.sp.toNat)
    (hpa' : pa - mallocPhysCost 72 ≤ pa') (hsa' : sa - mallocSlotsCost 72 ≤ sa')
    (hskip : skipField wt tag bs depth = .error err) (hcs : Saved22 rb rbCur)
    (hcode : ctx ⊢ CodeAtomLoaded skipFieldAtom pl) (hr : rbCur.x0 = errPtr ∧ rbCur.sp = rb.sp - 96#64) :
    Reaches onExit (pl.atomAddr skipFieldAtom.id + 0x7c#64)
      (ctx ∗ regsOwn rbCur ∗ (ptsToUninit (rb.sp - 96#64) 48 ∗ SkipSavedStack depth sn rb ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErrOwn block errPtr 0 ∗ heap pa' sa'))
      (SkipPost heap block wt tag depth bufPtrPtr slicePtr dataPtr dq bs pa sa sn rb) := by
  have _hcs := hcs.toCalleeSaved; obtain ⟨hx0, hspCur⟩ := hr
  cases rbCur; dsimp only at hx0 hspCur _hcs; rw [hx0, hspCur] at _hcs ⊢
  dsimp only [SkipSavedStack]; rw [skipPost_eq, hskip]; dsimp only
  simp only [sepConj_assoc]
  refine reaches_skip_err_witness block heap bufPtrPtr slicePtr dataPtr dq bs
    depth pa sa pa' sa' sn rb hpa' hsa' ?_
  sym_steps; sym_stack_free; sym_ret

theorem skip_field_err_at_c4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {wt : WireType} {tag : BitVec 32} {depth k : Nat}
    {bufPtrPtr slicePtr dataPtr curPtr curLenWord tagWord : BitVec 64}
    {dq : Dfrac} {bs tail40 : List (BitVec 8)} {err : DecodeErr} {pa sa sn : Nat} {rb rbCur : MachineRegs}
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 96 ≤ rb.sp.toNat)
    (hbudget : mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa)
    (hk : k < 11) (htagw : tagWord = 0x8000000000000000#64 + BitVec.ofNat 64 k)
    (htail40 : tail40.length = 40) (hskip : skipField wt tag bs depth = .error err)
    (hcs : Saved22 rb rbCur) (hcode : ctx ⊢ CodeAtomLoaded skipFieldAtom pl)
    (hven : pl.veneerAt skipFieldAtom.id 0xc8 = none)
    (herr_from : ErrFromHyp onExit pl ctx heap block sn) (hspCur : rbCur.sp = rb.sp - 96#64) :
    Reaches onExit (pl.atomAddr skipFieldAtom.id + 0xc4#64)
      (ctx ∗ regsOwn rbCur ∗ (ptsTo (rb.sp - 96#64) .full (leBytes64 tagWord ++ tail40) ∗
        SkipSavedStack depth sn rb ∗ ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full curPtr ∗
        ptsToU64 (slicePtr + 8#64) .full curLenWord ∗ ptsTo dataPtr dq bs ∗ heap pa sa))
      (SkipPost heap block wt tag depth bufPtrPtr slicePtr dataPtr dq bs pa sa sn rb) := by
  have _hcs := hcs.toCalleeSaved; cases rbCur; dsimp only at hspCur _hcs; rw [hspCur] at _hcs ⊢
  dsimp only [SkipSavedStack]; rw [skipPost_eq, hskip]; dsimp only
  simp only [sepConj_assoc]
  refine reaches_forget_slice_at_10th slicePtr curPtr curLenWord ?_
  have hlen48 : (leBytes64 tagWord ++ tail40).length = 48 := by rw [List.length_append, htail40]; rfl
  have hpure_call : (rb.sp - 96#64).toNat + 48 ≤ 2 ^ 64 ∧
      (leBytes64 tagWord ++ tail40).length = 48 ∧ mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa := by
    have hsp_lt := rb.sp.isLt
    have hsub := BitVec.toNat_sub_of_le
      (BitVec.le_def.mpr (show (96#64).toNat ≤ rb.sp.toNat from hsp_bound))
    rw [hsub]; exact ⟨by change rb.sp.toNat - 96 + 48 ≤ 2 ^ 64; omega, hlen48, hbudget.1, hbudget.2⟩
  sym_steps; sym_call (herr_from (rb.sp - 96#64) (leBytes64 tagWord ++ tail40) pa sa)
  refine reaches_forget_ptsTo_4th (rb.sp - 96#64) 48 hlen48 ?_
  refine reaches_wrap_err_5th (prostKindNonOwning_of_word tail40 hk htagw) ?_
  refine reaches_skip_err_witness block heap bufPtrPtr slicePtr dataPtr dq bs depth
    pa sa (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72) sn rb (Nat.le_refl _) (Nat.le_refl _) ?_
  sym_steps; sym_stack_free; sym_ret

theorem skip_field_err_at_c0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {wt : WireType} {tag : BitVec 32} {depth k : Nat}
    {bufPtrPtr slicePtr dataPtr curPtr curLenWord tagWord : BitVec 64}
    {dq : Dfrac} {bs : List (BitVec 8)} {err : DecodeErr} {pa sa sn : Nat} {rb rbCur : MachineRegs}
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 96 ≤ rb.sp.toNat)
    (hbudget : mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa)
    (hk : k < 11) (htagw : tagWord = 0x8000000000000000#64 + BitVec.ofNat 64 k)
    (hskip : skipField wt tag bs depth = .error err) (hcs : Saved22 rb rbCur)
    (hcode : ctx ⊢ CodeAtomLoaded skipFieldAtom pl) (hven : pl.veneerAt skipFieldAtom.id 0xc8 = none)
    (herr_from : ErrFromHyp onExit pl ctx heap block sn) (hr : rbCur.x8 = tagWord ∧ rbCur.sp = rb.sp - 96#64) :
    Reaches onExit (pl.atomAddr skipFieldAtom.id + 0xc0#64)
      (ctx ∗ regsOwn rbCur ∗ (ptsToUninit (rb.sp - 96#64) 48 ∗ SkipSavedStack depth sn rb ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full curPtr ∗
        ptsToU64 (slicePtr + 8#64) .full curLenWord ∗ ptsTo dataPtr dq bs ∗ heap pa sa))
      (SkipPost heap block wt tag depth bufPtrPtr slicePtr dataPtr dq bs pa sa sn rb) := by
  obtain ⟨hx8, hspCur⟩ := hr; cases rbCur; dsimp only at hx8 hspCur; rw [hx8, hspCur]
  sym_steps to 0xc4; refine reaches_materialize_uninit_4th fun pad40 hpad40 => ?_
  have hmerge : (ptsTo (rb.sp - 96#64) .full (leBytes64 tagWord) ∗
      ptsTo (rb.sp - 96#64 + 8#64) .full pad40) =
      ptsTo (rb.sp - 96#64) .full (leBytes64 tagWord ++ pad40) := by
    have hl8 : (leBytes64 tagWord).length = 8 := by simp [leBytes64]
    rw [ptsTo_append (by rw [hl8, hpad40]; omega), hl8]
  exact reaches_perm_from_2nd
    (skip_field_err_at_c4 (curPtr := curPtr) (curLenWord := curLenWord)
      hsp hsp_bound hbudget hk htagw hpad40 hskip
      (by rcases hcs with ⟨e22, e23, e24, e25, e26, e27, e28, d8, d9, d10, d11, d12, d13, d14, d15⟩
          exact ⟨e22, e23, e24, e25, e26, e27, e28, d8, d9, d10, d11, d12, d13, d14, d15⟩)
      hcode hven herr_from rfl)
    (by rw [← hmerge]; sep_perm)

theorem skip_field_ok_at_170 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {wt : WireType} {tag : BitVec 32} {depth : Nat} {bufPtrPtr slicePtr dataPtr : BitVec 64}
    {dq : Dfrac} {bs curBs : List (BitVec 8)} {pa sa sn : Nat} {rb rbCur : MachineRegs}
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 96 ≤ rb.sp.toNat)
    (hbnd_ptr : bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hcur_le : curBs.length ≤ bs.length) (hskip : skipField wt tag bs depth = .ok curBs)
    (hcs : Saved22 rb rbCur) (hcode : ctx ⊢ CodeAtomLoaded skipFieldAtom pl)
    (hr : rbCur.x19 = bufPtrPtr ∧ rbCur.sp = rb.sp - 96#64) :
    Reaches onExit (pl.atomAddr skipFieldAtom.id + 0x170#64)
      (ctx ∗ regsOwn rbCur ∗ (ptsToUninit (rb.sp - 96#64) 48 ∗ SkipSavedStack depth sn rb ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (bs.length - curBs.length)) ∗
        ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 curBs.length) ∗ ptsTo dataPtr dq bs ∗ heap pa sa))
      (SkipPost heap block wt tag depth bufPtrPtr slicePtr dataPtr dq bs pa sa sn rb) := by
  have _hcs := hcs.toCalleeSaved; obtain ⟨hx19, hspCur⟩ := hr
  cases rbCur; dsimp only at hx19 hspCur _hcs; rw [hx19, hspCur] at _hcs ⊢
  dsimp only [SkipSavedStack]; rw [skipPost_eq, hskip]; dsimp only [ProstBufCursorOwn]
  simp only [sepConj_assoc]
  have hcur_bnd : (dataPtr + BitVec.ofNat 64 (bs.length - curBs.length)).toNat + curBs.length ≤ 2 ^ 64 := by
    have := cursor_advance_bound hbnd_ptr.2.2 (k := bs.length - curBs.length) (by omega)
    simpa [show bs.length - (bs.length - curBs.length) = curBs.length by omega] using this
  have hbnd_post : (bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧
      (dataPtr + BitVec.ofNat 64 (bs.length - curBs.length)).toNat + curBs.length ≤ 2 ^ 64) = True :=
    propext ⟨fun _ => trivial, fun _ => ⟨hbnd_ptr.1, hbnd_ptr.2.1, hcur_bnd⟩⟩
  rw [hbnd_post]
  sym_steps; sym_stack_free; sym_ret

theorem skip_field_drop_at_ac {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {wt : WireType} {tag : BitVec 32} {depth n : Nat} {bufPtrPtr slicePtr dataPtr : BitVec 64}
    {dq : Dfrac} {bs curBs : List (BitVec 8)} {pa sa sn : Nat} {rb rbCur : MachineRegs}
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 96 ≤ rb.sp.toNat) (hbs_lt : bs.length < 2 ^ 64)
    (hbnd_ptr : bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hbudget : mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa)
    (hn_lt : n < 2 ^ 64) (hcur_le : curBs.length ≤ bs.length)
    (hskip_drop : skipField wt tag bs depth = dropExact n curBs) (hcs : Saved22 rb rbCur)
    (hcode : ctx ⊢ CodeAtomLoaded skipFieldAtom pl) (hven_c8 : pl.veneerAt skipFieldAtom.id 0xc8 = none)
    (herr_from : ErrFromHyp onExit pl ctx heap block sn)
    (hr : rbCur.x0 = BitVec.ofNat 64 n ∧ rbCur.x19 = bufPtrPtr ∧ rbCur.sp = rb.sp - 96#64) :
    Reaches onExit (pl.atomAddr skipFieldAtom.id + 0xac#64)
      (ctx ∗ regsOwn rbCur ∗ (ptsToUninit (rb.sp - 96#64) 48 ∗ SkipSavedStack depth sn rb ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (bs.length - curBs.length)) ∗
        ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 curBs.length) ∗ ptsTo dataPtr dq bs ∗ heap pa sa))
      (SkipPost heap block wt tag depth bufPtrPtr slicePtr dataPtr dq bs pa sa sn rb) := by
  obtain ⟨hx0, hx19, hspCur⟩ := hr; cases rbCur; dsimp only at hx0 hx19 hspCur; rw [hx0, hx19, hspCur]
  have hcur_lt : curBs.length < 2 ^ 64 := Nat.lt_of_le_of_lt hcur_le hbs_lt
  dsimp only [SkipSavedStack]; sym_steps; sym_branch hls
  · have hn_le : n ≤ curBs.length := by
      have h := BitVec.le_def.mp (of_decide_eq_true hls)
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_lt, Nat.mod_eq_of_lt hcur_lt] at h
      exact h
    have _hcs := hcs.toCalleeSaved
    rw [skipPost_eq, hskip_drop.trans (dropExact_ok_of_le hn_le)]; dsimp only [ProstBufCursorOwn]
    simp only [sepConj_assoc]
    have hdrop_len : (curBs.drop n).length = curBs.length - n := List.length_drop
    have hptr : bs.length - curBs.length + n = bs.length - (curBs.drop n).length := by
      rw [hdrop_len]; omega
    have hsub : BitVec.ofNat 64 curBs.length - BitVec.ofNat 64 n =
        BitVec.ofNat 64 (curBs.drop n).length := by
      rw [bv64_ofNat_sub hn_le hcur_lt, hdrop_len]
    have hcur_bnd : (dataPtr + BitVec.ofNat 64 (bs.length - (curBs.drop n).length)).toNat +
        (curBs.drop n).length ≤ 2 ^ 64 := by
      have hc := cursor_advance_bound hbnd_ptr.2.2 (k := bs.length - (curBs.drop n).length) (by omega)
      rw [show bs.length - (bs.length - (curBs.drop n).length) = (curBs.drop n).length by
        rw [hdrop_len]; omega] at hc
      exact hc
    have hbnd_post : (bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧
        (dataPtr + BitVec.ofNat 64 (bs.length - (curBs.drop n).length)).toNat +
          (curBs.drop n).length ≤ 2 ^ 64) = True :=
      propext ⟨fun _ => trivial, fun _ => ⟨hbnd_ptr.1, hbnd_ptr.2.1, hcur_bnd⟩⟩
    rw [hbnd_post]
    sym_steps; sym_stack_free
    rw [hptr, hsub]
    sym_ret
  · have hn_gt : curBs.length < n := by
      by_contra hle
      exact (of_decide_eq_false hls) (BitVec.le_def.mpr (by
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_lt, Nat.mod_eq_of_lt hcur_lt]
        omega))
    sym_steps to 0xc0
    exact reaches_perm_from_2nd
      (skip_field_err_at_c0 (curPtr := dataPtr + BitVec.ofNat 64 (bs.length - curBs.length))
        (curLenWord := BitVec.ofNat 64 curBs.length)
        hsp hsp_bound hbudget (k := 7) (by omega) rfl
        (hskip_drop.trans (dropExact_err_of_gt hn_gt))
        (by rcases hcs with ⟨e22, e23, e24, e25, e26, e27, e28, d8, d9, d10, d11, d12, d13, d14, d15⟩
            exact ⟨e22, e23, e24, e25, e26, e27, e28, d8, d9, d10, d11, d12, d13, d14, d15⟩)
        hcode hven_c8 herr_from ⟨rfl, rfl⟩)
      (by dsimp only [SkipSavedStack]; sep_perm)

end LibsignalBinary.Proofs.Spqr.ProtoVarintSkipBase
