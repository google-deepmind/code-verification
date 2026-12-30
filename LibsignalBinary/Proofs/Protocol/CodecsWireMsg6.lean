/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg7a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AllocGrow -- proof-setup: allow-public-import
import VerifiedLibraries.Mallocng
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6c
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6d
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg7i

/-!
# `P035` (`SignalMessage::try_from`) Pure & Spatial Helper Lemmas (`Protocol.CodecsWireMsg6`)

ISA-free pure bitvector/protobuf key-decode lemmas and `AtomSep` separation-logic packing/unpacking
lemmas shared across the ProofLib V5 verification of `SignalMessage::try_from` in
`Protocol.CodecsWireMsg7` for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsWireMsg6

open Arm64
open AtomSep (
  SepProp Dfrac Entails emp ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  ptsTo_nil ptsTo_append ptsToUninit_add ptsTo_uninit_of_full
  bupd_intro bupd_mono bupd_frame_l bupd_frame_r bupd_trans
  sepConj_assoc sepConj_mono_left sepConj_mono_right
  sepExists sepExists_intro sepExists_elim sepExists_sepConj_left
  pure_sepConj_intro_left pure_sepConj_elim_left
)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoGames.LibsignalSession (PublicKey ProtoSignalMessage SignalMessage SignalProtocolError)
open CryptoVerification.LibsignalProtoCodec (
  WireType decodeVarint decodeKey emptyProtoSignalMessage
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord speTagBaseWord isSpeCopyTag SignalProtocolErrorValOwn
  RustVecU8Own OptVecU8Own RustBoxSliceOwn OptBoxSliceOwn PublicKeyAt
  SignalMessageOwn SignalMessageResultOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (SliceRefOwn)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProstBufCursorOwn bytesMergeStepPhys)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (optU32Tag OptU32WordAt)
open LibsignalBinary.Proofs.Protocol.AllocGrow (BoxSliceRetOwn rustBoxSliceOwn_of_ret)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a (vecIntoBoxedPhysCost vecIntoBoxedSlotsCost)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b (
  decodeVarint_cons_bit7_false decodeVarintAux_suffix drop_chain suffix_of_drop_k
  reallocPhysCost_le_stepPhys reallocSlotsCost_le_36 SmProtoFieldsOwn
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6c (cursor_chain_ptr ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6d (add_off_bd)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg7a (
  SmNonDupErr pack_sm_err_copy OptVecHeapOwn CleanupVecOwn
  repack_rustVecU8_from_heapOwn pack_rustVecU8_empty
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg7i (pack_optU32_none pack_optVecU8_none)

/-! ## 1. Pure BitVec & Protobuf Key-Decode Helpers -/

theorem page_add_lo12 (a : BitVec 64) :
    (a &&& 0xfffffffffffff000#64) + (a &&& 0xfff#64) = a := by
  have hhi : a &&& 0xfffffffffffff000#64 = (a >>> 12) <<< 12 := by
    ext i hi
    simp only [BitVec.getElem_and, BitVec.getElem_shiftLeft, BitVec.getElem_ushiftRight]
    by_cases h12 : i < 12
    · have hm : (0xfffffffffffff000#64 : BitVec 64)[i] = false := by
        revert i hi h12; decide
      simp [h12, hm]
    · have hm : (0xfffffffffffff000#64 : BitVec 64)[i] = true := by
        revert i hi h12; decide
      have hle : 12 + (i - 12) = i := by omega
      simp [h12, hm, hle, BitVec.getLsbD_eq_getElem hi]
  have hlo : (a &&& 0xfff#64).toNat = a.toNat % 4096 := by
    rw [BitVec.toNat_and]
    change a.toNat &&& (2 ^ 12 - 1) = a.toNat % 4096
    exact Nat.and_two_pow_sub_one_eq_mod a.toNat 12
  rw [hhi]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, hlo, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight]
  have ha := a.isLt
  have hdiv : a.toNat >>> 12 = a.toNat / 4096 := Nat.shiftRight_eq_div_pow a.toNat 12
  rw [hdiv]
  have hshl : (a.toNat / 4096) <<< 12 = (a.toNat / 4096) * 4096 := Nat.shiftLeft_eq _ 12
  rw [hshl, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem lsr32_eq_zero_iff (key : BitVec 64) :
    (key >>> 32 == 0#64) = true ↔ key.toNat < 2 ^ 32 := by
  rw [beq_iff_eq]; constructor <;> intro h <;> bv_omega

theorem and7_toNat (key : BitVec 64) : (key &&& 7#64).toNat = key.toNat % 8 := by
  rw [BitVec.toNat_and]
  change key.toNat &&& (2 ^ 3 - 1) = key.toNat % 8
  exact Nat.and_two_pow_sub_one_eq_mod key.toNat 3

theorem wireType_of_lt6 {n : Nat} (h : n < 6) :
    ∃ wt : WireType, WireType.ofNat? n = some wt ∧ wt.toNat = n := by
  match n with
  | 0 => exact ⟨.varint, rfl, rfl⟩
  | 1 => exact ⟨.sixtyFourBit, rfl, rfl⟩
  | 2 => exact ⟨.lengthDelimited, rfl, rfl⟩
  | 3 => exact ⟨.startGroup, rfl, rfl⟩
  | 4 => exact ⟨.endGroup, rfl, rfl⟩
  | 5 => exact ⟨.thirtyTwoBit, rfl, rfl⟩
  | _ + 6 => omega

theorem wireType_none_of_ge6 {n : Nat} (h : 6 ≤ n) : WireType.ofNat? n = none := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩; rfl

theorem lsr3_w32_eq_div8 {key : BitVec 64} (hk : key.toNat < 2 ^ 32) :
    ((key.truncate 32) >>> 3).zeroExtend 64 = BitVec.ofNat 64 (key.toNat / 8) ∧
    ((key.truncate 32) >>> 3) = BitVec.ofNat 32 (key.toNat / 8) ∧
    key.toNat / 8 < 2 ^ 29 := by
  have htr : (key.truncate 32).toNat = key.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hk]
  have h29 : key.toNat / 8 < 2 ^ 29 := by omega
  have h32 : ((key.truncate 32) >>> 3) = BitVec.ofNat 32 (key.toNat / 8) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, htr, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]; omega
  refine ⟨?_, h32, h29⟩
  rw [h32]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : key.toNat / 8 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : key.toNat / 8 < 2 ^ 64)]

theorem decodeKey_of_valid {cur rest : List (BitVec 8)} {key : BitVec 64} {wt : WireType}
    (hdv : decodeVarint cur = some (key, rest)) (hk32 : key.toNat < 2 ^ 32)
    (hwt : WireType.ofNat? (key.toNat % 8) = some wt) (htag : 1 ≤ key.toNat / 8) :
    decodeKey cur = some ((key.toNat / 8, wt), rest) := by
  have hn1 : ¬ (2 ^ 32 ≤ key.toNat) := by omega
  have hn2 : ¬ (key.toNat / 8 < 1) := by omega
  unfold decodeKey; rw [hdv]; dsimp only; simp only [hn1, ↓reduceIte, hwt, hn2]

theorem decodeKey_none_of_ge32 {cur rest : List (BitVec 8)} {key : BitVec 64}
    (hdv : decodeVarint cur = some (key, rest)) (hge : 2 ^ 32 ≤ key.toNat) :
    decodeKey cur = none := by
  unfold decodeKey; rw [hdv]; dsimp only; simp only [hge, ↓reduceIte]

theorem decodeKey_none_of_wt_ge6 {cur rest : List (BitVec 8)} {key : BitVec 64}
    (hdv : decodeVarint cur = some (key, rest)) (hk32 : key.toNat < 2 ^ 32)
    (hge : 6 ≤ key.toNat % 8) :
    decodeKey cur = none := by
  have hn1 : ¬ (2 ^ 32 ≤ key.toNat) := by omega
  unfold decodeKey; rw [hdv]; dsimp only; simp only [hn1, ↓reduceIte, wireType_none_of_ge6 hge]

theorem decodeKey_none_of_tag0 {cur rest : List (BitVec 8)} {key : BitVec 64} {wt : WireType}
    (hdv : decodeVarint cur = some (key, rest)) (hk32 : key.toNat < 2 ^ 32)
    (hwt : WireType.ofNat? (key.toNat % 8) = some wt) (ht0 : key.toNat / 8 = 0) :
    decodeKey cur = none := by
  have hn1 : ¬ (2 ^ 32 ≤ key.toNat) := by omega
  unfold decodeKey; rw [hdv]; dsimp only; simp only [hn1, ↓reduceIte, hwt, ht0]; rfl

theorem fast1_cursor_advance {protoPtr : BitVec 64} {protoBs rest : List (BitVec 8)} {b0 : BitVec 8}
    (hcur_le : (b0 :: rest).length ≤ protoBs.length)
    (hcur_drop : b0 :: rest = protoBs.drop (protoBs.length - (b0 :: rest).length))
    (hpbs32 : protoBs.length < 2 ^ 32) (hf : b0.getLsbD 7 = false) :
    decodeVarint (b0 :: rest) = some (b0.signExtend 64, rest) ∧
    (protoPtr + BitVec.ofNat 64 (protoBs.length - (b0 :: rest).length)) + 1#64 =
      protoPtr + BitVec.ofNat 64 (protoBs.length - rest.length) ∧
    BitVec.ofNat 64 (b0 :: rest).length - 1#64 = BitVec.ofNat 64 rest.length ∧
    rest.length < (b0 :: rest).length ∧
    rest.length ≤ protoBs.length ∧
    rest = protoBs.drop (protoBs.length - rest.length) := by
  have hbs64 : protoBs.length < 2 ^ 64 := Nat.lt_trans hpbs32 (by decide)
  have hs1 := suffix_of_drop_k (s := b0 :: rest) (rest := rest) (k := 1) (by simp) rfl
  have hdc := drop_chain hcur_le hcur_drop hs1.1 hs1.2
  have hlen1 : (b0 :: rest).length - rest.length = 1 := by simp
  have hptr := cursor_chain_ptr protoPtr hbs64 hcur_le hs1.1
  rw [hlen1] at hptr
  have hsub : BitVec.ofNat 64 (b0 :: rest).length - 1#64 = BitVec.ofNat 64 rest.length := by
    simp only [List.length_cons]; bv_omega
  exact ⟨decodeVarint_cons_bit7_false rest hf, hptr, hsub, by simp, hdc.1, hdc.2⟩

theorem slice_varint_cursor_advance {protoPtr : BitVec 64} {protoBs cur rest : List (BitVec 8)}
    {key : BitVec 64} (hdv : decodeVarint cur = some (key, rest))
    (hcur_le : cur.length ≤ protoBs.length)
    (hcur_drop : cur = protoBs.drop (protoBs.length - cur.length))
    (hpbs32 : protoBs.length < 2 ^ 32) :
    let k := cur.length - rest.length
    1 ≤ k ∧ k ≤ cur.length ∧
    BitVec.ofNat 64 cur.length - BitVec.ofNat 64 k = BitVec.ofNat 64 rest.length ∧
    (protoPtr + BitVec.ofNat 64 (protoBs.length - cur.length)) + BitVec.ofNat 64 k =
      protoPtr + BitVec.ofNat 64 (protoBs.length - rest.length) ∧
    rest.length < cur.length ∧
    rest.length ≤ protoBs.length ∧
    rest = protoBs.drop (protoBs.length - rest.length) := by
  obtain ⟨j, hj1, hjl, hr⟩ := decodeVarintAux_suffix cur 0 0 key rest hdv
  have hbs64 : protoBs.length < 2 ^ 64 := Nat.lt_trans hpbs32 (by decide)
  have hs1 := suffix_of_drop_k hjl hr
  have hdc := drop_chain hcur_le hcur_drop hs1.1 hs1.2
  have hrlen : rest.length = cur.length - j := by rw [hr, List.length_drop]
  dsimp only
  refine ⟨by omega, by omega, ?_, cursor_chain_ptr protoPtr hbs64 hcur_le hs1.1,
    by omega, hdc.1, hdc.2⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le]
  · rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

theorem bv64_sub9_eq {n : Nat} (h9 : 9 ≤ n) (h32 : n < 2 ^ 32) :
    BitVec.ofNat 64 n - 9#64 = BitVec.ofNat 64 (n - 9) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by simp only [BitVec.le_def, BitVec.toNat_ofNat]; omega)]
  simp only [BitVec.toNat_ofNat]; omega

theorem bit7_false_of_sext64 {b : BitVec 8}
    (h : ¬ ((b.signExtend 64 &&& 0x8000000000000000#64 != 0#64) = true)) :
    b.getLsbD 7 = false := by
  revert b h; decide

theorem bit7_false_of_sext32 {b : BitVec 8}
    (h : ¬ (((b.signExtend 32).zeroExtend 64 &&& 0x80000000#64 != 0#64) = true)) :
    b.getLsbD 7 = false := by
  revert b h; decide

theorem gt10_to_ge11 {n : Nat} (hlt : n < 2 ^ 64)
    (h : BitVec.ult 10#64 (BitVec.ofNat 64 n) = true) : 11 ≤ n := by
  rw [BitVec.ult, decide_eq_true_eq, show (10#64 : BitVec 64).toNat = 10 from rfl,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h
  omega

theorem cleanup_cond_of_zero_or_neg1 {capW : BitVec 64}
    (h : capW = vecNoneNicheWord ∨ capW = 0#64) :
    (decide (2 ^ 64 ≤ (capW - 1#64).toNat + (3#64 : BitVec 64).toNat) &&
      ((capW - 1#64) + 3#64 != 0#64)) = true := by
  rcases h with rfl | rfl <;> decide

theorem cleanup_cond_of_pos_cap {cap : Nat} (h1 : 1 ≤ cap) (h63 : cap < 2 ^ 63) :
    (decide (2 ^ 64 ≤ (BitVec.ofNat 64 cap - 1#64).toNat + (3#64 : BitVec 64).toNat) &&
      ((BitVec.ofNat 64 cap - 1#64) + 3#64 != 0#64)) = false := by
  have hlt : (BitVec.ofNat 64 cap - 1#64).toNat + (3#64 : BitVec 64).toNat < 2 ^ 64 := by
    have hsub : (BitVec.ofNat 64 cap - 1#64).toNat = cap - 1 := by
      rw [BitVec.toNat_sub_of_le (by simp only [BitVec.le_def, BitVec.toNat_ofNat]; omega)]
      simp only [BitVec.toNat_ofNat]; omega
    rw [hsub, show (3#64 : BitVec 64).toNat = 3 from rfl]; omega
  have hdec : decide (2 ^ 64 ≤ (BitVec.ofNat 64 cap - 1#64).toNat + (3#64 : BitVec 64).toNat) = false :=
    decide_eq_false (by omega)
  simp only [hdec, Bool.false_and]

theorem leBytes64_pack_u32 (lo hi : BitVec 32) :
    Arm64.leBytes64 ((hi.zeroExtend 64 <<< 32) ||| lo.zeroExtend 64) =
      Arm64.leBytes32 lo ++ Arm64.leBytes32 hi := by
  have hlo : ∀ k, 32 ≤ k → lo.getLsbD k = false := fun k hk => by
    simp [BitVec.getLsbD, Nat.testBit_lt_two_pow (lt_of_lt_of_le lo.isLt (Nat.pow_le_pow_right (by omega) hk))]
  simp only [Arm64.leBytes64, Arm64.leBytes32, List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext i hi'; simp [
      show i < 32 by omega, show i < 64 by omega,
      show 8 + i < 32 by omega, show 8 + i < 64 by omega,
      show 16 + i < 32 by omega, show 16 + i < 64 by omega,
      show 24 + i < 32 by omega, show 24 + i < 64 by omega,
      show 32 + i < 64 by omega, show ¬ (32 + i < 32) by omega,
      show 40 + i < 64 by omega, show ¬ (40 + i < 32) by omega, show 40 + i - 32 = 8 + i by omega,
      show 48 + i < 64 by omega, show ¬ (48 + i < 32) by omega, show 48 + i - 32 = 16 + i by omega,
      show 56 + i < 64 by omega, show ¬ (56 + i < 32) by omega, show 56 + i - 32 = 24 + i by omega,
      hlo (40 + i) (by omega), hlo (48 + i) (by omega), hlo (56 + i) (by omega)])

theorem deserialize_err_cases {rkBs : List (BitVec 8)} {err : SignalProtocolError}
    (h : PublicKey.deserialize rkBs = .error err) :
    err = .noKeyTypeIdentifier ∨ (∃ t, err = .badKeyType t) ∨ (∃ n, err = .badKeyLength n) := by
  unfold PublicKey.deserialize at h
  cases rkBs with
  | nil => injection h with he; exact Or.inl he.symm
  | cons t rest =>
    dsimp only at h
    split at h
    · injection h with he; exact Or.inr (Or.inl ⟨t, he.symm⟩)
    · split at h
      · nomatch h
      · injection h with he; exact Or.inr (Or.inr ⟨_, he.symm⟩)

theorem smNonDup_curve_err {rkBs : List (BitVec 8)} {err : SignalProtocolError}
    (h : PublicKey.deserialize rkBs = .error err) : SmNonDupErr err := by
  rcases deserialize_err_cases h with rfl | ⟨t, rfl⟩ | ⟨n, rfl⟩ <;>
    exact ⟨fun _ _ h => SignalProtocolError.noConfusion h,
      fun _ _ h => SignalProtocolError.noConfusion h,
      fun h => SignalProtocolError.noConfusion h⟩

theorem list_len32_ex : ∀ {bs : List (BitVec 8)}, bs.length = 32 →
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
      b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31,
      bs = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
            b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 ::
    b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 ::
    b16 :: b17 :: b18 :: b19 :: b20 :: b21 :: b22 :: b23 ::
    b24 :: b25 :: b26 :: b27 :: b28 :: b29 :: b30 :: b31 :: [], _ =>
    ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
     b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, rfl⟩

theorem vecIntoBoxed_cost_bounds {bs : List (BitVec 8)} {bsLen : Nat}
    (hle : bs.length ≤ bsLen) (hbs32 : bsLen < 2 ^ 32) :
    bs.length ≤ MAX_MALLOC_REQ ∧
    vecIntoBoxedPhysCost bs ≤ bytesMergeStepPhys bsLen ∧
    vecIntoBoxedSlotsCost bs ≤ 36 := by
  refine ⟨by unfold MAX_MALLOC_REQ; omega, ?_, ?_⟩
  · unfold vecIntoBoxedPhysCost; split; · exact Nat.zero_le _
    · exact reallocPhysCost_le_stepPhys hle
  · unfold vecIntoBoxedSlotsCost; split; · exact Nat.zero_le _
    · exact reallocSlotsCost_le_36 bs.length

/-! ## 2. Cursor, Scalar, & Cleanup Spatial Helpers -/

theorem ptsTo_split_last_byte {curPtr : BitVec 64} {dq : Dfrac} {cur : List (BitVec 8)}
    (hne : cur ≠ []) (hcur64 : cur.length < 2 ^ 64) (_hbnd : curPtr.toNat + cur.length ≤ 2 ^ 64) :
    ptsTo curPtr dq cur =
      (ptsTo curPtr dq cur.dropLast ∗
       ptsToU8 ((curPtr + BitVec.ofNat 64 cur.length) + 0xffffffffffffffff#64) dq (cur.getLast hne)) := by
  have h1 : 1 ≤ cur.length := List.length_pos_of_ne_nil hne
  have hcat : cur = cur.dropLast ++ [cur.getLast hne] := (List.dropLast_append_getLast hne).symm
  have hdl : cur.dropLast.length = cur.length - 1 := List.length_dropLast
  have hm1_lt : cur.length - 1 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ 1) hcur64
  have hp : curPtr + BitVec.ofNat 64 (cur.length - 1) =
      (curPtr + BitVec.ofNat 64 cur.length) + 0xffffffffffffffff#64 := by
    have hsub1 : BitVec.ofNat 64 cur.length - 1#64 = BitVec.ofNat 64 (cur.length - 1) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcur64]; omega),
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hcur64, Nat.mod_eq_of_lt hm1_lt]
    rw [← hsub1]; bv_omega
  conv => lhs; rw [hcat]
  rw [ptsTo_append (by rw [hdl]; simp; omega), hdl, hp]; rfl

theorem cursor_unpack (bufPtrPtr slicePtr dataPtr : BitVec 64) (cur : List (BitVec 8)) :
    ProstBufCursorOwn bufPtrPtr slicePtr dataPtr cur ⊢
      ⌜bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧
        dataPtr.toNat + cur.length ≤ 2 ^ 64⌝ ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗
      ptsToU64 slicePtr .full dataPtr ∗
      ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 cur.length) := by
  unfold ProstBufCursorOwn; exact Entails.rfl

theorem cursor_repack (bufPtrPtr slicePtr dataPtr : BitVec 64) (cur : List (BitVec 8))
    (h1 : bufPtrPtr.toNat + 8 ≤ 2 ^ 64) (h2 : slicePtr.toNat + 16 ≤ 2 ^ 64)
    (h3 : dataPtr.toNat + cur.length ≤ 2 ^ 64) :
    (ptsToU64 bufPtrPtr .full slicePtr ∗
      ptsToU64 slicePtr .full dataPtr ∗
      ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 cur.length)) ⊢
      ProstBufCursorOwn bufPtrPtr slicePtr dataPtr cur := by
  unfold ProstBufCursorOwn; exact pure_sepConj_intro_left ⟨h1, h2, h3⟩ Entails.rfl

private theorem bupd_pair_local {A A' B B' : SepProp} (h1 : A ⊢ |==> A') (h2 : B ⊢ |==> B') :
    (A ∗ B) ⊢ |==> (A' ∗ B') :=
  Entails.trans (sepConj_mono_left B h1)
    (Entails.trans (bupd_frame_r A' B)
      (Entails.trans (bupd_mono (Entails.trans (sepConj_mono_right A' h2) (bupd_frame_l A' B')))
        (Entails.of_eq (bupd_trans _))))

theorem cursor_to_uninit (bufPtrPtr slicePtr dataPtr : BitVec 64) (cur : List (BitVec 8)) :
    ProstBufCursorOwn bufPtrPtr slicePtr dataPtr cur ⊢
      |==> (ptsToUninit bufPtrPtr 8 ∗ ptsToUninit slicePtr 16) := by
  unfold ProstBufCursorOwn
  refine pure_sepConj_elim_left fun _ => ?_
  have h1 : ptsToU64 bufPtrPtr .full slicePtr ⊢ |==> ptsToUninit bufPtrPtr 8 := by
    simpa [ptsToU64, leBytes64] using ptsTo_uninit_of_full bufPtrPtr (leBytes64 slicePtr)
  have h2 : ptsToU64 slicePtr .full dataPtr ⊢ |==> ptsToUninit slicePtr 8 := by
    simpa [ptsToU64, leBytes64] using ptsTo_uninit_of_full slicePtr (leBytes64 dataPtr)
  have h3 : ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 cur.length) ⊢
      |==> ptsToUninit (slicePtr + 8#64) 8 := by
    simpa [ptsToU64, leBytes64] using
      ptsTo_uninit_of_full (slicePtr + 8#64) (leBytes64 (BitVec.ofNat 64 cur.length))
  refine Entails.trans (bupd_pair_local h1 (bupd_pair_local h2 h3)) (bupd_mono ?_)
  rw [← ptsToUninit_add (addr := slicePtr) (m := 8) (n := 8) (by decide)]; exact Entails.rfl

theorem sliceRef_to_uninit (slicePtr dPtr : BitVec 64) (len : Nat) :
    SliceRefOwn slicePtr dPtr len ⊢ |==> ptsToUninit slicePtr 16 := by
  have heq : SliceRefOwn slicePtr dPtr len =
      ptsTo slicePtr .full (leBytes64 dPtr ++ leBytes64 (BitVec.ofNat 64 len)) :=
    (ptsToU64_pair_eq slicePtr dPtr (BitVec.ofNat 64 len)).symm
  rw [heq]; simpa [leBytes64] using ptsTo_uninit_of_full slicePtr (leBytes64 dPtr ++ leBytes64 (BitVec.ofNat 64 len))

theorem optU32_to_uninit (slot : BitVec 64) (o : Option (BitVec 32)) :
    OptU32WordAt slot .full o ⊢ |==> ptsToUninit slot 8 := by
  cases o with
  | none =>
    dsimp only [OptU32WordAt]
    refine sepExists_elim fun t4 => pure_sepConj_elim_left fun ⟨_, ht4⟩ => ?_
    have h1 : ptsToU32 slot .full 0#32 ⊢ |==> ptsToUninit slot 4 := by
      simpa [ptsToU32, leBytes32] using ptsTo_uninit_of_full slot (leBytes32 0#32)
    have h2 : ptsTo (slot + 4#64) .full t4 ⊢ |==> ptsToUninit (slot + 4#64) 4 := by
      simpa [ht4] using ptsTo_uninit_of_full (slot + 4#64) t4
    refine Entails.trans (bupd_pair_local h1 h2) (bupd_mono ?_)
    rw [← ptsToUninit_add (addr := slot) (m := 4) (n := 4) (by decide)]; exact Entails.rfl
  | some v =>
    dsimp only [OptU32WordAt]
    refine pure_sepConj_elim_left fun _ => ?_
    have h1 : ptsToU32 slot .full 1#32 ⊢ |==> ptsToUninit slot 4 := by
      simpa [ptsToU32, leBytes32] using ptsTo_uninit_of_full slot (leBytes32 1#32)
    have h2 : ptsToU32 (slot + 4#64) .full v ⊢ |==> ptsToUninit (slot + 4#64) 4 := by
      simpa [ptsToU32, leBytes32] using ptsTo_uninit_of_full (slot + 4#64) (leBytes32 v)
    refine Entails.trans (bupd_pair_local h1 h2) (bupd_mono ?_)
    rw [← ptsToUninit_add (addr := slot) (m := 4) (n := 4) (by decide)]; exact Entails.rfl

theorem ptsToU32_pair_eq_u64 (p : BitVec 64) (lo hi : BitVec 32) :
    (ptsToU32 p .full lo ∗ ptsToU32 (p + 4#64) .full hi) =
      ptsToU64 p .full ((hi.zeroExtend 64 <<< 32) ||| lo.zeroExtend 64) := by
  dsimp only [ptsToU64, ptsToU32]
  rw [leBytes64_pack_u32, ptsTo_append (by simp [Arm64.leBytes32])]
  simp [Arm64.leBytes32]

theorem ptsToU64_split_u32 (p w : BitVec 64) :
    ptsToU64 p .full w =
      (ptsToU32 p .full (w.truncate 32) ∗ ptsToU32 (p + 4#64) .full ((w >>> 32).truncate 32)) := by
  have hw : w = ((w >>> 32).truncate 32).zeroExtend 64 <<< 32 ||| (w.truncate 32).zeroExtend 64 := by
    ext i hi
    by_cases h32 : i < 32
    · simp [BitVec.getElem_or, BitVec.getElem_shiftLeft, h32, BitVec.getLsbD_eq_getElem, hi]
    · simp [BitVec.getElem_or, BitVec.getElem_shiftLeft, h32, BitVec.getLsbD_eq_getElem, hi,
        show i - 32 < 32 by omega, show 32 + (i - 32) = i by omega]
  conv_lhs => rw [hw]
  exact (ptsToU32_pair_eq_u64 p (w.truncate 32) ((w >>> 32).truncate 32)).symm

theorem optU32_to_u32_pair (ptr : BitVec 64) (opt : Option (BitVec 32)) :
    OptU32WordAt ptr .full opt ⊢
      ∃ₛ v : BitVec 32,
        ⌜(match opt with | none => True | some x => v = x) ∧ ptr.toNat + 8 ≤ 2 ^ 64⌝ ∗
        ptsToU32 ptr .full (optU32Tag opt) ∗ ptsToU32 (ptr + 4#64) .full v := by
  cases opt with
  | none =>
    dsimp only [OptU32WordAt, optU32Tag]
    refine sepExists_elim fun pad => pure_sepConj_elim_left fun ⟨h8, hp4⟩ => ?_
    let w := Arm64.word32OfBytesLE pad 0
    have hw : ptsTo (ptr + 4#64) .full pad = ptsToU32 (ptr + 4#64) .full w := by
      dsimp only [ptsToU32, w]
      rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega), List.drop_zero,
        List.take_of_length_le (Nat.le_of_eq hp4)]
    rw [hw]
    refine Entails.trans (pure_sepConj_intro_left ⟨trivial, h8⟩ Entails.rfl)
      (sepExists_intro (fun v => ⌜True ∧ ptr.toNat + 8 ≤ 2 ^ 64⌝ ∗ ptsToU32 ptr .full 0#32 ∗ ptsToU32 (ptr + 4#64) .full v) w)
  | some x =>
    dsimp only [OptU32WordAt, optU32Tag]
    refine pure_sepConj_elim_left fun h8 => ?_
    refine Entails.trans (pure_sepConj_intro_left ⟨rfl, h8⟩ Entails.rfl)
      (sepExists_intro (fun v => ⌜v = x ∧ ptr.toNat + 8 ≤ 2 ^ 64⌝ ∗ ptsToU32 ptr .full 1#32 ∗ ptsToU32 (ptr + 4#64) .full v) x)

theorem optVec_to_some {block : BitVec 64 → Nat → SepProp} {slot : BitVec 64} {bs : List (BitVec 8)} :
    RustVecU8Own block slot .full bs ⊢ OptVecU8Own block slot .full (some bs) := Entails.rfl

theorem pack_optU32_some_at {slot : BitVec 64} {v : BitVec 32} (hbd : slot.toNat + 8 ≤ 2 ^ 64) :
    (ptsToU32 slot .full 1#32 ∗ ptsToU32 (slot + 4#64) .full v) ⊢ OptU32WordAt slot .full (some v) := by
  unfold OptU32WordAt; exact pure_sepConj_intro_left hbd Entails.rfl

theorem pack_sm_empty_proto_fields (block : BitVec 64 → Nat → SepProp) {spF : BitVec 64}
    {rkT ctT pqT adT cntT prvT : List (BitVec 8)}
    (hspF : spF.toNat + 320 ≤ 2 ^ 64)
    (hrkT : rkT.length = 16) (hctT : ctT.length = 16) (hpqT : pqT.length = 16) (hadT : adT.length = 16)
    (hcntT : cntT.length = 4) (hprvT : prvT.length = 4) :
    (ptsToU64 (spF + 0x98#64) .full 0xffffffffffffffff#64 ∗ ptsTo (spF + 0xa0#64) .full rkT ∗
     ptsToU64 (spF + 0xb0#64) .full 0xffffffffffffffff#64 ∗ ptsTo (spF + 0xb8#64) .full ctT ∗
     ptsToU64 (spF + 0xc8#64) .full 0xffffffffffffffff#64 ∗ ptsTo (spF + 0xd0#64) .full pqT ∗
     ptsToU64 (spF + 0xe0#64) .full 0xffffffffffffffff#64 ∗ ptsTo (spF + 0xe8#64) .full adT ∗
     ptsToU32 (spF + 0xf8#64) .full 0#32 ∗ ptsTo (spF + 0xfc#64) .full cntT ∗
     ptsToU32 (spF + 0x100#64) .full 0#32 ∗ ptsTo (spF + 0x104#64) .full prvT) ⊢
    SmProtoFieldsOwn block spF emptyProtoSignalMessage := by
  unfold SmProtoFieldsOwn; dsimp only [emptyProtoSignalMessage]
  have h98 := pack_optVecU8_none block (slot := spF + 0x98#64) (add_off_bd (off := 0x98) (by omega)) hrkT
  have hb0 := pack_optVecU8_none block (slot := spF + 0xb0#64) (add_off_bd (off := 0xb0) (by omega)) hctT
  have hc8 := pack_optVecU8_none block (slot := spF + 0xc8#64) (add_off_bd (off := 0xc8) (by omega)) hpqT
  have he0 := pack_optVecU8_none block (slot := spF + 0xe0#64) (add_off_bd (off := 0xe0) (by omega)) hadT
  have hf8 := pack_optU32_none (slot := spF + 0xf8#64) (add_off_bd (off := 0xf8) (by omega)) hcntT
  have h100 := pack_optU32_none (slot := spF + 0x100#64) (add_off_bd (off := 0x100) (by omega)) hprvT
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h98 hb0 hc8 he0 hf8 h100
  dsimp only [ptsToU64, ptsToU32, vecNoneNicheWord] at h98 hb0 hc8 he0 hf8 h100 ⊢
  sep_rw [h98, hb0, hc8, he0, hf8, h100]; sep_frame

/-! ## 3. Error Packing & Vector Cleanup / Assembly Helpers -/

theorem ro16_as_u128 (addr : BitVec 64) (tag : Nat) :
    ptsTo addr .discarded
      (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + BitVec.ofNat 64 tag)) =
    ptsToU128 addr .discarded
      (Arm64.word128OfBytesLE
        (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + BitVec.ofNat 64 tag)) 0) := by
  have h16 : (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + BitVec.ofNat 64 tag)).length = 16 := by
    simp [leBytes64]
  dsimp only [ptsToU128]
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [h16]), List.drop_zero,
    List.take_of_length_le (by omega)]

theorem pack_sret_err_q0_payload {block : BitVec 64 → Nat → SepProp} {sretPtr : BitVec 64}
    {tag : Nat} {payloadK tailRest tail64 : List (BitVec 8)} {err : SignalProtocolError}
    (hsret : sretPtr.toNat + 120 ≤ 2 ^ 64) (hcopy : isSpeCopyTag tag = true)
    (hne23 : tag ≠ 23) (hnd : SmNonDupErr err)
    (hlen : payloadK.length + tailRest.length = 40) (ht64 : tail64.length = 64) :
    (ptsToU128 sretPtr .full
      (Arm64.word128OfBytesLE
        (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + BitVec.ofNat 64 tag)) 0) ∗
      ptsTo (sretPtr + 0x10#64) .full payloadK ∗
      ptsTo (sretPtr + 0x10#64 + BitVec.ofNat 64 payloadK.length) .full tailRest ∗
      ptsTo (sretPtr + 0x38#64) .full tail64) ⊢
    SignalMessageResultOwn block sretPtr .full (.error err) := by
  have h16 : (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + BitVec.ofNat 64 tag)).length = 16 := by
    simp [leBytes64]
  have hq0 := AtomSep.Pure.leBytes128_word128OfBytesLE
    (xs := leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + BitVec.ofNat 64 tag))
    (off := 0) (by simp [h16])
  rw [List.drop_zero, List.take_of_length_le (by omega)] at hq0
  dsimp only [ptsToU128]
  rw [hq0, ptsTo_append (by simp [leBytes64]), show (leBytes64 vecNoneNicheWord).length = 8 from rfl]
  have hp40 : (ptsTo (sretPtr + 0x10#64) .full payloadK ∗
      ptsTo (sretPtr + 0x10#64 + BitVec.ofNat 64 payloadK.length) .full tailRest) =
      ptsTo (sretPtr + 0x10#64) .full (payloadK ++ tailRest) := by
    rw [ptsTo_append (by omega)]
  have hplen : (payloadK ++ tailRest).length = 40 := by simp [hlen]
  refine Entails.trans ?_ (pack_sm_err_copy hsret hcopy hne23 hnd hplen ht64)
  dsimp only [ptsToU64]; sep_rw [Entails.of_eq hp40]; sep_frame

theorem pack_sret_err_q0 {block : BitVec 64 → Nat → SepProp} {sretPtr : BitVec 64}
    {tag : Nat} {tail40 tail64 : List (BitVec 8)} {err : SignalProtocolError}
    (hsret : sretPtr.toNat + 120 ≤ 2 ^ 64) (hcopy : isSpeCopyTag tag = true)
    (hne23 : tag ≠ 23) (hnd : SmNonDupErr err)
    (ht40 : tail40.length = 40) (ht64 : tail64.length = 64) :
    (ptsToU128 sretPtr .full
      (Arm64.word128OfBytesLE
        (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + BitVec.ofNat 64 tag)) 0) ∗
      ptsTo (sretPtr + 0x10#64) .full tail40 ∗
      ptsTo (sretPtr + 0x38#64) .full tail64) ⊢
    SignalMessageResultOwn block sretPtr .full (.error err) := by
  have h := pack_sret_err_q0_payload (block := block) (sretPtr := sretPtr)
    (tag := tag) (payloadK := []) (tailRest := tail40) (tail64 := tail64)
    (err := err) hsret hcopy hne23 hnd (by simp [ht40]) ht64
  rw [List.length_nil, ptsTo_nil, show (BitVec.ofNat 64 0) = 0#64 from rfl, BitVec.add_zero] at h
  exact Entails.trans (by sep_frame) h

theorem pack_sret_err_w64 {block : BitVec 64 → Nat → SepProp} {sretPtr payloadW : BitVec 64}
    {tag : Nat} {tail32 tail64 : List (BitVec 8)} {err : SignalProtocolError}
    (hsret : sretPtr.toNat + 120 ≤ 2 ^ 64) (hcopy : isSpeCopyTag tag = true)
    (hne23 : tag ≠ 23) (hnd : SmNonDupErr err)
    (ht32 : tail32.length = 32) (ht64 : tail64.length = 64) :
    (ptsToU64 sretPtr .full vecNoneNicheWord ∗
      ptsToU64 (sretPtr + 8#64) .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗
      ptsToU64 (sretPtr + 0x10#64) .full payloadW ∗
      ptsTo (sretPtr + 0x18#64) .full tail32 ∗
      ptsTo (sretPtr + 0x38#64) .full tail64) ⊢
    SignalMessageResultOwn block sretPtr .full (.error err) := by
  have hjoin : (ptsToU64 (sretPtr + 0x10#64) .full payloadW ∗ ptsTo (sretPtr + 0x18#64) .full tail32) =
      ptsTo (sretPtr + 0x10#64) .full (leBytes64 payloadW ++ tail32) := by
    dsimp only [ptsToU64]
    rw [ptsTo_append (by simp [leBytes64, ht32]), show (leBytes64 payloadW).length = 8 from rfl]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have h40 : (leBytes64 payloadW ++ tail32).length = 40 := by simp [leBytes64, ht32]
  refine Entails.trans ?_ (pack_sm_err_copy hsret hcopy hne23 hnd h40 ht64)
  sep_rw [Entails.of_eq hjoin]; sep_frame

theorem cleanupVecOwn_open (block : BitVec 64 → Nat → SepProp) (capW ptrW : BitVec 64) :
    CleanupVecOwn block capW ptrW ⊢
      ∃ₛ allocCap : Nat,
        ⌜(allocCap = 0 ∧ (capW = vecNoneNicheWord ∨ capW = 0#64)) ∨
          (1 ≤ allocCap ∧ allocCap < 2 ^ 63 ∧ capW = BitVec.ofNat 64 allocCap ∧
            ptrW ≠ 0#64 ∧ ptrW.toNat + allocCap ≤ 2 ^ 64)⌝ ∗
        (if allocCap = 0 then emp else ptsToUninit ptrW allocCap ∗ block ptrW allocCap) :=
  Entails.rfl

theorem optVecHeap_none_open (block : BitVec 64 → Nat → SepProp) (capW ptrW : BitVec 64) :
    OptVecHeapOwn block capW ptrW none ⊢ ⌜capW = vecNoneNicheWord⌝ ∗ emp :=
  Entails.rfl

theorem optVecHeap_some_open (block : BitVec 64 → Nat → SepProp) (capW ptrW : BitVec 64)
    (bs : List (BitVec 8)) :
    OptVecHeapOwn block capW ptrW (some bs) ⊢
      ∃ₛ cap : Nat,
        ⌜capW = BitVec.ofNat 64 cap ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
          ptrW ≠ 0#64 ∧ ptrW.toNat + cap ≤ 2 ^ 64⌝ ∗
        (if cap = 0 then emp else ptsTo ptrW .full bs ∗
          ptsToUninit (ptrW + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block ptrW cap) :=
  Entails.rfl

theorem optVecHeap_none_or_cap (block : BitVec 64 → Nat → SepProp)
    (capW ptrW : BitVec 64) (opt : Option (List (BitVec 8))) :
    OptVecHeapOwn block capW ptrW opt ⊢
      ⌜capW = vecNoneNicheWord ∨ ∃ cap : Nat, cap < 2 ^ 63 ∧ capW = BitVec.ofNat 64 cap⌝ ∗
      OptVecHeapOwn block capW ptrW opt := by
  cases opt with
  | none =>
    dsimp only [OptVecHeapOwn]
    exact pure_sepConj_elim_left fun h => pure_sepConj_intro_left (Or.inl h) (pure_sepConj_intro_left h Entails.rfl)
  | some bs =>
    dsimp only [OptVecHeapOwn]
    refine sepExists_elim fun cap => pure_sepConj_elim_left fun ⟨hcw, hle, hc63, hnz, hbnd⟩ => ?_
    refine pure_sepConj_intro_left (Or.inr ⟨cap, hc63, hcw⟩) ?_
    exact Entails.trans (pure_sepConj_intro_left ⟨hcw, hle, hc63, hnz, hbnd⟩ Entails.rfl)
      (sepExists_intro (fun c =>
        ⌜capW = BitVec.ofNat 64 c ∧ bs.length ≤ c ∧ c < 2 ^ 63 ∧ ptrW ≠ 0#64 ∧ ptrW.toNat + c ≤ 2 ^ 64⌝ ∗
        (if c = 0 then emp else ptsTo ptrW .full bs ∗
          ptsToUninit (ptrW + BitVec.ofNat 64 bs.length) (c - bs.length) ∗ block ptrW c)) cap)

def RkTailOwn (block : BitVec 64 → Nat → SepProp)
    (ptrW : BitVec 64) (cap : Nat) (rkBs : List (BitVec 8)) : SepProp :=
  if cap = 0 then emp
  else ptsToUninit (ptrW + BitVec.ofNat 64 rkBs.length) (cap - rkBs.length) ∗ block ptrW cap

theorem optVecHeap_rk_split (block : BitVec 64 → Nat → SepProp)
    (capW ptrW : BitVec 64) (rkBs : List (BitVec 8)) :
    OptVecHeapOwn block capW ptrW (some rkBs) ⊢
      ∃ₛ cap : Nat,
        ⌜capW = BitVec.ofNat 64 cap ∧ rkBs.length ≤ cap ∧ cap < 2 ^ 63 ∧
          ptrW ≠ 0#64 ∧ ptrW.toNat + cap ≤ 2 ^ 64 ∧ ptrW.toNat + rkBs.length ≤ 2 ^ 64⌝ ∗
        ptsTo ptrW .full rkBs ∗ RkTailOwn block ptrW cap rkBs := by
  unfold OptVecHeapOwn RkTailOwn; dsimp only
  refine sepExists_elim fun cap => pure_sepConj_elim_left fun ⟨hcw, hle, hc63, hnz, hbnd⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro (fun c =>
    ⌜capW = BitVec.ofNat 64 c ∧ rkBs.length ≤ c ∧ c < 2 ^ 63 ∧
      ptrW ≠ 0#64 ∧ ptrW.toNat + c ≤ 2 ^ 64 ∧ ptrW.toNat + rkBs.length ≤ 2 ^ 64⌝ ∗
    ptsTo ptrW .full rkBs ∗
    (if c = 0 then emp else ptsToUninit (ptrW + BitVec.ofNat 64 rkBs.length) (c - rkBs.length) ∗ block ptrW c)) cap)
  by_cases hc0 : cap = 0
  · have hnil : rkBs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hc0 hnil; simp only [↓reduceIte, ptsTo_nil]
    exact pure_sepConj_intro_left ⟨hcw, hle, hc63, hnz, hbnd, by omega⟩ (by sep_frame)
  · simp only [hc0, ↓reduceIte]
    exact pure_sepConj_intro_left ⟨hcw, hle, hc63, hnz, hbnd, by omega⟩ (by sep_frame)

theorem optVecHeap_rk_rejoin (block : BitVec 64 → Nat → SepProp)
    {ptrW : BitVec 64} {cap : Nat} {rkBs : List (BitVec 8)}
    (hle : rkBs.length ≤ cap) (hc63 : cap < 2 ^ 63)
    (hnz : ptrW ≠ 0#64) (hbnd : ptrW.toNat + cap ≤ 2 ^ 64) :
    (ptsTo ptrW .full rkBs ∗ RkTailOwn block ptrW cap rkBs) ⊢
      OptVecHeapOwn block (BitVec.ofNat 64 cap) ptrW (some rkBs) := by
  unfold OptVecHeapOwn RkTailOwn; dsimp only
  refine Entails.trans ?_ (sepExists_intro (fun c =>
    ⌜BitVec.ofNat 64 cap = BitVec.ofNat 64 c ∧ rkBs.length ≤ c ∧ c < 2 ^ 63 ∧
      ptrW ≠ 0#64 ∧ ptrW.toNat + c ≤ 2 ^ 64⌝ ∗
    (if c = 0 then emp else ptsTo ptrW .full rkBs ∗
      ptsToUninit (ptrW + BitVec.ofNat 64 rkBs.length) (c - rkBs.length) ∗ block ptrW c)) cap)
  by_cases hc0 : cap = 0
  · have hnil : rkBs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hc0 hnil; simp only [↓reduceIte, ptsTo_nil]
    exact pure_sepConj_intro_left ⟨trivial, by omega, hc63, hnz, by omega⟩ (by sep_frame)
  · simp only [hc0, ↓reduceIte]
    exact pure_sepConj_intro_left ⟨trivial, hle, hc63, hnz, hbnd⟩ (by sep_frame)

def PqReadyOwn (block : BitVec 64 → Nat → SepProp)
    (capW ptrW lenW : BitVec 64) (pqBs : List (BitVec 8)) : SepProp :=
  (⌜capW = 0#64 ∧ ptrW = 1#64 ∧ lenW = 0#64 ∧ pqBs = []⌝ ∗ emp) ∨ₛ
  (⌜lenW = BitVec.ofNat 64 pqBs.length⌝ ∗ OptVecHeapOwn block capW ptrW (some pqBs))

theorem optVecHeap_to_pqReady (block : BitVec 64 → Nat → SepProp)
    (capW ptrW lenW : BitVec 64) (optPq : Option (List (BitVec 8)))
    (hlen : ∀ xs, optPq = some xs → lenW = BitVec.ofNat 64 xs.length) :
    OptVecHeapOwn block capW ptrW optPq ⊢
      PqReadyOwn block
        (if (capW + 1#64 == 0#64) then 0#64 else capW)
        (if (capW + 1#64 != 0#64) then ptrW else 1#64)
        (if (capW + 1#64 == 0#64) then 0#64 else lenW)
        (optPq.getD []) := by
  cases optPq with
  | none =>
    dsimp only [OptVecHeapOwn, Option.getD]
    refine pure_sepConj_elim_left fun h => ?_; subst h
    have h1 : (vecNoneNicheWord + 1#64 == 0#64) = true := by decide
    have h2 : (vecNoneNicheWord + 1#64 != 0#64) = false := by decide
    simp only [h1, h2, ↓reduceIte, Bool.false_eq_true]
    unfold PqReadyOwn
    exact Entails.trans (pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl⟩ Entails.rfl)
      (AtomSep.sepOr_intro_left _ _)
  | some xs =>
    dsimp only [OptVecHeapOwn, Option.getD]
    refine sepExists_elim fun c => pure_sepConj_elim_left fun ⟨hcw, hle, hc63, hnz, hbnd⟩ => ?_
    subst hcw
    have hne : BitVec.ofNat 64 c + 1#64 ≠ 0#64 := by bv_omega
    have h1 : (BitVec.ofNat 64 c + 1#64 == 0#64) = false := beq_eq_false_iff_ne.mpr hne
    have h2 : (BitVec.ofNat 64 c + 1#64 != 0#64) = true := bne_iff_ne.mpr hne
    simp only [h1, h2, ↓reduceIte, Bool.false_eq_true]
    unfold PqReadyOwn
    refine Entails.trans ?_ (AtomSep.sepOr_intro_right _ _)
    refine pure_sepConj_intro_left (hlen xs rfl) ?_
    unfold OptVecHeapOwn; dsimp only
    exact Entails.trans (pure_sepConj_intro_left ⟨rfl, hle, hc63, hnz, hbnd⟩ Entails.rfl)
      (sepExists_intro (fun k =>
        ⌜BitVec.ofNat 64 c = BitVec.ofNat 64 k ∧ xs.length ≤ k ∧ k < 2 ^ 63 ∧
          ptrW ≠ 0#64 ∧ ptrW.toNat + k ≤ 2 ^ 64⌝ ∗
        (if k = 0 then emp else ptsTo ptrW .full xs ∗
          ptsToUninit (ptrW + BitVec.ofNat 64 xs.length) (k - xs.length) ∗ block ptrW k)) c)

theorem pack_pqReady_to_vec (block : BitVec 64 → Nat → SepProp)
    {hdr capW ptrW lenW : BitVec 64} {pqBs : List (BitVec 8)}
    (hhdr : hdr.toNat + 24 ≤ 2 ^ 64) :
    (PqReadyOwn block capW ptrW lenW pqBs ∗
      ptsToU64 hdr .full capW ∗ ptsToU64 (hdr + 8#64) .full ptrW ∗
      ptsToU64 (hdr + 16#64) .full lenW) ⊢
      RustVecU8Own block hdr .full pqBs := by
  unfold PqReadyOwn; rw [AtomSep.sepOr_sepConj_left]
  refine AtomSep.sepOr_elim ?_ ?_
  · simp only [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hc, hp, hl, hnil⟩ => ?_
    subst hc hp hl hnil; exact Entails.trans (by sep_frame) (pack_rustVecU8_empty block hhdr)
  · simp only [sepConj_assoc]; refine pure_sepConj_elim_left fun hl => ?_
    subst hl; exact repack_rustVecU8_from_heapOwn block hhdr

def AddrReadyOwn (block : BitVec 64 → Nat → SepProp)
    (w0 w1 : BitVec 64) (optAddr : Option (List (BitVec 8))) : SepProp :=
  match optAddr with
  | none => ⌜w0 = 0#64⌝ ∗ emp
  | some addrBs => BoxSliceRetOwn block w0 w1 addrBs

theorem addrReadyOwn_none (block : BitVec 64 → Nat → SepProp) (w1 : BitVec 64) :
    emp ⊢ AddrReadyOwn block 0#64 w1 none :=
  pure_sepConj_intro_left rfl Entails.rfl

theorem addrReadyOwn_some (block : BitVec 64 → Nat → SepProp) (w0 w1 : BitVec 64)
    (addrBs : List (BitVec 8)) :
    BoxSliceRetOwn block w0 w1 addrBs ⊢ AddrReadyOwn block w0 w1 (some addrBs) :=
  Entails.rfl

theorem pack_addrReady_to_optBox (block : BitVec 64 → Nat → SepProp)
    {hdr w0 w1 : BitVec 64} {optAddr : Option (List (BitVec 8))}
    (hhdr : hdr.toNat + 16 ≤ 2 ^ 64) :
    (AddrReadyOwn block w0 w1 optAddr ∗
      ptsToU64 hdr .full w0 ∗ ptsToU64 (hdr + 8#64) .full w1) ⊢
      OptBoxSliceOwn block hdr .full optAddr := by
  cases optAddr with
  | none =>
    dsimp only [AddrReadyOwn, OptBoxSliceOwn]; simp only [sepConj_assoc]
    refine pure_sepConj_elim_left fun hw0 => ?_; subst hw0
    refine Entails.trans ?_ (sepExists_intro (fun tl =>
      ⌜hdr.toNat + 16 ≤ 2 ^ 64 ∧ tl.length = 8⌝ ∗ ptsToU64 hdr .full 0#64 ∗ ptsTo (hdr + 8#64) .full tl)
      (leBytes64 w1))
    dsimp only [ptsToU64]; exact pure_sepConj_intro_left ⟨hhdr, rfl⟩ (by sep_frame)
  | some addrBs =>
    dsimp only [AddrReadyOwn, OptBoxSliceOwn]
    exact Entails.trans (by sep_frame) (rustBoxSliceOwn_of_ret hhdr)

theorem boxSliceRetOwn_open (block : BitVec 64 → Nat → SepProp) (p l : BitVec 64)
    (bs : List (BitVec 8)) :
    BoxSliceRetOwn block p l bs ⊢
      ⌜bs.length < 2 ^ 63 ∧ p ≠ 0#64 ∧ p.toNat + bs.length ≤ 2 ^ 64 ∧ l = BitVec.ofNat 64 bs.length⌝ ∗
      (if bs.length = 0 then emp else ptsTo p .full bs ∗ block p bs.length) := Entails.rfl

theorem repack_vec_from_parts (block : BitVec 64 → Nat → SepProp)
    {hdr capW ptrW lenW : BitVec 64} {cap : Nat} {bs : List (BitVec 8)}
    (hhdr : hdr.toNat + 24 ≤ 2 ^ 64)
    (hcapW : capW = BitVec.ofNat 64 cap) (hlenW : lenW = BitVec.ofNat 64 bs.length)
    (hle : bs.length ≤ cap) (hc63 : cap < 2 ^ 63)
    (hnz : ptrW ≠ 0#64) (hbnd : ptrW.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 hdr .full capW ∗ ptsToU64 (hdr + 8#64) .full ptrW ∗ ptsToU64 (hdr + 16#64) .full lenW ∗
      (if cap = 0 then emp else ptsTo ptrW .full bs ∗
        ptsToUninit (ptrW + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block ptrW cap)) ⊢
    RustVecU8Own block hdr .full bs := by
  refine Entails.trans ?_ (repack_rustVecU8_from_heapOwn (capW := capW) (ptrW := ptrW) block hhdr)
  unfold OptVecHeapOwn; dsimp only
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro (fun c =>
    ⌜capW = BitVec.ofNat 64 c ∧ bs.length ≤ c ∧ c < 2 ^ 63 ∧
      ptrW ≠ 0#64 ∧ ptrW.toNat + c ≤ 2 ^ 64⌝ ∗
    (if c = 0 then emp else ptsTo ptrW .full bs ∗
      ptsToUninit (ptrW + BitVec.ofNat 64 bs.length) (c - bs.length) ∗ block ptrW c)) cap))
  rw [hlenW]
  exact Entails.trans (by sep_frame) (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hcapW, hle, hc63, hnz, hbnd⟩ Entails.rfl))

/-! ## 4. 32-Byte PublicKey Split / Overlap / Join & `SignalMessageOwn` Packing -/

theorem pk32_0_6_overlap (addr : BitVec 64) (p0 p1 p2 p3 p4 p5 p6 : BitVec 8) :
    (ptsToU32 addr .full (Arm64.word32OfBytesLE [p0, p1, p2, p3] 0) ∗
     ptsTo (addr + 4#64) .full [p4, p5, p6]) =
    (ptsTo addr .full [p0, p1, p2] ∗
     ptsToU32 (addr + 3#64) .full (Arm64.word32OfBytesLE [p3, p4, p5, p6] 0)) := by
  have w0 : Arm64.leBytes32 (Arm64.word32OfBytesLE [p0, p1, p2, p3] 0) = [p0, p1, p2, p3] :=
    AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [p0, p1, p2, p3]) (off := 0) (by simp)
  have w3 : Arm64.leBytes32 (Arm64.word32OfBytesLE [p3, p4, p5, p6] 0) = [p3, p4, p5, p6] :=
    AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [p3, p4, p5, p6]) (off := 0) (by simp)
  dsimp only [ptsToU32]; rw [w0, w3]
  have h1 := ptsTo_append (addr := addr) (dq := .full) (bs1 := [p0, p1, p2, p3]) (bs2 := [p4, p5, p6]) (by simp)
  have h2 := ptsTo_append (addr := addr) (dq := .full) (bs1 := [p0, p1, p2]) (bs2 := [p3, p4, p5, p6]) (by simp)
  exact h1.symm.trans h2

theorem pk32_split (addr : BitVec 64) (pk : PublicKey)
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15
     p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 : BitVec 8)
    (hpk32 : pk.bytes.toList =
      [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15,
       p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31]) :
    ptsTo addr .full pk.bytes.toList =
      (ptsToU32 addr .full (Arm64.word32OfBytesLE [p0, p1, p2, p3] 0) ∗
       ptsTo (addr + 4#64) .full [p4, p5, p6] ∗
       ptsToU8 (addr + 7#64) .full p7 ∗ ptsToU8 (addr + 8#64) .full p8 ∗
       ptsToU32 (addr + 9#64) .full (Arm64.word32OfBytesLE [p9, p10, p11, p12] 0) ∗
       ptsToU16 (addr + 13#64) .full (Arm64.word16OfBytesLE [p13, p14] 0) ∗
       ptsToU64 (addr + 15#64) .full (Arm64.word64OfBytesLE [p15, p16, p17, p18, p19, p20, p21, p22] 0) ∗
       ptsToU64 (addr + 23#64) .full (Arm64.word64OfBytesLE [p23, p24, p25, p26, p27, p28, p29, p30] 0) ∗
       ptsToU8 (addr + 31#64) .full p31) := by
  rw [hpk32]
  have w0 : Arm64.leBytes32 (Arm64.word32OfBytesLE [p0, p1, p2, p3] 0) = [p0, p1, p2, p3] :=
    AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [p0, p1, p2, p3]) (off := 0) (by simp)
  have w9 : Arm64.leBytes32 (Arm64.word32OfBytesLE [p9, p10, p11, p12] 0) = [p9, p10, p11, p12] :=
    AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [p9, p10, p11, p12]) (off := 0) (by simp)
  have w13 : Arm64.leBytes16 (Arm64.word16OfBytesLE [p13, p14] 0) = [p13, p14] :=
    AtomSep.Pure.leBytes16_word16OfBytesLE (xs := [p13, p14]) (off := 0) (by simp)
  have w15 : Arm64.leBytes64 (Arm64.word64OfBytesLE [p15, p16, p17, p18, p19, p20, p21, p22] 0) =
      [p15, p16, p17, p18, p19, p20, p21, p22] :=
    AtomSep.Pure.leBytes64_word64OfBytesLE (xs := [p15, p16, p17, p18, p19, p20, p21, p22]) (off := 0) (by simp)
  have w23 : Arm64.leBytes64 (Arm64.word64OfBytesLE [p23, p24, p25, p26, p27, p28, p29, p30] 0) =
      [p23, p24, p25, p26, p27, p28, p29, p30] :=
    AtomSep.Pure.leBytes64_word64OfBytesLE (xs := [p23, p24, p25, p26, p27, p28, p29, p30]) (off := 0) (by simp)
  dsimp only [ptsToU8, ptsToU16, ptsToU32, ptsToU64]; rw [w0, w9, w13, w15, w23]
  have hcat : [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15,
      p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31] =
      [p0, p1, p2, p3] ++ [p4, p5, p6] ++ [p7] ++ [p8] ++ [p9, p10, p11, p12] ++ [p13, p14] ++
      [p15, p16, p17, p18, p19, p20, p21, p22] ++ [p23, p24, p25, p26, p27, p28, p29, p30] ++ [p31] := rfl
  rw [hcat]
  repeat (rw [ptsTo_append (by simp)])
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.reduceAdd,
    sepConj_assoc]

theorem pk32_join (addr : BitVec 64) (pk : PublicKey)
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15
     p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 : BitVec 8)
    (hbd : addr.toNat + 32 ≤ 2 ^ 64)
    (hpk32 : pk.bytes.toList =
      [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15,
       p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31]) :
    (ptsTo addr .full [p0, p1, p2] ∗
     ptsToU32 (addr + 3#64) .full (Arm64.word32OfBytesLE [p3, p4, p5, p6] 0) ∗
     ptsToU8 (addr + 7#64) .full p7 ∗ ptsToU8 (addr + 8#64) .full p8 ∗
     ptsToU32 (addr + 9#64) .full (Arm64.word32OfBytesLE [p9, p10, p11, p12] 0) ∗
     ptsToU16 (addr + 13#64) .full (Arm64.word16OfBytesLE [p13, p14] 0) ∗
     ptsToU64 (addr + 15#64) .full (Arm64.word64OfBytesLE [p15, p16, p17, p18, p19, p20, p21, p22] 0) ∗
     ptsToU64 (addr + 23#64) .full (Arm64.word64OfBytesLE [p23, p24, p25, p26, p27, p28, p29, p30] 0) ∗
     ptsToU8 (addr + 31#64) .full p31) ⊢ PublicKeyAt addr .full pk := by
  unfold PublicKeyAt
  refine pure_sepConj_intro_left hbd ?_
  rw [pk32_split addr pk p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15
    p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 hpk32]
  rw [← sepConj_assoc (ptsToU32 addr .full _), pk32_0_6_overlap addr p0 p1 p2 p3 p4 p5 p6,
    sepConj_assoc]
  exact Entails.refl _

theorem pack_signalMessageOwn (block : BitVec 64 → Nat → SepProp)
    {sretPtr pqCap' pqPtr' pqLen' ctBoxPtr ctBoxLen serPtr serLen addrW0 addrW1 : BitVec 64}
    {verByte : BitVec 8} {pk : PublicKey} {cnt prevCnt : BitVec 32}
    {ctBs pqBs bs pad7 : List (BitVec 8)} {addrs : Option (List (BitVec 8))}
    (hsret : sretPtr.toNat + 120 ≤ 2 ^ 64) (hpad7 : pad7.length = 7) :
    (PqReadyOwn block pqCap' pqPtr' pqLen' pqBs ∗
     ptsToU64 sretPtr .full pqCap' ∗ ptsToU64 (sretPtr + 8#64) .full pqPtr' ∗
     ptsToU64 (sretPtr + 0x10#64) .full pqLen' ∗ ptsToU64 (sretPtr + 0x18#64) .full ctBoxPtr ∗
     ptsToU64 (sretPtr + 0x20#64) .full ctBoxLen ∗ ptsToU64 (sretPtr + 0x28#64) .full serPtr ∗
     ptsToU64 (sretPtr + 0x30#64) .full serLen ∗
     BoxSliceRetOwn block ctBoxPtr ctBoxLen ctBs ∗
     BoxSliceRetOwn block serPtr serLen bs ∗
     PublicKeyAt (sretPtr + 0x38#64) .full pk ∗
     AddrReadyOwn block addrW0 addrW1 addrs ∗
     ptsToU64 (sretPtr + 0x58#64) .full addrW0 ∗ ptsToU64 (sretPtr + 0x60#64) .full addrW1 ∗
     ptsToU32 (sretPtr + 0x68#64) .full cnt ∗ ptsToU32 (sretPtr + 0x6c#64) .full prevCnt ∗
     ptsToU8 (sretPtr + 0x70#64) .full (verByte >>> 4) ∗
     ptsTo (sretPtr + 0x71#64) .full pad7) ⊢
    SignalMessageOwn block sretPtr .full
      { messageVersion := verByte >>> 4, senderRatchetKey := pk, counter := cnt,
        previousCounter := prevCnt, ciphertext := ctBs, pqRatchet := pqBs,
        addresses := addrs, serialized := bs } addrs := by
  have hpq_v := pack_pqReady_to_vec block (hdr := sretPtr) (capW := pqCap') (ptrW := pqPtr') (lenW := pqLen') (pqBs := pqBs) (by omega)
  have hct_b := rustBoxSliceOwn_of_ret (block := block) (hdrPtr := sretPtr + 0x18#64) (retPtr := ctBoxPtr) (retLen := ctBoxLen) (bs := ctBs) (add_off_bd (off := 0x18) (by omega))
  have hser_b := rustBoxSliceOwn_of_ret (block := block) (hdrPtr := sretPtr + 0x28#64) (retPtr := serPtr) (retLen := serLen) (bs := bs) (add_off_bd (off := 0x28) (by omega))
  have had_b := pack_addrReady_to_optBox block (hdr := sretPtr + 0x58#64) (w0 := addrW0) (w1 := addrW1) (optAddr := addrs) (add_off_bd (off := 0x58) (by omega))
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpq_v hct_b hser_b had_b
  unfold SignalMessageOwn
  refine Entails.trans ?_ (sepExists_intro (fun pd =>
    ⌜sretPtr.toNat + 120 ≤ 2 ^ 64 ∧ pd.length = 7⌝ ∗
    RustVecU8Own block sretPtr .full pqBs ∗
    RustBoxSliceOwn block (sretPtr + 0x18#64) .full ctBs ∗
    RustBoxSliceOwn block (sretPtr + 0x28#64) .full bs ∗
    PublicKeyAt (sretPtr + 0x38#64) .full pk ∗
    OptBoxSliceOwn block (sretPtr + 0x58#64) .full addrs ∗
    ptsToU32 (sretPtr + 0x68#64) .full cnt ∗
    ptsToU32 (sretPtr + 0x6c#64) .full prevCnt ∗
    ptsToU8 (sretPtr + 0x70#64) .full (verByte >>> 4) ∗
    ptsTo (sretPtr + 0x71#64) .full pd) pad7)
  refine pure_sepConj_intro_left ⟨hsret, hpad7⟩ ?_
  sep_rw [hpq_v, hct_b, hser_b, had_b]; sep_frame

theorem ptsToU32_split_3_1 (addr : BitVec 64) (p0 p1 p2 p3 : BitVec 8) :
    ptsToU32 addr .full (Arm64.word32OfBytesLE [p0, p1, p2, p3] 0) =
      (ptsTo addr .full [p0, p1, p2] ∗ ptsTo (addr + 3#64) .full [p3]) := by
  have w0 : Arm64.leBytes32 (Arm64.word32OfBytesLE [p0, p1, p2, p3] 0) = [p0, p1, p2, p3] :=
    AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [p0, p1, p2, p3]) (off := 0) (by simp)
  dsimp only [ptsToU32]; rw [w0]
  have h := ptsTo_append (addr := addr) (dq := .full) (bs1 := [p0, p1, p2]) (bs2 := [p3]) (by simp)
  simpa only [List.cons_append, List.nil_append, List.length_cons, List.length_nil, Nat.reduceAdd] using h

/-! ## 5. V5 Frame Split, Reclaim, & Overlap Helpers -/

theorem bupd_u {a : BitVec 64} {bs : List (BitVec 8)} {n : Nat} (h : bs.length = n) :
    ptsTo a .full bs ⊢ |==> ptsToUninit a n := by subst h; exact ptsTo_uninit_of_full a bs

theorem bupd_u8 (a : BitVec 64) (v : BitVec 8) : ptsToU8 a .full v ⊢ |==> ptsToUninit a 1 := bupd_u (by simp)
theorem bupd_u16 (a : BitVec 64) (v : BitVec 16) : ptsToU16 a .full v ⊢ |==> ptsToUninit a 2 := bupd_u (by simp)
theorem bupd_u32 (a : BitVec 64) (v : BitVec 32) : ptsToU32 a .full v ⊢ |==> ptsToUninit a 4 := bupd_u (by simp)
theorem bupd_u64 (a v : BitVec 64) : ptsToU64 a .full v ⊢ |==> ptsToUninit a 8 := bupd_u (by simp)

theorem bupd_join_u {A B : SepProp} {a a' : BitVec 64} {m n : Nat}
    (h1 : A ⊢ |==> ptsToUninit a m) (h2 : B ⊢ |==> ptsToUninit a' n)
    (h : m + n ≤ 2 ^ 64 := by decide +kernel) (ha : a' = a + BitVec.ofNat 64 m := by bv_omega) :
    (A ∗ B) ⊢ |==> ptsToUninit a (m + n) := by
  subst ha; exact Entails.trans (bupd_pair_local h1 h2) (bupd_mono (Entails.of_eq (ptsToUninit_add h).symm))

theorem uninit_split2 {a a' : BitVec 64} {m n : Nat}
    (h : m + n ≤ 2 ^ 64 := by decide +kernel) (ha : a' = a + BitVec.ofNat 64 m := by bv_omega) :
    ptsToUninit a (m + n) = (ptsToUninit a m ∗ ptsToUninit a' n) := by
  subst ha; exact ptsToUninit_add h

theorem sm_ab0_reclaim_64_72 (ab0 a64 a72 : BitVec 64) :
    (ptsToUninit ab0 64 ∗ ptsToU64 (ab0 + 64#64) .full a64 ∗ ptsToU64 (ab0 + 72#64) .full a72 ∗
     ptsToUninit (ab0 + 80#64) 240) ⊢ |==> ptsToUninit ab0 320 :=
  Entails.trans (by sep_perm)
    (bupd_join_u (bupd_intro (ptsToUninit ab0 64))
      (bupd_join_u (bupd_u64 (ab0 + 64#64) a64)
        (bupd_join_u (bupd_u64 (ab0 + 72#64) a72) (bupd_intro (ptsToUninit (ab0 + 80#64) 240)))))

theorem elim_cleanup {block : BitVec 64 → Nat → SepProp} (capW ptrW : BitVec 64) {F G : SepProp}
    (h0 : capW = vecNoneNicheWord ∨ capW = 0#64 → F ⊢ G)
    (hpos : ∀ cap : Nat, 1 ≤ cap → cap < 2 ^ 63 → capW = BitVec.ofNat 64 cap →
      ptrW ≠ 0#64 → ptrW.toNat + cap ≤ 2 ^ 64 → (ptsToUninit ptrW cap ∗ block ptrW cap ∗ F) ⊢ G) :
    (CleanupVecOwn block capW ptrW ∗ F) ⊢ G := by
  unfold CleanupVecOwn; rw [sepExists_sepConj_left]
  refine sepExists_elim fun allocCap => ?_; rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hcap => ?_
  rcases hcap with ⟨rfl, hz⟩ | ⟨h1, h63, rfl, hnz, hbd⟩
  · simp only [↓reduceIte]; exact Entails.trans (by sep_perm) (h0 hz)
  · have hne0 : allocCap ≠ 0 := by omega
    simp only [hne0, ↓reduceIte]; exact Entails.trans (by sep_perm) (hpos allocCap h1 h63 rfl hnz hbd)

theorem sm_pk_overlap_bupd (addr : BitVec 64) (p0 p1 p2 p3 : BitVec 8) :
    (ptsToU32 addr .full (Arm64.word32OfBytesLE [p0, p1, p2, p3] 0) ∗ ptsToUninit (addr + 4#64) 3) ⊢
      |==> (ptsTo addr .full [p0, p1, p2] ∗ ptsToUninit (addr + 3#64) 4) := by
  rw [ptsToU32_split_3_1]
  refine Entails.trans (by sep_perm) (Entails.trans
    (bupd_pair_local (bupd_intro (ptsTo addr .full [p0, p1, p2]))
      (bupd_join_u (bupd_u (a := addr + 3#64) (bs := [p3]) (n := 1) rfl)
        (bupd_intro (ptsToUninit (addr + 4#64) 3)))) (bupd_mono (by sep_perm)))

theorem pack_spe_copy2_at (block : BitVec 64 → Nat → SepProp) {ptr : BitVec 64} {pad40 : List (BitVec 8)}
    (hbd : ptr.toNat + 48 ≤ 2 ^ 64) (hp40 : pad40.length = 40) :
    (ptsToU64 ptr .full 0x8000000000000002#64 ∗ ptsTo (ptr + 8#64) .full pad40) ⊢
      SignalProtocolErrorValOwn block ptr .full (.copy 2 pad40) := by
  dsimp only [SignalProtocolErrorValOwn]
  have hcopy : isSpeCopyTag 2 = true := by decide
  have hw : speTagBaseWord + BitVec.ofNat 64 2 = 0x8000000000000002#64 := by decide
  rw [hw]; exact pure_sepConj_intro_left ⟨hbd, hcopy, hp40⟩ Entails.rfl

theorem sret120_split_err0 {sretPtr : BitVec 64} {sretBs : List (BitVec 8)} (hl : sretBs.length = 120) :
    ptsTo sretPtr .full sretBs ⊢
      |==> (ptsToUninit sretPtr 16 ∗ ptsTo (sretPtr + 0x10#64) .full ((sretBs.drop 16).take 40) ∗
        ptsTo (sretPtr + 0x38#64) .full (sretBs.drop 56)) := by
  have hd : sretBs.drop 56 = (sretBs.drop 16).drop 40 := by simp [List.drop_drop]
  have h1 : sretBs = sretBs.take 16 ++ (sretBs.drop 16).take 40 ++ sretBs.drop 56 := by
    rw [hd, List.append_assoc, List.take_append_drop, List.take_append_drop]
  have hlen16 : (sretBs.take 16).length = 16 := by simp [hl]
  have hlen40 : ((sretBs.drop 16).take 40).length = 40 := by simp [hl]
  have hlen56 : (sretBs.drop 56).length = 64 := by simp [hl]
  conv_lhs => rw [h1]
  rw [ptsTo_append (by simp [hlen16, hlen40, hlen56]), ptsTo_append (by simp [hlen16, hlen40])]
  rw [hlen16, List.length_append, hlen16, hlen40]
  refine Entails.trans (bupd_pair_local (bupd_pair_local (bupd_u (a := sretPtr) hlen16) (bupd_intro _)) (bupd_intro _)) (bupd_mono ?_)
  sep_perm

theorem sret120_split_err1 {sretPtr : BitVec 64} {sretBs : List (BitVec 8)} (hl : sretBs.length = 120) :
    ptsTo sretPtr .full sretBs ⊢
      |==> (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 0x10#64) 1 ∗
        ptsTo (sretPtr + 0x11#64) .full ((sretBs.drop 17).take 39) ∗
        ptsTo (sretPtr + 0x38#64) .full (sretBs.drop 56)) := by
  have hd : sretBs.drop 56 = (sretBs.drop 16).drop 40 := by simp [List.drop_drop]
  have h1 : sretBs = sretBs.take 16 ++ (sretBs.drop 16).take 1 ++ (sretBs.drop 17).take 39 ++ sretBs.drop 56 := by
    have ha : (sretBs.drop 16).take 1 ++ (sretBs.drop 17).take 39 = (sretBs.drop 16).take 40 := by
      have : sretBs.drop 17 = (sretBs.drop 16).drop 1 := by simp [List.drop_drop]
      rw [this, show (40 : Nat) = 1 + 39 by omega, List.take_add]
    rw [hd, List.append_assoc, List.append_assoc, ← List.append_assoc ((sretBs.drop 16).take 1), ha,
      List.take_append_drop, List.take_append_drop]
  have hlen16 : (sretBs.take 16).length = 16 := by simp [hl]
  have hlen1 : ((sretBs.drop 16).take 1).length = 1 := by simp [hl]
  have hlen39 : ((sretBs.drop 17).take 39).length = 39 := by simp [hl]
  have hlen56 : (sretBs.drop 56).length = 64 := by simp [hl]
  conv_lhs => rw [h1]
  rw [ptsTo_append (by simp [hlen16, hlen1, hlen39, hlen56]), ptsTo_append (by simp [hlen16, hlen1, hlen39]),
      ptsTo_append (by simp [hlen16, hlen1])]
  rw [List.length_append, List.length_append, List.length_append, hlen16, hlen1, hlen39]
  refine Entails.trans (bupd_pair_local (bupd_pair_local (bupd_pair_local (bupd_u (a := sretPtr) hlen16)
    (bupd_u (a := sretPtr + 0x10#64) hlen1)) (bupd_intro _)) (bupd_intro _)) (bupd_mono ?_)
  sep_perm

theorem sret120_split_err8 {sretPtr : BitVec 64} {sretBs : List (BitVec 8)} (hl : sretBs.length = 120) :
    ptsTo sretPtr .full sretBs ⊢
      |==> (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 8 ∗ ptsToUninit (sretPtr + 0x10#64) 8 ∗
        ptsTo (sretPtr + 0x18#64) .full ((sretBs.drop 24).take 32) ∗
        ptsTo (sretPtr + 0x38#64) .full (sretBs.drop 56)) := by
  have hd : sretBs.drop 56 = (sretBs.drop 24).drop 32 := by simp [List.drop_drop]
  have h1 : sretBs = sretBs.take 24 ++ (sretBs.drop 24).take 32 ++ sretBs.drop 56 := by
    rw [hd, List.append_assoc, List.take_append_drop, List.take_append_drop]
  have hlen24 : (sretBs.take 24).length = 24 := by simp [hl]
  have hlen32 : ((sretBs.drop 24).take 32).length = 32 := by simp [hl]
  have hlen56 : (sretBs.drop 56).length = 64 := by simp [hl]
  conv_lhs => rw [h1]
  rw [ptsTo_append (by simp [hlen24, hlen32, hlen56]), ptsTo_append (by simp [hlen24, hlen32])]
  rw [List.length_append, hlen24, hlen32]
  refine Entails.trans (bupd_pair_local (bupd_pair_local (bupd_u (a := sretPtr) hlen24) (bupd_intro _)) (bupd_intro _)) (bupd_mono ?_)
  rw [ptsToUninit_add (addr := sretPtr) (m := 8) (n := 16) (by decide),
      ptsToUninit_add (addr := sretPtr + 8#64) (m := 8) (n := 8) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

theorem sret120_split_ok {sretPtr : BitVec 64} {sretBs : List (BitVec 8)} (hl : sretBs.length = 120) :
    ptsTo sretPtr .full sretBs ⊢
      |==> (ptsToUninit sretPtr 113 ∗ ptsTo (sretPtr + 0x71#64) .full (sretBs.drop 113)) := by
  have hlen113 : (sretBs.take 113).length = 113 := by simp [hl]
  have hlen7 : (sretBs.drop 113).length = 7 := by simp [hl]
  conv_lhs => rw [← List.take_append_drop 113 sretBs]
  rw [ptsTo_append (by simp [hlen113, hlen7]), hlen113]
  exact bupd_pair_local (bupd_u (a := sretPtr) hlen113) (bupd_intro _)

theorem sret113_split_b114 (s : BitVec 64) :
    ptsToUninit s 113 =
      (ptsToUninit s 8 ∗ ptsToUninit (s + 8#64) 8 ∗ ptsToUninit (s + 0x10#64) 8 ∗
       ptsToUninit (s + 0x18#64) 8 ∗ ptsToUninit (s + 0x20#64) 8 ∗ ptsToUninit (s + 0x28#64) 8 ∗
       ptsToUninit (s + 0x30#64) 8 ∗ ptsToUninit (s + 0x38#64) 4 ∗ ptsToUninit (s + 0x3c#64) 3 ∗
       ptsToUninit (s + 0x3f#64) 1 ∗ ptsToUninit (s + 0x40#64) 1 ∗ ptsToUninit (s + 0x41#64) 4 ∗
       ptsToUninit (s + 0x45#64) 2 ∗ ptsToUninit (s + 0x47#64) 8 ∗ ptsToUninit (s + 0x4f#64) 8 ∗
       ptsToUninit (s + 0x57#64) 1 ∗ ptsToUninit (s + 0x58#64) 8 ∗ ptsToUninit (s + 0x60#64) 8 ∗
       ptsToUninit (s + 0x68#64) 8 ∗ ptsToUninit (s + 0x70#64) 1) := by
  have h : ∀ (p : BitVec 64) (m n : Nat), m + n ≤ 2 ^ 64 →
      ptsToUninit p (m + n) = (ptsToUninit p m ∗ ptsToUninit (p + BitVec.ofNat 64 m) n) :=
    fun _ _ _ h => ptsToUninit_add h
  rw [h s 8 105 (by decide), h _ 8 97 (by decide), h _ 8 89 (by decide), h _ 8 81 (by decide),
      h _ 8 73 (by decide), h _ 8 65 (by decide), h _ 8 57 (by decide), h _ 4 53 (by decide),
      h _ 3 50 (by decide), h _ 1 49 (by decide), h _ 1 48 (by decide), h _ 4 44 (by decide),
      h _ 2 42 (by decide), h _ 8 34 (by decide), h _ 8 26 (by decide), h _ 1 25 (by decide),
      h _ 8 17 (by decide), h _ 8 9 (by decide), h _ 8 1 (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

theorem ab0_split_b7 (a : BitVec 64) :
    ptsToUninit a 320 =
      (ptsToUninit a 128 ∗ ptsToUninit (a + 128#64) 8 ∗ ptsToUninit (a + 136#64) 8 ∗
       ptsToUninit (a + 144#64) 8 ∗ ptsToUninit (a + 152#64) 8 ∗ ptsToUninit (a + 160#64) 16 ∗
       ptsToUninit (a + 176#64) 8 ∗ ptsToUninit (a + 184#64) 16 ∗ ptsToUninit (a + 200#64) 8 ∗
       ptsToUninit (a + 208#64) 16 ∗ ptsToUninit (a + 224#64) 8 ∗ ptsToUninit (a + 232#64) 16 ∗
       ptsToUninit (a + 248#64) 4 ∗ ptsToUninit (a + 252#64) 4 ∗ ptsToUninit (a + 256#64) 4 ∗
       ptsToUninit (a + 260#64) 4 ∗ ptsToUninit (a + 264#64) 56) := by
  have hstep : ∀ (p : BitVec 64) (m n : Nat), m + n ≤ 2 ^ 64 →
      ptsToUninit p (m + n) = (ptsToUninit p m ∗ ptsToUninit (p + BitVec.ofNat 64 m) n) :=
    fun _ _ _ h => ptsToUninit_add h
  rw [hstep a 128 192 (by decide), hstep _ 8 184 (by decide), hstep _ 8 176 (by decide),
      hstep _ 8 168 (by decide), hstep _ 8 160 (by decide), hstep _ 16 144 (by decide),
      hstep _ 8 136 (by decide), hstep _ 16 120 (by decide), hstep _ 8 112 (by decide),
      hstep _ 16 96 (by decide), hstep _ 8 88 (by decide), hstep _ 16 72 (by decide),
      hstep _ 4 68 (by decide), hstep _ 4 64 (by decide), hstep _ 4 60 (by decide),
      hstep _ 4 56 (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

theorem ab0_hdr3_bupd (p w0 w1 w2 : BitVec 64) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) ⊢
      |==> ptsToUninit p 24 :=
  bupd_join_u (bupd_u64 p w0) (bupd_join_u (bupd_u64 (p + 8#64) w1) (bupd_u64 (p + 16#64) w2))

theorem ab0_reclaim_b70_tail (a rkC rkP rkL ctC ctP ctL pqC pqP pqL adC adP adL : BitVec 64)
    (cnt prev : Option (BitVec 32)) :
    (ptsToUninit (a + 80#64) 72 ∗
     ptsToU64 (a + 152#64) .full rkC ∗ ptsToU64 (a + 160#64) .full rkP ∗ ptsToU64 (a + 168#64) .full rkL ∗
     ptsToU64 (a + 176#64) .full ctC ∗ ptsToU64 (a + 184#64) .full ctP ∗ ptsToU64 (a + 192#64) .full ctL ∗
     ptsToU64 (a + 200#64) .full pqC ∗ ptsToU64 (a + 208#64) .full pqP ∗ ptsToU64 (a + 216#64) .full pqL ∗
     ptsToU64 (a + 224#64) .full adC ∗ ptsToU64 (a + 232#64) .full adP ∗ ptsToU64 (a + 240#64) .full adL ∗
     OptU32WordAt (a + 248#64) .full cnt ∗ OptU32WordAt (a + 256#64) .full prev ∗
     ptsToUninit (a + 264#64) 56) ⊢ |==> ptsToUninit (a + 80#64) 240 := by
  refine Entails.trans (by sep_perm)
    (bupd_join_u (bupd_intro (ptsToUninit (a + 80#64) 72))
      (bupd_join_u (ab0_hdr3_bupd (a + 152#64) rkC rkP rkL)
        (bupd_join_u (ab0_hdr3_bupd (a + 176#64) ctC ctP ctL)
          (bupd_join_u (ab0_hdr3_bupd (a + 200#64) pqC pqP pqL)
            (bupd_join_u (ab0_hdr3_bupd (a + 224#64) adC adP adL)
              (bupd_join_u (optU32_to_uninit (a + 248#64) cnt)
                (bupd_join_u (optU32_to_uninit (a + 256#64) prev)
                  (bupd_intro (ptsToUninit (a + 264#64) 56)))))))))

theorem ab0_reclaim_b84_tail (a rkC rkP rkL ctC ctP ctL pqC pqP pqL adC adP adL : BitVec 64)
    (cntT cntV prevT prevV : BitVec 32) :
    (ptsToUninit (a + 80#64) 72 ∗
     ptsToU64 (a + 152#64) .full rkC ∗ ptsToU64 (a + 160#64) .full rkP ∗ ptsToU64 (a + 168#64) .full rkL ∗
     ptsToU64 (a + 176#64) .full ctC ∗ ptsToU64 (a + 184#64) .full ctP ∗ ptsToU64 (a + 192#64) .full ctL ∗
     ptsToU64 (a + 200#64) .full pqC ∗ ptsToU64 (a + 208#64) .full pqP ∗ ptsToU64 (a + 216#64) .full pqL ∗
     ptsToU64 (a + 224#64) .full adC ∗ ptsToU64 (a + 232#64) .full adP ∗ ptsToU64 (a + 240#64) .full adL ∗
     ptsToU32 (a + 248#64) .full cntT ∗ ptsToU32 (a + 252#64) .full cntV ∗
     ptsToU32 (a + 256#64) .full prevT ∗ ptsToU32 (a + 260#64) .full prevV ∗
     ptsToUninit (a + 264#64) 56) ⊢ |==> ptsToUninit (a + 80#64) 240 := by
  refine Entails.trans (by sep_perm)
    (bupd_join_u (bupd_intro (ptsToUninit (a + 80#64) 72))
      (bupd_join_u (ab0_hdr3_bupd (a + 152#64) rkC rkP rkL)
        (bupd_join_u (ab0_hdr3_bupd (a + 176#64) ctC ctP ctL)
          (bupd_join_u (ab0_hdr3_bupd (a + 200#64) pqC pqP pqL)
            (bupd_join_u (ab0_hdr3_bupd (a + 224#64) adC adP adL)
              (bupd_join_u (bupd_join_u (bupd_u32 (a + 248#64) cntT) (bupd_u32 (a + 252#64) cntV))
                (bupd_join_u (bupd_join_u (bupd_u32 (a + 256#64) prevT) (bupd_u32 (a + 260#64) prevV))
                  (bupd_intro (ptsToUninit (a + 264#64) 56)))))))))

theorem ab0_reclaim_b85_head (a w8 w24 w32 w56 : BitVec 64) (w20 w40 w44 w48 : BitVec 32) :
    (ptsToUninit a 8 ∗ ptsToU64 (a + 8#64) .full w8 ∗ ptsToUninit (a + 16#64) 4 ∗
     ptsToU32 (a + 20#64) .full w20 ∗ ptsToU64 (a + 24#64) .full w24 ∗ ptsToU64 (a + 32#64) .full w32 ∗
     ptsToU32 (a + 40#64) .full w40 ∗ ptsToU32 (a + 44#64) .full w44 ∗ ptsToU32 (a + 48#64) .full w48 ∗
     ptsToUninit (a + 52#64) 4 ∗ ptsToU64 (a + 56#64) .full w56) ⊢ |==> ptsToUninit a 64 := by
  refine Entails.trans (by sep_perm)
    (bupd_join_u (bupd_intro (ptsToUninit a 8))
      (bupd_join_u (bupd_u64 (a + 8#64) w8)
        (bupd_join_u (bupd_intro (ptsToUninit (a + 16#64) 4))
          (bupd_join_u (bupd_u32 (a + 20#64) w20)
            (bupd_join_u (bupd_u64 (a + 24#64) w24)
              (bupd_join_u (bupd_u64 (a + 32#64) w32)
                (bupd_join_u (bupd_u32 (a + 40#64) w40)
                  (bupd_join_u (bupd_u32 (a + 44#64) w44)
                    (bupd_join_u (bupd_u32 (a + 48#64) w48)
                      (bupd_join_u (bupd_intro (ptsToUninit (a + 52#64) 4))
                        (bupd_u64 (a + 56#64) w56)))))))))))

theorem ab0_reclaim_b91_head (a w8 w24 w32 w48 w56 : BitVec 64) (w0 w4 w20 w40 w44 : BitVec 32) :
    (ptsToU32 a .full w0 ∗ ptsToU32 (a + 4#64) .full w4 ∗ ptsToU64 (a + 8#64) .full w8 ∗
     ptsToUninit (a + 16#64) 4 ∗ ptsToU32 (a + 20#64) .full w20 ∗
     ptsToU64 (a + 24#64) .full w24 ∗ ptsToU64 (a + 32#64) .full w32 ∗
     ptsToU32 (a + 40#64) .full w40 ∗ ptsToU32 (a + 44#64) .full w44 ∗
     ptsToU64 (a + 48#64) .full w48 ∗ ptsToU64 (a + 56#64) .full w56) ⊢ |==> ptsToUninit a 64 := by
  refine Entails.trans (by sep_perm)
    (bupd_join_u (bupd_u32 a w0)
      (bupd_join_u (bupd_u32 (a + 4#64) w4)
        (bupd_join_u (bupd_u64 (a + 8#64) w8)
          (bupd_join_u (bupd_intro (ptsToUninit (a + 16#64) 4))
            (bupd_join_u (bupd_u32 (a + 20#64) w20)
              (bupd_join_u (bupd_u64 (a + 24#64) w24)
                (bupd_join_u (bupd_u64 (a + 32#64) w32)
                  (bupd_join_u (bupd_u32 (a + 40#64) w40)
                    (bupd_join_u (bupd_u32 (a + 44#64) w44)
                      (bupd_join_u (bupd_u64 (a + 48#64) w48)
                        (bupd_u64 (a + 56#64) w56)))))))))))

theorem ab0_reclaim_b90_pk (a w80 : BitVec 64) (w88 : BitVec 8) (w96 w107 : BitVec 32)
    (w100 : BitVec 16) (p0 p1 p2 : BitVec 8) :
    (ptsToU64 (a + 80#64) .full w80 ∗ ptsToU8 (a + 88#64) .full w88 ∗ ptsToUninit (a + 89#64) 7 ∗
     ptsToU32 (a + 96#64) .full w96 ∗ ptsToU16 (a + 100#64) .full w100 ∗ ptsToUninit (a + 102#64) 2 ∗
     ptsTo (a + 104#64) .full [p0, p1, p2] ∗ ptsToU32 (a + 107#64) .full w107 ∗
     ptsToUninit (a + 111#64) 1) ⊢ |==> ptsToUninit (a + 80#64) 32 := by
  refine Entails.trans (by sep_perm)
    (bupd_join_u (bupd_u64 (a + 80#64) w80)
      (bupd_join_u (bupd_u8 (a + 88#64) w88)
        (bupd_join_u (bupd_intro (ptsToUninit (a + 89#64) 7))
          (bupd_join_u (bupd_u32 (a + 96#64) w96)
            (bupd_join_u (bupd_u16 (a + 100#64) w100)
              (bupd_join_u (bupd_intro (ptsToUninit (a + 102#64) 2))
                (bupd_join_u (bupd_u (a := a + 104#64) (bs := [p0, p1, p2]) (n := 3) rfl)
                  (bupd_join_u (bupd_u32 (a + 107#64) w107)
                    (bupd_intro (ptsToUninit (a + 111#64) 1))))))))))

theorem ab0_split_b85_head (a : BitVec 64) :
    ptsToUninit a 64 =
      (ptsToUninit a 8 ∗ ptsToUninit (a + 8#64) 8 ∗ ptsToUninit (a + 16#64) 4 ∗
       ptsToUninit (a + 20#64) 4 ∗ ptsToUninit (a + 24#64) 8 ∗ ptsToUninit (a + 32#64) 8 ∗
       ptsToUninit (a + 40#64) 4 ∗ ptsToUninit (a + 44#64) 4 ∗ ptsToUninit (a + 48#64) 4 ∗
       ptsToUninit (a + 52#64) 4 ∗ ptsToUninit (a + 56#64) 8) := by
  have hstep : ∀ (p : BitVec 64) (m n : Nat), m + n ≤ 2 ^ 64 →
      ptsToUninit p (m + n) = (ptsToUninit p m ∗ ptsToUninit (p + BitVec.ofNat 64 m) n) :=
    fun _ _ _ h => ptsToUninit_add h
  rw [hstep a 8 56 (by decide), hstep _ 8 48 (by decide), hstep _ 4 44 (by decide),
      hstep _ 4 40 (by decide), hstep _ 8 32 (by decide), hstep _ 8 24 (by decide),
      hstep _ 4 20 (by decide), hstep _ 4 16 (by decide), hstep _ 4 12 (by decide),
      hstep _ 4 8 (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

theorem ab0_split_b90_pk (a : BitVec 64) :
    ptsToUninit (a + 80#64) 32 =
      (ptsToUninit (a + 80#64) 8 ∗ ptsToUninit (a + 88#64) 1 ∗ ptsToUninit (a + 89#64) 7 ∗
       ptsToUninit (a + 96#64) 4 ∗ ptsToUninit (a + 100#64) 2 ∗ ptsToUninit (a + 102#64) 2 ∗
       ptsToUninit (a + 104#64) 4 ∗ ptsToUninit (a + 108#64) 3 ∗ ptsToUninit (a + 111#64) 1) := by
  have hstep : ∀ (p : BitVec 64) (m n : Nat), m + n ≤ 2 ^ 64 →
      ptsToUninit p (m + n) = (ptsToUninit p m ∗ ptsToUninit (p + BitVec.ofNat 64 m) n) :=
    fun _ _ _ h => ptsToUninit_add h
  rw [hstep (a + 80#64) 8 24 (by decide), hstep _ 1 23 (by decide), hstep _ 7 16 (by decide),
      hstep _ 4 12 (by decide), hstep _ 2 10 (by decide), hstep _ 2 8 (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hstep (a + 104#64) 4 4 (by decide), hstep (a + 104#64 + 4#64) 3 1 (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

end LibsignalBinary.Proofs.Protocol.CodecsWireMsg6
