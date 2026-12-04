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
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSessionApi
public import LibsignalBinary.Proofs.SignalSession.Cli.Run.Proofs.PksmTryFrom.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm2b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm2c -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm2d -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm2e -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm2f -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AutoArm64W1S6DeserDefs -- proof-setup: allow-public-import
import GeneratedLean.ProtocolAtoms

/-!
# Key Validation, 8-Tag Dispatch, & `decode_varint_slice` Path (`Protocol.CodecsPksm2g`)

Proves pure varint-key / cursor-advance lemmas, `pksm_key_and_dispatch_at_158` (`+0x158..+0x238`,
key error stubs `+0x30c`/`+0x320`/`+0x32c` -> `+0x338`), and `pksm_varint_slice_at_124`
(`+0x124..+0x154`, err `+0x34c -> +0x474`) for `P028` (`PreKeySignalMessage::try_from`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsPksm2g

open Arm64
open Arm64.Process (ProcessOutcome)
open Classical
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs Reaches
  StackBelow regsOwn ptsTo ptsToU8 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add pure_sepConj_intro_left
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSessionApi (ProtoPreKeySignalMessage)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint decodeKey)
open CryptoVerification.SignalSession.Cli.RunProofs.Pksm (
  mergeProtoField decodeProtoLoop decodeProto
)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolCodecsCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (speTagBaseWord)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProstBufCursorOwn)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b (
  decodeVarint_cons_bit7_false decodeVarintAux_suffix drop_chain suffix_of_drop_k
)
open LibsignalBinary.Proofs.Protocol.CodecsPksm1 (pksmTryFromAtom)
open LibsignalBinary.Proofs.Protocol.CodecsPksm2a (
  PksmFieldsBounded wireType_ofNat_of_lt6 wireType_ofNat_of_ge6
  key_hi32_iff key_and7_toNat
  PksmCalleeSavedArea PksmProtoFieldsOwn PksmLoopRegs
)
open LibsignalBinary.Proofs.Protocol.CodecsPksm2b (
  cursor_chain_ptr reaches_with_regs reaches_forget_any reaches_materialize_any reaches_forget_cursor
)
open LibsignalBinary.Proofs.Protocol.CodecsPksm2c (
  PksmProtoFieldsL pksmProtoFieldsL_to_own pksmLoopRegs_preserved
)
open LibsignalBinary.Proofs.Protocol.CodecsPksm2d (
  PksmTagStep PksmTagPre PksmTagStepInv pksm_from_err_at_338 pksm_skip_field_at_2dc
)
open LibsignalBinary.Proofs.Protocol.CodecsPksm2e (
  pksm_tag1_at_264 pksm_tag5_at_284 pksm_tag6_at_1d4 pksm_tag7_at_2cc
)
open LibsignalBinary.Proofs.Protocol.CodecsPksm2f (
  pksm_tag2_at_194 pksm_tag3_at_2a4 pksm_tag4_at_204 pksm_tag8_at_23c
)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S6DeserDefs (reaches_deser_exit_err_from)

/-! ## 1. Pure Key-Decode, Flag, & Cursor-Advance Helpers -/

theorem lsr3_w32_eq_div8 {key : BitVec 64} (hk : key.toNat < 2 ^ 32) :
    ((key.truncate 32) >>> 3).zeroExtend 64 = BitVec.ofNat 64 (key.toNat / 8) ∧
    ((key.truncate 32) >>> 3) = BitVec.ofNat 32 (key.toNat / 8) ∧
    key.toNat / 8 < 2 ^ 29 := by
  have htr : (key.truncate 32).toNat = key.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hk]
  have h29 : key.toNat / 8 < 2 ^ 29 := by omega
  have h32 : ((key.truncate 32) >>> 3) = BitVec.ofNat 32 (key.toNat / 8) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, htr, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    omega
  refine ⟨?_, h32, h29⟩
  rw [h32]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : key.toNat / 8 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : key.toNat / 8 < 2 ^ 64)]

theorem decodeKey_of_valid {cur rest : List (BitVec 8)} {key : BitVec 64} {wt : WireType}
    (hdv : decodeVarint cur = some (key, rest))
    (hk32 : key.toNat < 2 ^ 32)
    (hwt : WireType.ofNat? (key.toNat % 8) = some wt)
    (htag : 1 ≤ key.toNat / 8) :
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
  unfold decodeKey; rw [hdv]; dsimp only
  simp only [hn1, ↓reduceIte, wireType_ofNat_of_ge6 hge]

theorem decodeKey_none_of_tag0 {cur rest : List (BitVec 8)} {key : BitVec 64} {wt : WireType}
    (hdv : decodeVarint cur = some (key, rest)) (hk32 : key.toNat < 2 ^ 32)
    (hwt : WireType.ofNat? (key.toNat % 8) = some wt) (ht0 : key.toNat / 8 = 0) :
    decodeKey cur = none := by
  have hn1 : ¬ (2 ^ 32 ≤ key.toNat) := by omega
  unfold decodeKey; rw [hdv]; dsimp only; simp only [hn1, ↓reduceIte, hwt, ht0]; rfl

theorem sgt32_of_lt {c tag : Nat} (hc : c < tag) (hc29 : c < 2 ^ 29) (hlt : tag < 2 ^ 29) :
    BitVec.slt (BitVec.ofNat 32 c) (BitVec.ofNat 32 tag) = true := by
  have ht1 : (BitVec.ofNat 32 c).toNat = c := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have ht2 : (BitVec.ofNat 32 tag).toNat = tag := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [BitVec.slt, BitVec.toInt, ht1, ht2, decide_eq_true_eq]
  omega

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
    decide (BitVec.ofNat 64 cur.length < BitVec.ofNat 64 k) = false ∧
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
  refine ⟨by omega, by omega, ?_, ?_, cursor_chain_ptr protoPtr hbs64 hcur_le hs1.1,
    by omega, hdc.1, hdc.2⟩
  · apply decide_eq_false
    rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le]
    · rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega

theorem ptsTo_split_last_byte {curPtr : BitVec 64} {dq : Dfrac} {cur : List (BitVec 8)}
    (hne : cur ≠ []) (hcur64 : cur.length < 2 ^ 64) (_hbnd : curPtr.toNat + cur.length ≤ 2 ^ 64) :
    ptsTo curPtr dq cur =
      (ptsTo curPtr dq cur.dropLast ∗
       ptsToU8 ((curPtr + BitVec.ofNat 64 cur.length) - 1#64) dq (cur.getLast hne)) ∧
    (curPtr + BitVec.ofNat 64 cur.length) + 0xffffffffffffffff#64 =
      (curPtr + BitVec.ofNat 64 cur.length) - 1#64 := by
  have h1 : 1 ≤ cur.length := List.length_pos_of_ne_nil hne
  have hcat : cur = cur.dropLast ++ [cur.getLast hne] := (List.dropLast_append_getLast hne).symm
  have hdl : cur.dropLast.length = cur.length - 1 := List.length_dropLast
  have hm1_lt : cur.length - 1 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ 1) hcur64
  have hp : curPtr + BitVec.ofNat 64 (cur.length - 1) =
      (curPtr + BitVec.ofNat 64 cur.length) - 1#64 := by
    have hsub1 : BitVec.ofNat 64 cur.length - 1#64 = BitVec.ofNat 64 (cur.length - 1) := by
      have htn1 : (BitVec.ofNat 64 cur.length).toNat = cur.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcur64]
      have htn2 : (BitVec.ofNat 64 (cur.length - 1)).toNat = cur.length - 1 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm1_lt]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le]
      · rw [htn1, htn2]; rfl
      · rw [BitVec.le_def, htn1]; exact h1
    rw [← hsub1]; bv_omega
  refine ⟨?_, by bv_omega⟩
  conv => lhs; rw [hcat]
  rw [ptsTo_append (by rw [hdl]; simp; omega), hdl, hp]
  rfl

theorem cursor_unpack (bufPtrPtr slicePtr curPtr : BitVec 64) (cur : List (BitVec 8)) :
    ProstBufCursorOwn bufPtrPtr slicePtr curPtr cur ⊢
      ⌜bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧
        curPtr.toNat + cur.length ≤ 2 ^ 64⌝ ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗
      ptsToU64 slicePtr .full curPtr ∗
      ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 cur.length) := by
  unfold ProstBufCursorOwn; sep_frame

theorem cursor_repack (bufPtrPtr slicePtr curPtr : BitVec 64) (cur : List (BitVec 8))
    (hbp : bufPtrPtr.toNat + 8 ≤ 2 ^ 64) (hsl : slicePtr.toNat + 16 ≤ 2 ^ 64)
    (hcur : curPtr.toNat + cur.length ≤ 2 ^ 64) :
    (ptsToU64 bufPtrPtr .full slicePtr ∗
     ptsToU64 slicePtr .full curPtr ∗
     ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 cur.length)) ⊢
    ProstBufCursorOwn bufPtrPtr slicePtr curPtr cur := by
  unfold ProstBufCursorOwn
  exact pure_sepConj_intro_left ⟨hbp, hsl, hcur⟩ (by sep_frame)

theorem merge_uninit_1a8_72 (spF : BitVec 64) :
    (ptsToUninit (spF + 0x1a8#64) 8 ∗ ptsToUninit (spF + 0x1b0#64) 64) =
      ptsToUninit (spF + 0x1a8#64) 72 := by
  have h := (ptsToUninit_add (addr := spF + 0x1a8#64) (m := 8) (n := 64) (by decide)).symm
  rw [show (spF + 0x1a8#64) + 8#64 = spF + 0x1b0#64 by bv_omega] at h; exact h

private theorem split_uninit_1b0_64 (spF : BitVec 64) :
    ptsToUninit (spF + 0x1b0#64) 64 =
      (ptsToUninit (spF + 0x1b8#64) 8 ∗
        ptsToUninit (spF + 0x1b0#64) 8 ∗ ptsToUninit (spF + 0x1c0#64) 48) := by
  have h1 : ptsToUninit (spF + 0x1b0#64) 64 =
      (ptsToUninit (spF + 0x1b0#64) 8 ∗ ptsToUninit (spF + 0x1b8#64) 56) := by
    rw [ptsToUninit_add (addr := spF + 0x1b0#64) (m := 8) (n := 56) (by decide),
      show (spF + 0x1b0#64) + 8#64 = spF + 0x1b8#64 by bv_omega]
  have h2 : ptsToUninit (spF + 0x1b8#64) 56 =
      (ptsToUninit (spF + 0x1b8#64) 8 ∗ ptsToUninit (spF + 0x1c0#64) 48) := by
    rw [ptsToUninit_add (addr := spF + 0x1b8#64) (m := 8) (n := 48) (by decide),
      show (spF + 0x1b8#64) + 8#64 = spF + 0x1c0#64 by bv_omega]
  rw [h1, h2]; sep_perm

private theorem reaches_with_slot_1b8 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P F : SepProp} (spF : BitVec 64) {post : BitVec 64 → SepProp}
    (hextract : P ⊢ ptsToUninit (spF + 0x1b0#64) 64 ∗ F)
    (hk : ∀ bs8 : List (BitVec 8), bs8.length = 8 →
      Reaches onExit pc (ptsTo (spF + 0x1b8#64) .full bs8 ∗
        ptsToUninit (spF + 0x1b0#64) 8 ∗ ptsToUninit (spF + 0x1c0#64) 48 ∗ F) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hextract ?_
  rw [split_uninit_1b0_64 spF]
  exact reaches_materialize_any (spF + 0x1b8#64) 8 (by sep_frame; exact Entails.rfl)
    fun bs8 hbs8 => Reaches.mono_pre (by sep_frame) (hk bs8 hbs8)

private theorem reaches_forget_slot_1b8 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P F : SepProp} (spF val : BitVec 64) {post : BitVec 64 → SepProp}
    (hextract : P ⊢ ptsTo (spF + 0x1b8#64) .full (leBytes64 val) ∗
      ptsToUninit (spF + 0x1b0#64) 8 ∗ ptsToUninit (spF + 0x1c0#64) 48 ∗ F)
    (hk : Reaches onExit pc (ptsToUninit (spF + 0x1b0#64) 64 ∗ F) post) :
    Reaches onExit pc P post := by
  refine reaches_forget_any (spF + 0x1b8#64) (leBytes64 val) 8 (by simp [leBytes64]) hextract ?_
  refine Reaches.mono_pre ?_ hk
  rw [split_uninit_1b0_64 spF]; sep_frame

theorem reaches_forget_24_to_64 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P F : SepProp} (spF w0 w1 : BitVec 64) (pad8 : List (BitVec 8))
    (hpad8 : pad8.length = 8) {post : BitVec 64 → SepProp}
    (hextract : P ⊢ (ptsToU64 (spF + 0x1b0#64) .full w0 ∗
      ptsToU64 (spF + 0x1b8#64) .full w1 ∗
      ptsTo (spF + 0x1c0#64) .full pad8 ∗
      ptsToUninit (spF + 0x1c8#64) 40) ∗ F)
    (hk : Reaches onExit pc (ptsToUninit (spF + 0x1b0#64) 64 ∗ F) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hextract ?_
  refine reaches_forget_any (spF + 0x1b0#64) (leBytes64 w0) 8 (by simp [leBytes64])
    (by dsimp [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_any (spF + 0x1b8#64) (leBytes64 w1) 8 (by simp [leBytes64])
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_any (spF + 0x1c0#64) pad8 8 hpad8
    (by sep_frame; exact Entails.rfl) ?_
  have h1 : (ptsToUninit (spF + 0x1b0#64) 8 ∗ ptsToUninit (spF + 0x1b8#64) 8) =
      ptsToUninit (spF + 0x1b0#64) 16 := by
    have h := ptsToUninit_add (addr := spF + 0x1b0#64) (m := 8) (n := 8) (by decide)
    rw [show (spF + 0x1b0#64) + 8#64 = spF + 0x1b8#64 by bv_omega] at h; exact h.symm
  have h2 : (ptsToUninit (spF + 0x1b0#64) 16 ∗ ptsToUninit (spF + 0x1c0#64) 8) =
      ptsToUninit (spF + 0x1b0#64) 24 := by
    have h := ptsToUninit_add (addr := spF + 0x1b0#64) (m := 16) (n := 8) (by decide)
    rw [show (spF + 0x1b0#64) + 16#64 = spF + 0x1c0#64 by bv_omega] at h; exact h.symm
  have h3 : (ptsToUninit (spF + 0x1b0#64) 24 ∗ ptsToUninit (spF + 0x1c8#64) 40) =
      ptsToUninit (spF + 0x1b0#64) 64 := by
    have h := ptsToUninit_add (addr := spF + 0x1b0#64) (m := 24) (n := 40) (by decide)
    rw [show (spF + 0x1b0#64) + 24#64 = spF + 0x1c8#64 by bv_omega] at h; exact h.symm
  refine Reaches.mono_pre ?_ hk
  rw [← h3, ← h2, ← h1]; sep_frame

/-! ## 2. Key Validation & 8-Tag Dispatch (`+0x158..+0x238`, err `+0x30c..+0x334` -> `+0x338`) -/

theorem pksm_key_and_dispatch_at_158 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (st : PksmTagStep ctx m) (r : MachineRegs) (key : BitVec 64) (b0 : BitVec 8)
    (curTail rest : List (BitVec 8)) (pCur : ProtoPreKeySignalMessage) (s : st.L.ops.State)
    (hcurLen : st.curLen = (b0 :: curTail).length)
    (hdv : decodeVarint (b0 :: curTail) = some (key, rest))
    (hrest_lt : rest.length < (b0 :: curTail).length)
    (hrest_le : rest.length ≤ st.protoBs.length)
    (hrest_drop : rest = st.protoBs.drop (st.protoBs.length - rest.length))
    (hp_bnd : PksmFieldsBounded st.bsLen pCur)
    (hdec_eq : decodeProtoLoop (b0 :: curTail).length pCur (b0 :: curTail) = decodeProto st.protoBs)
    (hs_inv : st.L.ops.Inv s (b0 :: curTail).length)
    (hs : PksmLoopRegs st.rb0 r st.spF st.sretPtr st.slicePtr st.bsLen st.verByte)
    (hx24 : r.x24 = key) :
    Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0x158#64)
      (PksmTagPre st r pCur s rest) st.finalPost := by
  have hcode : ctx ⊢ CodeAtomLoaded pksmTryFromAtom pl :=
    Entails.trans st.hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx22_r := hs.2.2.2.2.2.1
  have hr_eq : r =
      { r with x24 := key, x29 := st.spF + 0x200#64, x22 := st.spF + 0x128#64, sp := st.spF } := by
    cases r; dsimp at hx24 hx29_r hx22_r hsp_r; subst hx24 hx29_r hx22_r hsp_r; rfl
  unfold PksmTagPre
  refine Reaches.mono_pre
    (show _ ⊢ ctx ∗
      regsOwn { r with x24 := key, x29 := st.spF + 0x200#64, x22 := st.spF + 0x128#64, sp := st.spF } ∗
      StackBelow st.spF st.subStack ∗ PksmCalleeSavedArea st.spF st.rb0 ∗ ptsToUninit st.spF 280 ∗
      PksmProtoFieldsL st.L st.spF s pCur ∗ ptsToUninit (st.spF + 0x1b0#64) 64 ∗
      ptsToUninit (st.spF + 0x1f8#64) 8 ∗
      ProstBufCursorOwn (st.spF + 0x1a8#64) (st.spF + 0x118#64)
        (st.protoPtr + BitVec.ofNat 64 (st.protoBs.length - rest.length)) rest ∗
      ptsTo st.protoPtr st.dqSlice st.protoBs ∗ st.L.ops.LoopHeap s ∗ st.Frame by
      sep_rw [Entails.of_eq (congrArg regsOwn hr_eq)]; sep_frame) ?_
  sym_steps
  sym_branch hbr1
  · change (key >>> 32 != 0#64) = true at hbr1
    have hge32 : 2 ^ 32 ≤ key.toNat := by
      by_contra hlt
      have heq0 := (key_hi32_iff key).mpr (Nat.lt_of_not_le hlt)
      rw [beq_iff_eq] at heq0; simp [heq0] at hbr1
    have hdec_none : decodeProto st.protoBs = none := by
      dsimp only [List.length_cons, decodeProtoLoop] at hdec_eq
      rw [decodeKey_none_of_ge32 hdv hge32] at hdec_eq; exact hdec_eq.symm
    refine reaches_forget_cursor (st.spF + 0x1a8#64) (st.spF + 0x118#64) _ rest
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_with_slot_1b8 st.spF (by sep_frame; exact Entails.rfl) fun bs8 _ => ?_
    refine reaches_deser_exit_err_from st.L (by simp) hs_inv (by sep_frame; exact Entails.rfl)
      fun pa sa hpa72 hsa72 hpa_out hsa_out => ?_
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗ regsOwn _ ∗ StackBelow st.spF st.subStack ∗
        ptsTo (st.spF + 0x1b8#64) .full bs8 ∗
        ptsToUninit (st.spF + 0x1b0#64) 8 ∗ ptsToUninit (st.spF + 0x1c0#64) 48 ∗
        ptsToUninit (st.spF + 0x1a8#64) 8 ∗ ptsToUninit (st.spF + 0x118#64) 16 ∗
        PksmCalleeSavedArea st.spF st.rb0 ∗ ptsToUninit st.spF 280 ∗
        PksmProtoFieldsOwn m.Block st.spF pCur ∗ ptsToUninit (st.spF + 0x1f8#64) 8 ∗
        ptsTo st.protoPtr st.dqSlice st.protoBs ∗ m.Heap pa sa ∗ st.Frame by
        sep_rw [pksmProtoFieldsL_to_own st.L st.spF s pCur]; sep_frame) ?_
    sym_steps to 0x338
    refine reaches_with_regs fun rErr hrErr => ?_
    refine reaches_forget_slot_1b8 st.spF key (by sep_frame; exact Entails.rfl) ?_
    have hs_err : PksmLoopRegs st.rb0 rErr st.spF st.sretPtr st.slicePtr st.bsLen st.verByte :=
      pksmLoopRegs_preserved hs
        (by rw [hrErr]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    exact Reaches.mono_pre (by sep_rw [Entails.of_eq (merge_uninit_1a8_72 st.spF)]; sep_frame)
      (pksm_from_err_at_338 st rErr (speTagBaseWord + 4#64) 4 pa sa pCur (by decide) rfl hdec_none
        hpa72 hsa72 hpa_out hsa_out hs_err (by rw [hrErr]; rfl))
  · change (key >>> 32 != 0#64) = false at hbr1
    rw [bne_eq_false_iff_eq] at hbr1
    have hk32 : key.toNat < 2 ^ 32 := (key_hi32_iff key).mp (beq_iff_eq.mpr hbr1)
    sym_steps
    sym_branch hbr2
    · have hge6 : 6 ≤ key.toNat % 8 := by
        simp only [decide_eq_true_eq, BitVec.le_def,
          key_and7_toNat, show (6#64 : BitVec 64).toNat = 6 from rfl] at hbr2
        exact hbr2
      have hdec_none : decodeProto st.protoBs = none := by
        dsimp only [List.length_cons, decodeProtoLoop] at hdec_eq
        rw [decodeKey_none_of_wt_ge6 hdv hk32 hge6] at hdec_eq; exact hdec_eq.symm
      refine reaches_forget_cursor (st.spF + 0x1a8#64) (st.spF + 0x118#64) _ rest
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_with_slot_1b8 st.spF (by sep_frame; exact Entails.rfl) fun bs8 _ => ?_
      refine reaches_deser_exit_err_from st.L (by simp) hs_inv (by sep_frame; exact Entails.rfl)
        fun pa sa hpa72 hsa72 hpa_out hsa_out => ?_
      refine Reaches.mono_pre
        (show _ ⊢ ctx ∗ regsOwn _ ∗ StackBelow st.spF st.subStack ∗
          ptsTo (st.spF + 0x1b8#64) .full bs8 ∗
          ptsToUninit (st.spF + 0x1b0#64) 8 ∗ ptsToUninit (st.spF + 0x1c0#64) 48 ∗
          ptsToUninit (st.spF + 0x1a8#64) 8 ∗ ptsToUninit (st.spF + 0x118#64) 16 ∗
          PksmCalleeSavedArea st.spF st.rb0 ∗ ptsToUninit st.spF 280 ∗
          PksmProtoFieldsOwn m.Block st.spF pCur ∗ ptsToUninit (st.spF + 0x1f8#64) 8 ∗
          ptsTo st.protoPtr st.dqSlice st.protoBs ∗ m.Heap pa sa ∗ st.Frame by
          sep_rw [pksmProtoFieldsL_to_own st.L st.spF s pCur]; sep_frame) ?_
      sym_steps to 0x338
      refine reaches_with_regs fun rErr hrErr => ?_
      refine reaches_forget_slot_1b8 st.spF (key &&& 7#64) (by sep_frame; exact Entails.rfl) ?_
      have hs_err : PksmLoopRegs st.rb0 rErr st.spF st.sretPtr st.slicePtr st.bsLen st.verByte :=
        pksmLoopRegs_preserved hs
          (by rw [hrErr]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      exact Reaches.mono_pre (by sep_rw [Entails.of_eq (merge_uninit_1a8_72 st.spF)]; sep_frame)
        (pksm_from_err_at_338 st rErr (speTagBaseWord + 3#64) 3 pa sa pCur (by decide) rfl hdec_none
          hpa72 hsa72 hpa_out hsa_out hs_err (by rw [hrErr]; rfl))
    · have hlt6 : key.toNat % 8 < 6 := by
        simp only [decide_eq_false_iff_not, BitVec.le_def,
          key_and7_toNat, show (6#64 : BitVec 64).toNat = 6 from rfl] at hbr2
        omega
      obtain ⟨wt, hwt_of, hwt_nat⟩ := wireType_ofNat_of_lt6 hlt6
      have hx0_wt : (key &&& 7#64).truncate 8 = BitVec.ofNat 8 wt.toNat := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, key_and7_toNat, ← hwt_nat, BitVec.toNat_ofNat]
      obtain ⟨htag_x1, htag_w1, htag29⟩ := lsr3_w32_eq_div8 hk32
      have hw1_ubfm : BitVec.truncate 32 (BitVec.zeroExtend 64
          (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 key) >>> 3))) =
          BitVec.truncate 32 key >>> 3 := by bv_omega
      have hx1_ubfm : BitVec.zeroExtend 64 (BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32 key) >>> 3)))) =
          BitVec.zeroExtend 64 (BitVec.truncate 32 key >>> 3) := by bv_omega
      sym_steps
      sym_branch hbr3
      · change (BitVec.truncate 32 (BitVec.zeroExtend 64
          (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 key) >>> 3))) == 0#32) =
          true at hbr3
        have htag0 : key.toNat / 8 = 0 := by
          rw [hw1_ubfm, htag_w1, beq_iff_eq] at hbr3
          have ht := congrArg BitVec.toNat hbr3
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : key.toNat / 8 < 2 ^ 32)] at ht
          exact ht
        have hdec_none : decodeProto st.protoBs = none := by
          dsimp only [List.length_cons, decodeProtoLoop] at hdec_eq
          rw [decodeKey_none_of_tag0 hdv hk32 hwt_of htag0] at hdec_eq; exact hdec_eq.symm
        refine reaches_forget_cursor (st.spF + 0x1a8#64) (st.spF + 0x118#64) _ rest
          (by sep_frame; exact Entails.rfl) ?_
        refine reaches_deser_exit_err_from st.L (by simp) hs_inv (by sep_frame; exact Entails.rfl)
          fun pa sa hpa72 hsa72 hpa_out hsa_out => ?_
        refine Reaches.mono_pre
          (show _ ⊢ ctx ∗ regsOwn _ ∗ StackBelow st.spF st.subStack ∗
            PksmCalleeSavedArea st.spF st.rb0 ∗ ptsToUninit st.spF 280 ∗
            ptsToUninit (st.spF + 0x118#64) 16 ∗ PksmProtoFieldsOwn m.Block st.spF pCur ∗
            ptsToUninit (st.spF + 0x1a8#64) 72 ∗ ptsToUninit (st.spF + 0x1f8#64) 8 ∗
            ptsTo st.protoPtr st.dqSlice st.protoBs ∗ m.Heap pa sa ∗ st.Frame by
            sep_rw [pksmProtoFieldsL_to_own st.L st.spF s pCur]
            sep_rw [Entails.of_eq (merge_uninit_1a8_72 st.spF)]; sep_frame) ?_
        sym_steps to 0x338
        refine reaches_with_regs fun rErr hrErr => ?_
        have hs_err : PksmLoopRegs st.rb0 rErr st.spF st.sretPtr st.slicePtr st.bsLen st.verByte :=
          pksmLoopRegs_preserved hs
            (by rw [hrErr]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        exact Reaches.mono_pre (by sep_frame)
          (pksm_from_err_at_338 st rErr (speTagBaseWord + 5#64) 5 pa sa pCur (by decide) rfl hdec_none
            hpa72 hsa72 hpa_out hsa_out hs_err (by rw [hrErr]; rfl))
      · change (BitVec.truncate 32 (BitVec.zeroExtend 64
          (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 key) >>> 3))) == 0#32) =
          false at hbr3
        have htag_pos : 1 ≤ key.toNat / 8 := by
          rw [hw1_ubfm, htag_w1, beq_eq_false_iff_ne] at hbr3
          by_contra h0; exact hbr3 (by rw [show key.toNat / 8 = 0 by omega])
        have hdk_ok := decodeKey_of_valid hdv hk32 hwt_of htag_pos
        let tag := key.toNat / 8
        have hmf_eq : (match mergeProtoField pCur tag wt rest with
                       | none => none
                       | some (p', nb) => decodeProtoLoop (st.curLen - 1) p' nb) =
            decodeProto st.protoBs := by
          rw [hcurLen]; dsimp only [List.length_cons, decodeProtoLoop] at hdec_eq
          rw [hdk_ok] at hdec_eq; exact hdec_eq
        refine reaches_with_regs fun rDisp hrDisp => ?_
        have hx1_disp : rDisp.x1 = BitVec.ofNat 64 tag := by
          rw [hrDisp]; dsimp only
          change BitVec.zeroExtend 64 (BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32
              (BitVec.zeroExtend 64 (BitVec.truncate 32 key) >>> 3)))) = BitVec.ofNat 64 tag
          rw [hx1_ubfm]; exact htag_x1
        have hx0_disp : rDisp.x0.truncate 8 = BitVec.ofNat 8 wt.toNat := by
          rw [hrDisp]; exact hx0_wt
        have hs_disp : PksmLoopRegs st.rb0 rDisp st.spF st.sretPtr st.slicePtr st.bsLen st.verByte :=
          pksmLoopRegs_preserved hs
            (by rw [hrDisp]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        have hd_eq : rDisp =
            { rDisp with x1 := BitVec.ofNat 64 tag, x29 := st.spF + 0x200#64, x22 := st.spF + 0x128#64, sp := st.spF } := by
          have p1 := hs_disp.1; have p2 := hs_disp.2.1; have p3 := hs_disp.2.2.2.2.2.1
          cases rDisp; dsimp at hx1_disp p1 p2 p3; subst hx1_disp p1 p2 p3; rfl
        sep_rw [Entails.of_eq (congrArg regsOwn hd_eq)]
        have mkInv : ∀ (t : Nat) (rT : MachineRegs),
            t = tag →
            (rT.sp = st.spF ∧ rT.x29 = st.spF + 0x200#64 ∧ rT.x19 = rDisp.x19 ∧ rT.x20 = rDisp.x20 ∧
              rT.x21 = rDisp.x21 ∧ rT.x22 = st.spF + 0x128#64 ∧ rT.x23 = rDisp.x23 ∧ rT.x27 = rDisp.x27 ∧
              rT.simd.v8 = rDisp.simd.v8 ∧ rT.simd.v9 = rDisp.simd.v9 ∧ rT.simd.v10 = rDisp.simd.v10 ∧
              rT.simd.v11 = rDisp.simd.v11 ∧ rT.simd.v12 = rDisp.simd.v12 ∧ rT.simd.v13 = rDisp.simd.v13 ∧
              rT.simd.v14 = rDisp.simd.v14 ∧ rT.simd.v15 = rDisp.simd.v15) →
            rT.x0.truncate 8 = BitVec.ofNat 8 wt.toNat →
            PksmTagStepInv st rT t wt pCur s rest := by
          intro t rT ht hreg hx0T; subst ht
          exact ⟨hcurLen ▸ hrest_lt, hrest_le, hrest_drop, hp_bnd, hmf_eq,
            hcurLen ▸ hs_inv, pksmLoopRegs_preserved hs_disp hreg, hx0T⟩
        obtain ht1 | ht2 | ht3 | ht4 | ht5 | ht6 | ht7 | ht8 | htag9 :
            tag = 1 ∨ tag = 2 ∨ tag = 3 ∨ tag = 4 ∨ tag = 5 ∨ tag = 6 ∨ tag = 7 ∨ tag = 8 ∨ 9 ≤ tag := by omega
        · rw [ht1]; sym_steps to 0x264
          refine reaches_with_regs fun rT hrT => Reaches.mono_pre (by unfold PksmTagPre; sep_frame)
            (pksm_tag1_at_264 st rT wt pCur s rest
              (mkInv 1 rT ht1.symm (by rw [hrT]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
                (by rw [hrT]; exact hx0_disp)))
        · rw [ht2]; sym_steps to 0x194
          refine reaches_with_regs fun rT hrT => Reaches.mono_pre (by unfold PksmTagPre; sep_frame)
            (pksm_tag2_at_194 st rT wt pCur s rest
              (mkInv 2 rT ht2.symm (by rw [hrT]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
                (by rw [hrT]; exact hx0_disp)))
        · rw [ht3]; sym_steps to 0x2a4
          refine reaches_with_regs fun rT hrT => Reaches.mono_pre (by unfold PksmTagPre; sep_frame)
            (pksm_tag3_at_2a4 st rT wt pCur s rest
              (mkInv 3 rT ht3.symm (by rw [hrT]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
                (by rw [hrT]; exact hx0_disp)))
        · rw [ht4]; sym_steps to 0x204
          refine reaches_with_regs fun rT hrT => Reaches.mono_pre (by unfold PksmTagPre; sep_frame)
            (pksm_tag4_at_204 st rT wt pCur s rest
              (mkInv 4 rT ht4.symm (by rw [hrT]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
                (by rw [hrT]; exact hx0_disp)))
        · rw [ht5]; sym_steps to 0x284
          refine reaches_with_regs fun rT hrT => Reaches.mono_pre (by unfold PksmTagPre; sep_frame)
            (pksm_tag5_at_284 st rT wt pCur s rest
              (mkInv 5 rT ht5.symm (by rw [hrT]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
                (by rw [hrT]; exact hx0_disp)))
        · rw [ht6]; sym_steps to 0x1d4
          refine reaches_with_regs fun rT hrT => Reaches.mono_pre (by unfold PksmTagPre; sep_frame)
            (pksm_tag6_at_1d4 st rT wt pCur s rest
              (mkInv 6 rT ht6.symm (by rw [hrT]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
                (by rw [hrT]; exact hx0_disp)))
        · rw [ht7]; sym_steps to 0x2cc
          refine reaches_with_regs fun rT hrT => Reaches.mono_pre (by unfold PksmTagPre; sep_frame)
            (pksm_tag7_at_2cc st rT wt pCur s rest
              (mkInv 7 rT ht7.symm (by rw [hrT]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
                (by rw [hrT]; exact hx0_disp)))
        · rw [ht8]; sym_steps to 0x23c
          refine reaches_with_regs fun rT hrT => Reaches.mono_pre (by unfold PksmTagPre; sep_frame)
            (pksm_tag8_at_23c st rT wt pCur s rest
              (mkInv 8 rT ht8.symm (by rw [hrT]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
                (by rw [hrT]; exact hx0_disp)))
        · have htr32 : (BitVec.ofNat 64 tag).truncate 32 = BitVec.ofNat 32 tag := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : tag < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : tag < 2 ^ 32)]
          have hne_tag : ∀ k : Nat, k < 9 → (BitVec.ofNat 32 tag == BitVec.ofNat 32 k) = false := by
            intro k hk; rw [beq_eq_false_iff_ne]; intro heq
            have ht := congrArg BitVec.toNat heq
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : tag < 2 ^ 32),
              Nat.mod_eq_of_lt (by omega : k < 2 ^ 32)] at ht
            omega
          sym_steps; sym_branch hgt4
          · sym_steps; sym_branch hgt6
            · sym_steps; sym_branch heq7
              · exfalso
                rw [htr32, show BitVec.truncate 32 7#64 = 7#32 from rfl,
                  hne_tag 7 (by decide)] at heq7
                cases heq7
              · sym_steps; sym_branch hne8
                · refine reaches_with_regs fun rT hrT => Reaches.mono_pre (by unfold PksmTagPre; sep_frame)
                    (pksm_skip_field_at_2dc st rT tag wt pCur s rest htag29 htag9
                      (by rw [hrT]; exact htr32)
                      (mkInv tag rT rfl (by rw [hrT]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
                        (by rw [hrT]; exact hx0_disp)))
                · exfalso
                  rw [htr32, show BitVec.truncate 32 8#64 = 8#32 from rfl,
                    bne_eq_false_iff_eq] at hne8
                  have hf := hne_tag 8 (by decide)
                  rw [beq_iff_eq.mpr hne8] at hf; cases hf
            · exfalso
              rw [htr32, show BitVec.truncate 32 6#64 = 6#32 from rfl,
                sgt32_of_lt (c := 6) (by omega) (by decide) htag29] at hgt6
              cases hgt6
          · exfalso
            rw [htr32, show BitVec.truncate 32 4#64 = 4#32 from rfl,
              sgt32_of_lt (c := 4) (by omega) (by decide) htag29] at hgt4
            cases hgt4

end LibsignalBinary.Proofs.Protocol.CodecsPksm2g
