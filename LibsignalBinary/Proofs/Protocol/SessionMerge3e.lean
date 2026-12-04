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
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
public import LibsignalBinary.Proofs.Protocol.SessionMerge1a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionMerge1
public import LibsignalBinary.Proofs.Protocol.SessionMerge2a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionMerge2b
import LibsignalBinary.Proofs.Protocol.SessionMerge2
import LibsignalBinary.Proofs.Protocol.SessionMerge3b
import LibsignalBinary.Proofs.Protocol.SessionMerge3d
public import LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import

/-!
# `P031` (`Chain::merge`) Sub-Slice Helpers & Unified `MessageKey` Key Varint (`Protocol.SessionMerge3e`)

Proves `ptsTo_sub_cons_u8`, `ptsTo_sub_last_u8`, `pack_empty_vec_u8`, `ptsTo_pair64_split`,
shared stack/err helpers, and unified `mk_loop_key_varint_at_310` for
[LibsignalBinary](../../../README.md)
Phase 2.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionMerge3e

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  MachineRegs SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU8 ptsToU64 ptsToUninit regsOwn Reaches
  ptsTo_append sepExists_intro pure_sepConj_intro_left
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint decodeKey)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  speTagBaseWord RustVecU8Own ProtoMessageKeyData ProtoMessageKeyOwn ProtoChainData
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (SliceRefOwn)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProstBufCursorOwn ProstDecodeErr0Own)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (
  PROTO_LEN_CAP decodeSubmessageLoop mergeMessageKeyField varintErrPhys varintErrSlots
)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (
  decodeVarint_fast1 prostDecodeErrLe_of_err0
)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (
  chainMergeAtom reaches_forget_any uninit_split
  ptsTo_cons_u8 ptsTo_last_u8
  decodeKey_none_of_hi32 decodeKey_none_of_wt_ge6
  decodeKey_none_of_tag0 decodeKey_some_of_valid
  ChainSavedRegs ChainSavedArea chain_sub256_bound
)
open LibsignalBinary.Proofs.Protocol.SessionMerge2b (
  chain_sp0_aligned chainSavedRegs_upd chainSavedRegs_of_call
)
open LibsignalBinary.Proofs.Protocol.SessionMerge2 (
  chain_err_mk_drop_at_73c chain_err_mk_word_at_72c
)
open LibsignalBinary.Proofs.Protocol.SessionMerge3b (
  proto_cap_lt64 sub_ptr_bound reaches_forget_sliceRef
)
open LibsignalBinary.Proofs.Protocol.SessionMerge3d (
  fast1_cursor_advance slice_varint_cursor_advance chain_mk_field_at_388
)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs (
  genLoopCost ChainCapMode ProtoChainModeOwn protoChainModeOwn_to_own
  uSubDecodeVarintSliceSpec_frameX16 uSubDecodeVarintSliceSpec_frameX30
  uSubDecodeVarintSlowSpec_frameX16 uSubDecodeVarintSlowSpec_frameX30
  ProtoMergeEnv ChainMergeUnifiedPost
  reaches_chain_err_from_heap reaches_chain_err_from_tier0
)

attribute [local simp]
  uSubDecodeVarintSliceSpec_frameX16 uSubDecodeVarintSliceSpec_frameX30
  uSubDecodeVarintSlowSpec_frameX16 uSubDecodeVarintSlowSpec_frameX30

private theorem ubfm_self : (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.UBFM) = true := rfl
private theorem ubfm_self_and :
    (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.UBFM && decide True) = true := rfl
attribute [local simp] ubfm_self ubfm_self_and

theorem signExtend64_lsb63_eq (b : BitVec 8) :
    (b.signExtend 64).getLsbD 63 = b[7] := by revert b; decide

/-! ## 1. Reusable Sub-Slice Byte-Peek, Split & Empty-`Vec` Helpers -/

theorem ptsTo_split_at_drop {dataPtr : BitVec 64} {dq : Dfrac} {bs cur : List (BitVec 8)}
    (hbnd : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hcur_le : cur.length ≤ bs.length) (hdrop : cur = bs.drop (bs.length - cur.length)) :
    ptsTo dataPtr dq bs =
      (ptsTo dataPtr dq (bs.take (bs.length - cur.length)) ∗
       ptsTo (dataPtr + BitVec.ofNat 64 (bs.length - cur.length)) dq cur) := by
  have htd := (List.take_append_drop (bs.length - cur.length) bs).symm; rw [← hdrop] at htd
  have htl : (bs.take (bs.length - cur.length)).length = bs.length - cur.length :=
    List.length_take_of_le (Nat.sub_le _ _)
  have h := ptsTo_append (addr := dataPtr) (dq := dq)
    (bs1 := bs.take (bs.length - cur.length)) (bs2 := cur) (by rw [htl]; omega)
  rwa [← htd, htl] at h

theorem reaches_forget_cursor {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P F : SepProp} (bufPtrPtr slicePtr dPtr : BitVec 64) (cur : List (BitVec 8))
    {post : BitVec 64 → SepProp}
    (hextract : P ⊢ ProstBufCursorOwn bufPtrPtr slicePtr dPtr cur ∗ F)
    (hk : Reaches onExit pc (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ F) post) :
    Reaches onExit pc P post := by
  have hent : ProstBufCursorOwn bufPtrPtr slicePtr dPtr cur ⊢
      SliceRefOwn slicePtr dPtr cur.length ∗ ptsToU64 bufPtrPtr .full slicePtr := by
    unfold ProstBufCursorOwn SliceRefOwn; exact Carbon.pure_sepConj_elim_left fun _ => by sep_frame
  refine Reaches.mono_pre (Entails.trans hextract (Carbon.sepConj_mono_left F hent))
    (reaches_forget_sliceRef slicePtr dPtr cur.length (by sep_frame; exact Entails.rfl)
      (Reaches.mono_pre (by sep_frame) hk))

theorem ptsTo_sub_cons_u8 {dataPtr : BitVec 64} {dq : Dfrac} {bs rest : List (BitVec 8)}
    {b0 : BitVec 8} (hbs_cap : bs.length ≤ PROTO_LEN_CAP)
    (hbnd : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hcur_le : (b0 :: rest).length ≤ bs.length)
    (hdrop : b0 :: rest = bs.drop (bs.length - (b0 :: rest).length)) :
    let curPtr := dataPtr + BitVec.ofNat 64 (bs.length - (b0 :: rest).length)
    ptsTo dataPtr dq bs =
      (ptsTo dataPtr dq (bs.take (bs.length - (b0 :: rest).length)) ∗
       ptsToU8 curPtr dq b0 ∗ ptsTo (curPtr + 1#64) dq rest) := by
  have hcur_bd := sub_ptr_bound (proto_cap_lt64 hbs_cap) hbnd hcur_le
  dsimp only; rw [ptsTo_split_at_drop hbnd hcur_le hdrop, ptsTo_cons_u8 hcur_bd]

theorem ptsTo_sub_last_u8 {dataPtr : BitVec 64} {dq : Dfrac} {bs cur : List (BitVec 8)}
    (hne : cur ≠ []) (hbs_cap : bs.length ≤ PROTO_LEN_CAP)
    (hbnd : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hcur_le : cur.length ≤ bs.length)
    (hdrop : cur = bs.drop (bs.length - cur.length)) :
    let curPtr := dataPtr + BitVec.ofNat 64 (bs.length - cur.length)
    ptsTo dataPtr dq bs =
      (ptsTo dataPtr dq (bs.take (bs.length - cur.length)) ∗
       ptsTo curPtr dq (cur.take (cur.length - 1)) ∗
       ptsToU8 (dataPtr + BitVec.ofNat 64
         (bs.length - cur.length + cur.length + 18446744073709551615)) dq (cur.getLast hne)) := by
  have hbs_lt64 := proto_cap_lt64 hbs_cap
  have hcur_pos : 1 ≤ cur.length := List.length_pos_iff.mpr hne
  have hcur_lt64 : cur.length < 2 ^ 64 := Nat.lt_of_le_of_lt hcur_le hbs_lt64
  dsimp only; rw [ptsTo_split_at_drop hbnd hcur_le hdrop, ptsTo_last_u8 hne hcur_lt64]
  have haddr : dataPtr + BitVec.ofNat 64 (bs.length - cur.length) + BitVec.ofNat 64 cur.length - 1#64 =
      dataPtr + BitVec.ofNat 64 (bs.length - cur.length + cur.length + 18446744073709551615) := by
    have hsum : BitVec.ofNat 64 (bs.length - cur.length) + BitVec.ofNat 64 cur.length - 1#64 =
        BitVec.ofNat 64 (bs.length - cur.length + cur.length + 18446744073709551615) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega),
          BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    have hsub : ∀ a b c : BitVec 64, a + b - c = a + (b - c) := fun _ _ _ => by bv_omega
    rw [BitVec.add_assoc, hsub dataPtr, hsum]
  rw [haddr]

theorem fast1_cursor_advance_u64 {bufPtrPtr slicePtr dataPtr : BitVec 64}
    {bs rest : List (BitVec 8)} {b0 : BitVec 8}
    (hbs_cap : bs.length ≤ PROTO_LEN_CAP) (hbp8 : bufPtrPtr.toNat + 8 ≤ 2 ^ 64)
    (hsl16 : slicePtr.toNat + 16 ≤ 2 ^ 64) (hbnd : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hcur_le : (b0 :: rest).length ≤ bs.length)
    (hdrop : b0 :: rest = bs.drop (bs.length - (b0 :: rest).length)) :
    rest.length ≤ bs.length ∧ rest = bs.drop (bs.length - rest.length) ∧
    (ptsToU64 bufPtrPtr .full slicePtr ∗
     ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (bs.length - (rest.length + 1) + 1)) ∗
     ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 (rest.length + 1) - 1#64)) ⊢
      ProstBufCursorOwn bufPtrPtr slicePtr
        (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) rest := by
  obtain ⟨_, hr_le, hr_drop, _⟩ := fast1_cursor_advance hbs_cap hbp8 hsl16 hbnd hcur_le hdrop
  have hbs_lt64 := proto_cap_lt64 hbs_cap; have hr_bd := sub_ptr_bound hbs_lt64 hbnd hr_le
  simp only [List.length_cons] at hcur_le
  have hl : BitVec.ofNat 64 (rest.length + 1) - 1#64 = BitVec.ofNat 64 rest.length := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega)]
    simp only [BitVec.toNat_ofNat]; omega
  refine ⟨hr_le, hr_drop, ?_⟩
  rw [show bs.length - (rest.length + 1) + 1 = bs.length - rest.length by omega, hl]
  exact pure_sepConj_intro_left ⟨hbp8, hsl16, hr_bd⟩ (by sep_frame)

theorem slice_varint_cursor_advance_u64 {bufPtrPtr slicePtr dataPtr key : BitVec 64}
    {bs rest bs1 : List (BitVec 8)} {b0 : BitVec 8}
    (hbs_cap : bs.length ≤ PROTO_LEN_CAP) (hbp8 : bufPtrPtr.toNat + 8 ≤ 2 ^ 64)
    (hsl16 : slicePtr.toNat + 16 ≤ 2 ^ 64) (hbnd : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hcur_le : (b0 :: rest).length ≤ bs.length)
    (hdrop : b0 :: rest = bs.drop (bs.length - (b0 :: rest).length))
    (hdv : decodeVarint (b0 :: rest) = some (key, bs1)) :
    ¬ (BitVec.ofNat 64 (rest.length + 1) < BitVec.ofNat 64 (rest.length + 1 - bs1.length)) ∧
    bs1.length ≤ bs.length ∧ bs1 = bs.drop (bs.length - bs1.length) ∧
    (ptsToU64 bufPtrPtr .full slicePtr ∗
     ptsToU64 slicePtr .full
       (dataPtr + BitVec.ofNat 64 (bs.length - (rest.length + 1) + (rest.length + 1 - bs1.length))) ∗
     ptsToU64 (slicePtr + 8#64) .full
       (BitVec.ofNat 64 (rest.length + 1) - BitVec.ofNat 64 (rest.length + 1 - bs1.length))) ⊢
      ProstBufCursorOwn bufPtrPtr slicePtr
        (dataPtr + BitVec.ofNat 64 (bs.length - bs1.length)) bs1 := by
  obtain ⟨hnlt, hlt_bs1, hbs1_le, hbs1_drop, _⟩ :=
    slice_varint_cursor_advance hbs_cap hbp8 hsl16 hbnd hcur_le hdrop hdv
  have hbs_lt64 := proto_cap_lt64 hbs_cap; have hbs1_bd := sub_ptr_bound hbs_lt64 hbnd hbs1_le
  simp only [List.length_cons] at hnlt hlt_bs1 hcur_le
  have hl : BitVec.ofNat 64 (rest.length + 1) - BitVec.ofNat 64 (rest.length + 1 - bs1.length) =
      BitVec.ofNat 64 bs1.length := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega)]
    simp only [BitVec.toNat_ofNat]; omega
  refine ⟨hnlt, hbs1_le, hbs1_drop, ?_⟩
  rw [show bs.length - (rest.length + 1) + (rest.length + 1 - bs1.length) = bs.length - bs1.length by omega, hl]
  exact pure_sepConj_intro_left ⟨hbp8, hsl16, hbs1_bd⟩ (by sep_frame)

theorem ule64_ofNat_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a ≤ BitVec.ofNat 64 b) ↔ a ≤ b := by
  rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem ult64_ofNat_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a < BitVec.ofNat 64 b) ↔ a < b := by
  rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem pack_empty_vec_u8 (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (hbd : p.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 1#64 ∗ ptsToU64 (p + 16#64) .full 0#64) ⊢
      RustVecU8Own block p .full [] := by
  unfold RustVecU8Own
  refine Entails.trans ?_ (sepExists_intro _ 0)
  refine Entails.trans ?_ (sepExists_intro _ 1#64)
  simp only [↓reduceIte, List.length_nil, Carbon.sepConj_emp]
  exact pure_sepConj_intro_left ⟨hbd, Nat.le_refl _, by decide, by decide, by decide⟩ (by sep_frame)

theorem ptsTo_pair64_split (p : BitVec 64) (v1 v2 : BitVec 64) (_hbd : p.toNat + 16 ≤ 2 ^ 64) :
    ptsTo p .full (leBytes64 v1 ++ leBytes64 v2) =
      (ptsToU64 p .full v1 ∗ ptsToU64 (p + 8#64) .full v2) := by
  have h := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 v1) (bs2 := leBytes64 v2)
    (by simp [leBytes64])
  rwa [show (leBytes64 v1).length = 8 by simp] at h

theorem uninit160_8_24_128 (sp0 : BitVec 64) (hbd : sp0.toNat + 160 ≤ 2 ^ 64) :
    ptsToUninit sp0 160 =
      (ptsToUninit sp0 8 ∗ ptsToUninit (sp0 + 8#64) 24 ∗ ptsToUninit (sp0 + 32#64) 128) := by
  have h0 : ptsToUninit sp0 160 = ptsToUninit (sp0 + 0#64) (160 - 0) := by rw [BitVec.add_zero]
  rw [h0, uninit_split sp0 0 8 160 (by omega) (by omega),
      uninit_split sp0 8 24 160 (by omega) (by omega), BitVec.add_zero]

theorem uninit160_16_8_136 (sp0 : BitVec 64) (hbd : sp0.toNat + 160 ≤ 2 ^ 64) :
    ptsToUninit sp0 160 =
      (ptsToUninit sp0 16 ∗ ptsToUninit (sp0 + 16#64) 8 ∗ ptsToUninit (sp0 + 24#64) 136) := by
  have h0 : ptsToUninit sp0 160 = ptsToUninit (sp0 + 0#64) (160 - 0) := by rw [BitVec.add_zero]
  rw [h0, uninit_split sp0 0 16 160 (by omega) (by omega),
      uninit_split sp0 16 8 160 (by omega) (by omega), BitVec.add_zero]

theorem uninit160_8_16_32_104 (sp0 : BitVec 64) (hbd : sp0.toNat + 160 ≤ 2 ^ 64) :
    ptsToUninit sp0 160 =
      (ptsToUninit sp0 8 ∗ ptsToUninit (sp0 + 8#64) 16 ∗
       ptsToUninit (sp0 + 24#64) 32 ∗ ptsToUninit (sp0 + 56#64) 104) := by
  have h0 : ptsToUninit sp0 160 = ptsToUninit (sp0 + 0#64) (160 - 0) := by rw [BitVec.add_zero]
  rw [h0, uninit_split sp0 0 8 160 (by omega) (by omega),
      uninit_split sp0 8 16 160 (by omega) (by omega),
      uninit_split sp0 24 32 160 (by omega) (by omega), BitVec.add_zero]

theorem uninit160_8_8_1_1_38_104 (sp0 : BitVec 64) (hbd : sp0.toNat + 160 ≤ 2 ^ 64) :
    ptsToUninit sp0 160 =
      (ptsToUninit sp0 8 ∗ ptsToUninit (sp0 + 8#64) 8 ∗ ptsToUninit (sp0 + 16#64) 1 ∗
       ptsToUninit (sp0 + 17#64) 1 ∗ ptsToUninit (sp0 + 18#64) 38 ∗ ptsToUninit (sp0 + 56#64) 104) := by
  have h0 : ptsToUninit sp0 160 = ptsToUninit (sp0 + 0#64) (160 - 0) := by rw [BitVec.add_zero]
  rw [h0, uninit_split sp0 0 8 160 (by omega) (by omega),
      uninit_split sp0 8 8 160 (by omega) (by omega),
      uninit_split sp0 16 1 160 (by omega) (by omega),
      uninit_split sp0 17 1 160 (by omega) (by omega),
      uninit_split sp0 18 38 160 (by omega) (by omega), BitVec.add_zero]

theorem ptsTo_join_wt_tail38 (p : BitVec 64) (kw : BitVec 64) (b0 b1 : BitVec 8)
    (tail38 : List (BitVec 8)) (ht38 : tail38.length = 38) :
    (ptsTo p .full (leBytes64 kw) ∗ ptsTo (p + 8#64) .full [b0] ∗
     ptsTo (p + 9#64) .full [b1] ∗ ptsTo (p + 10#64) .full tail38) =
    ptsTo p .full (leBytes64 kw ++ ([b0, b1] ++ tail38)) := by
  have h1 := (ptsTo_append (addr := p + 9#64) (dq := .full) (bs1 := [b1]) (bs2 := tail38) (by simp [ht38])).symm
  have h2 := (ptsTo_append (addr := p + 8#64) (dq := .full) (bs1 := [b0]) (bs2 := b1 :: tail38) (by simp [ht38])).symm
  have h3 := (ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 kw) (bs2 := [b0, b1] ++ tail38) (by simp [leBytes64, ht38])).symm
  simp only [List.singleton_append, List.length_singleton] at h1 h2
  rw [show (p + 9#64) + 1#64 = p + 10#64 by bv_omega] at h1
  rw [show (p + 8#64) + 1#64 = p + 9#64 by bv_omega] at h2
  rw [show (leBytes64 kw).length = 8 by simp] at h3
  rw [h1, h2]; exact h3

theorem ptsTo_join_16_32 (p kw w2 : BitVec 64) (tail32 : List (BitVec 8)) (ht32 : tail32.length = 32) :
    (ptsTo p .full (leBytes64 kw ++ leBytes64 w2) ∗ ptsTo (p + 16#64) .full tail32) =
    ptsTo p .full (leBytes64 kw ++ (leBytes64 w2 ++ tail32)) := by
  have h := (ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 kw ++ leBytes64 w2)
    (bs2 := tail32) (by simp [leBytes64, ht32])).symm
  rw [show (leBytes64 kw ++ leBytes64 w2).length = 16 by simp [leBytes64]] at h
  simpa [List.append_assoc] using h

theorem sub_bv_of_ge {n : Nat} {x : BitVec 64} (hn : n < 2 ^ 64) (hge : ¬ n < x.toNat) :
    BitVec.ofNat 64 n - x = BitVec.ofNat 64 (n - x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega)]
  simp only [BitVec.toNat_ofNat]; omega

theorem len_ge11_of_hbhi10 {b0 : BitVec 8} {rest : List (BitVec 8)}
    (hlt64 : (b0 :: rest).length < 2 ^ 64) (h : 10#64 < BitVec.ofNat 64 (rest.length + 1)) :
    11 ≤ (b0 :: rest).length := by
  rw [BitVec.lt_def, show (10#64 : BitVec 64).toNat = 10 from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by simpa using hlt64)] at h
  simp; omega

theorem pack_cursor_u64 {bufPtrPtr slicePtr dPtr : BitVec 64} {cur : List (BitVec 8)}
    (hbp8 : bufPtrPtr.toNat + 8 ≤ 2 ^ 64) (hsl16 : slicePtr.toNat + 16 ≤ 2 ^ 64)
    (hbd : dPtr.toNat + cur.length ≤ 2 ^ 64) :
    (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full dPtr ∗
     ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 cur.length)) ⊢
    ProstBufCursorOwn bufPtrPtr slicePtr dPtr cur :=
  pure_sepConj_intro_left ⟨hbp8, hsl16, hbd⟩ (by sep_frame)

/-! ## 2. Unified `MessageKey` Error Helpers & Key Varint (`mk_loop_key_varint_at_310`) -/

theorem chain_err_mk_word_u_at_72c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (E : ProtoMergeEnv onExit pl ctx) (mode : ChainCapMode) (depth k : Nat)
    (chainPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (mk : ProtoMessageKeyData) (ch : ProtoChainData) (bs : List (BitVec 8))
    (res : Option (ProtoChainData × List (BitVec 8))) (paCur saCur physOut slotsOut : Nat) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp256 : 256 + E.chainSubStack depth ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hres : res = none) (hk11 : k < 11)
    (hpa : physOut + E.errP ≤ paCur) (hsa : slotsOut + E.errS ≤ saCur)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded chainMergeAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hs : ChainSavedRegs rb r)
    (hx8 : r.x8 = speTagBaseWord + BitVec.ofNat 64 k) :
    Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x72c#64)
      (ctx ∗ regsOwn r ∗ ChainSavedArea rb (E.chainSubStack depth) ∗
        ptsToUninit (rb.sp - 256#64) 8 ∗ ProtoMessageKeyOwn E.Block (rb.sp - 256#64 + 8#64) .full mk ∗
        ptsToUninit (rb.sp - 256#64 + 112#64) 48 ∗ ProtoChainModeOwn mode E.Block chainPtr .full ch ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
        ptsTo dataPtr dq bs ∗ E.Heap paCur saCur)
      (ChainMergeUnifiedPost E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  have hch_own := protoChainModeOwn_to_own mode E.Block chainPtr .full ch
  refine reaches_chain_err_from_heap E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res
    paCur saCur physOut slotsOut rb hres hpa hsa (by sep_frame; exact Entails.rfl)
    fun mErr paE saE paFloorE saFloorE hBlk hSub hext hmErr hpaE hsaE => ?_
  refine Reaches.mono_pre (by dsimp only [ChainSavedArea]; rw [hSub, hBlk]; sep_rw [hch_own]; sep_frame)
    (chain_err_mk_word_at_72c (r := r) mErr depth k chainPtr bufPtrPtr slicePtr dataPtr
      (speTagBaseWord + BitVec.ofNat 64 k) dq mk ch bs res paE saE paFloorE saFloorE rb
      hsp (by rw [hSub]; exact hsp256) hd2 hres hk11 rfl
      (by unfold varintErrPhys; omega) (by unfold varintErrSlots; omega)
      (by unfold varintErrPhys; omega) (by unfold varintErrSlots; omega)
      hpl hcode hrt hmErr hext hs hx8)

theorem chain_err_mk_drop_u_at_73c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (E : ProtoMergeEnv onExit pl ctx) (mode : ChainCapMode) (depth : Nat)
    (chainPtr bufPtrPtr slicePtr dataPtr errPtr : BitVec 64) (dq : Dfrac)
    (mk : ProtoMessageKeyData) (ch : ProtoChainData) (bs : List (BitVec 8))
    (res : Option (ProtoChainData × List (BitVec 8))) (errPIn errSIn physOut slotsOut : Nat) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp256 : 256 + E.chainSubStack depth ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hres : res = none)
    (hpa : physOut + E.errPushP ≤ errPIn) (hsa : slotsOut + E.errPushS ≤ errSIn)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded chainMergeAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hs : ChainSavedRegs rb r) (hx23 : r.x23 = errPtr) :
    Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x73c#64)
      (ctx ∗ regsOwn r ∗ ChainSavedArea rb (E.chainSubStack depth) ∗
        ptsToUninit (rb.sp - 256#64) 8 ∗ ProtoMessageKeyOwn E.Block (rb.sp - 256#64 + 8#64) .full mk ∗
        ptsToUninit (rb.sp - 256#64 + 112#64) 48 ∗ ProtoChainModeOwn mode E.Block chainPtr .full ch ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
        ptsTo dataPtr dq bs ∗ ProstDecodeErr0Own E.Block errPtr ∗ E.ErrHeap 0 errPIn errSIn)
      (ChainMergeUnifiedPost E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  have hch_own := protoChainModeOwn_to_own mode E.Block chainPtr .full ch
  refine reaches_chain_err_from_tier0 E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res
    errPIn errSIn physOut slotsOut rb hres hpa hsa (by sep_frame; exact Entails.rfl)
    fun mErr paE saE paFloorE saFloorE hBlk hSub hext hmErr hpaE hsaE => ?_
  sep_rw [prostDecodeErrLe_of_err0 E.Block 1 errPtr]
  refine Reaches.mono_pre (by dsimp only [ChainSavedArea]; rw [hSub, hBlk]; sep_rw [hch_own]; sep_frame)
    (chain_err_mk_drop_at_73c (r := r) mErr depth chainPtr bufPtrPtr slicePtr dataPtr errPtr dq mk ch bs res
      paE saE paFloorE saFloorE rb hsp (by rw [hSub]; exact hsp256) hd2 hres
      (by omega) (by omega) (by omega) (by omega) hpl hcode hrt hmErr hext hs hx23)

@[expose] def MkLoopCont {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (E : ProtoMergeEnv onExit pl ctx) (mode : ChainCapMode) (depth : Nat)
    (chainPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (mkInit : ProtoMessageKeyData) (ch : ProtoChainData)
    (bs curInit : List (BitVec 8)) (targetRem fuelInit : Nat)
    (res : Option (ProtoChainData × List (BitVec 8)))
    (paInit saInit physOut slotsOut : Nat) (rb rInit : MachineRegs) : Prop :=
  ∀ (rNext : MachineRegs) (mk' : ProtoMessageKeyData) (cur' : List (BitVec 8)) (paNext saNext : Nat),
    decodeSubmessageLoop (mergeMessageKeyField (depth - 2)) targetRem fuelInit mkInit curInit =
      some (mk', cur') →
    cur'.length ≤ bs.length → cur' = bs.drop (bs.length - cur'.length) → ChainSavedRegs rb rNext →
    rNext.x19 = bufPtrPtr → rNext.x20 = chainPtr → rNext.x21 = rInit.x21 → rNext.x22 = rInit.x22 →
    rNext.x24 = rInit.x24 → rNext.x25 = rb.sp - 256#64 + 8#64 → rNext.x26 = rInit.x26 →
    paInit - (genLoopCost (mergeMessageKeyField (depth - 2)) E.mkFieldP E.errP targetRem
      fuelInit mkInit curInit + E.grow104P mode ch.messageKeys.length) ≤ paNext →
    saInit - (genLoopCost (mergeMessageKeyField (depth - 2)) E.mkFieldS E.errS targetRem
      fuelInit mkInit curInit + E.grow104S mode ch.messageKeys.length) ≤ saNext →
    Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x120#64)
      (ctx ∗ regsOwn rNext ∗ ChainSavedArea rb (E.chainSubStack depth) ∗
        ptsToUninit (rb.sp - 256#64) 160 ∗
        ProtoChainModeOwn mode E.Block chainPtr .full { ch with messageKeys := ch.messageKeys ++ [mk'] } ∗
        ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - cur'.length)) cur' ∗
        ptsTo dataPtr dq bs ∗ E.Heap paNext saNext)
      (ChainMergeUnifiedPost E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb)

theorem decodeKey_none_of_varint_none {cur : List (BitVec 8)} (h : decodeVarint cur = none) :
    decodeKey cur = none := by simp [decodeKey, h]

theorem forget_sret24_at_112 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P F : SepProp} (sp0 w0 w1 : BitVec 64) (b2 : List (BitVec 8))
    {post : BitVec 64 → SepProp}
    (hsp0 : sp0.toNat + 256 ≤ 2 ^ 64) (hb2 : b2.length = 8)
    (hextract : P ⊢ ptsToU64 (sp0 + 112#64) .full w0 ∗ ptsToU64 (sp0 + 120#64) .full w1 ∗
      ptsTo (sp0 + 128#64) .full b2 ∗ ptsToUninit (sp0 + 136#64) 24 ∗ F)
    (hk : Reaches onExit pc (ptsToUninit (sp0 + 112#64) 48 ∗ F) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hextract ?_
  change Reaches onExit pc (ptsTo (sp0 + 112#64) .full (leBytes64 w0) ∗
    ptsTo (sp0 + 120#64) .full (leBytes64 w1) ∗
    ptsTo (sp0 + 128#64) .full b2 ∗ ptsToUninit (sp0 + 136#64) 24 ∗ F) post
  refine reaches_forget_any (sp0 + 112#64) (leBytes64 w0) 8 (by simp [leBytes64]) (by sep_frame; exact Entails.rfl)
    (reaches_forget_any (sp0 + 120#64) (leBytes64 w1) 8 (by simp [leBytes64]) (by sep_frame; exact Entails.rfl)
      (reaches_forget_any (sp0 + 128#64) b2 8 hb2 (by sep_frame; exact Entails.rfl) ?_))
  have hu48 : (ptsToUninit (sp0 + 112#64) 8 ∗ ptsToUninit (sp0 + 120#64) 8 ∗
      ptsToUninit (sp0 + 128#64) 8 ∗ ptsToUninit (sp0 + 136#64) 24) = ptsToUninit (sp0 + 112#64) 48 := by
    rw [uninit_split sp0 112 24 160 (by omega) (by omega),
        uninit_split sp0 112 8 136 (by omega) (by omega),
        uninit_split sp0 120 8 136 (by omega) (by omega)]
    simp only [Carbon.sepConj_assoc]
  exact Reaches.mono_pre (by sep_rw [Entails.of_eq hu48]; sep_frame) hk

set_option maxHeartbeats 400000 in
private theorem mk_loop_key_validate_at_36c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (E : ProtoMergeEnv onExit pl ctx) (mode : ChainCapMode) (depth targetRem fuel : Nat)
    (chainPtr bufPtrPtr slicePtr dataPtr key : BitVec 64) (dq : Dfrac)
    (mk : ProtoMessageKeyData) (ch : ProtoChainData)
    (bs cur bs1 : List (BitVec 8)) (res : Option (ProtoChainData × List (BitVec 8)))
    (paCur saCur physOut slotsOut : Nat) (rb rInit : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp256 : 256 + E.chainSubStack depth ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hd32 : depth < 2 ^ 32)
    (hbs_cap : bs.length ≤ PROTO_LEN_CAP) (hbnd : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hbs1_le : bs1.length ≤ bs.length) (hbs1_drop : bs1 = bs.drop (bs.length - bs1.length))
    (hgt_rem : targetRem < cur.length) (hdv : decodeVarint cur = some (key, bs1))
    (hpa_in : genLoopCost (mergeMessageKeyField (depth - 2)) E.mkFieldP E.errP targetRem
        (fuel + 1) mk cur + E.grow104P mode ch.messageKeys.length ≤ paCur)
    (hsa_in : genLoopCost (mergeMessageKeyField (depth - 2)) E.mkFieldS E.errS targetRem
        (fuel + 1) mk cur + E.grow104S mode ch.messageKeys.length ≤ saCur)
    (herr_none : decodeSubmessageLoop (mergeMessageKeyField (depth - 2)) targetRem (fuel + 1) mk cur = none → res = none)
    (herr_pa : decodeSubmessageLoop (mergeMessageKeyField (depth - 2)) targetRem (fuel + 1) mk cur = none →
      physOut ≤ paCur - (genLoopCost (mergeMessageKeyField (depth - 2)) E.mkFieldP E.errP
        targetRem (fuel + 1) mk cur + E.grow104P mode ch.messageKeys.length))
    (herr_sa : decodeSubmessageLoop (mergeMessageKeyField (depth - 2)) targetRem (fuel + 1) mk cur = none →
      slotsOut ≤ saCur - (genLoopCost (mergeMessageKeyField (depth - 2)) E.mkFieldS E.errS
        targetRem (fuel + 1) mk cur + E.grow104S mode ch.messageKeys.length))
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded chainMergeAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hs : ChainSavedRegs rb r)
    (hx19 : r.x19 = bufPtrPtr) (hx20 : r.x20 = chainPtr) (hx21 : r.x21 = rInit.x21)
    (hx22_eq : r.x22 = rInit.x22) (hx22 : r.x22.truncate 32 = BitVec.ofNat 32 (depth - 2))
    (hx23 : r.x23 = key) (hx24 : r.x24 = rInit.x24) (hx25 : r.x25 = rb.sp - 256#64 + 8#64)
    (hx26 : r.x26 = rInit.x26) (hx28 : r.x28 = BitVec.ofNat 64 targetRem)
    (hk_step : ∀ (rNext : MachineRegs) (mk' : ProtoMessageKeyData) (bs2 : List (BitVec 8))
        (tag : Nat) (wt : WireType) (paNext saNext : Nat),
      decodeKey cur = some ((tag, wt), bs1) →
      mergeMessageKeyField (depth - 2) mk tag wt bs1 = some (mk', bs2) →
      bs2.length ≤ bs.length → bs2 = bs.drop (bs.length - bs2.length) → ChainSavedRegs rb rNext →
      rNext.x19 = bufPtrPtr → rNext.x20 = chainPtr → rNext.x21 = rInit.x21 → rNext.x22 = rInit.x22 →
      rNext.x24 = rInit.x24 → rNext.x25 = rb.sp - 256#64 + 8#64 → rNext.x26 = rInit.x26 →
      rNext.x28 = BitVec.ofNat 64 targetRem →
      paCur - E.mkFieldP mk tag wt bs1 ≤ paNext → saCur - E.mkFieldS mk tag wt bs1 ≤ saNext →
      Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x300#64)
        (ctx ∗ regsOwn rNext ∗ ChainSavedArea rb (E.chainSubStack depth) ∗
          ptsToUninit (rb.sp - 256#64) 8 ∗ ProtoMessageKeyOwn E.Block (rb.sp - 256#64 + 8#64) .full mk' ∗
          ptsToUninit (rb.sp - 256#64 + 112#64) 48 ∗ ProtoChainModeOwn mode E.Block chainPtr .full ch ∗
          ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs2.length)) bs2 ∗
          ptsTo dataPtr dq bs ∗ E.Heap paNext saNext)
        (ChainMergeUnifiedPost E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb)) :
    Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x36c#64)
      (ctx ∗ regsOwn r ∗ ChainSavedArea rb (E.chainSubStack depth) ∗
        ptsToUninit (rb.sp - 256#64) 8 ∗ ProtoMessageKeyOwn E.Block (rb.sp - 256#64 + 8#64) .full mk ∗
        ptsToUninit (rb.sp - 256#64 + 112#64) 48 ∗ ProtoChainModeOwn mode E.Block chainPtr .full ch ∗
        ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs1.length)) bs1 ∗
        ptsTo dataPtr dq bs ∗ E.Heap paCur saCur)
      (ChainMergeUnifiedPost E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  have hsp0_bd := chain_sub256_bound hsp256; have hsp_al := chain_sp0_aligned hsp hsp256
  have hnle : ¬ cur.length ≤ targetRem := by omega
  have hsp_r := hs.1; have hx29_r := hs.2.1
  have hr_eq : r = { r with
      x19 := bufPtrPtr, x20 := chainPtr, x23 := key, x25 := rb.sp - 256#64 + 8#64,
      x29 := (rb.sp - 256#64) + 160#64, sp := rb.sp - 256#64 } := by
    cases r; dsimp at hsp_r hx29_r hx19 hx20 hx23 hx25; subst hsp_r hx29_r hx19 hx20 hx23 hx25; rfl
  have hu48 : ptsToUninit (rb.sp - 256#64 + 112#64) 48 =
      (ptsToUninit (rb.sp - 256#64 + 112#64) 8 ∗ ptsToUninit (rb.sp - 256#64 + 120#64) 8 ∗
       ptsToUninit (rb.sp - 256#64 + 128#64) 32) := by
    rw [uninit_split (rb.sp - 256#64) 112 8 160 (by omega) (by omega),
        uninit_split (rb.sp - 256#64) 120 8 160 (by omega) (by omega)]
  have h120 : (rb.sp - 256#64 + 160#64) - 40#64 = rb.sp - 256#64 + 120#64 := by bv_omega
  rw [hr_eq]; dsimp only [ChainSavedArea]
  sym_steps; sym_branch hhi32
  · have hdk_n := decodeKey_none_of_hi32 hdv hhi32
    simp only [decodeSubmessageLoop, genLoopCost, hnle, ↓reduceIte, hdk_n, forall_const] at hpa_in hsa_in herr_none herr_pa herr_sa
    rw [hu48]; sym_steps to 0x72c; sym_bind_regs rErr
    refine reaches_forget_cursor bufPtrPtr slicePtr _ bs1 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_any ((rb.sp - 256#64 + 160#64) - 40#64) (leBytes64 key) 8 (by simp [leBytes64])
      (by rw [h120]; sep_frame; exact Entails.rfl) ?_
    rw [h120]
    exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; rw [hu48]; sep_frame)
      (chain_err_mk_word_u_at_72c E mode depth 4 chainPtr bufPtrPtr slicePtr dataPtr dq mk ch bs res
        paCur saCur physOut slotsOut rb hsp hsp256 hd2 herr_none (by decide) (by omega) (by omega)
        hpl hcode hrt (chainSavedRegs_upd rErr hs) rfl)
  · have hhi32' : (key >>> 32 != 0#64) = false := by clear *- hhi32; simp at hhi32; rw [hhi32]; rfl
    sym_steps; sym_branch hge6
    · have hdk_n := decodeKey_none_of_wt_ge6 hdv hhi32' (by simpa using hge6)
      simp only [decodeSubmessageLoop, genLoopCost, hnle, ↓reduceIte, hdk_n, forall_const] at hpa_in hsa_in herr_none herr_pa herr_sa
      rw [hu48]; sym_steps to 0x72c; sym_bind_regs rErr
      refine reaches_forget_cursor bufPtrPtr slicePtr _ bs1 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_any ((rb.sp - 256#64 + 160#64) - 40#64) (leBytes64 (key &&& 0x7#64)) 8
        (by simp [leBytes64]) (by rw [h120]; sep_frame; exact Entails.rfl) ?_
      rw [h120]
      exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; rw [hu48]; sep_frame)
        (chain_err_mk_word_u_at_72c E mode depth 3 chainPtr bufPtrPtr slicePtr dataPtr dq mk ch bs res
          paCur saCur physOut slotsOut rb hsp hsp256 hd2 herr_none (by decide) (by omega) (by omega)
          hpl hcode hrt (chainSavedRegs_upd rErr hs) rfl)
    · have hlt6 : key &&& 0x7#64 < 6#64 := by clear *- hge6; simp at hge6; exact hge6
      sym_steps; sym_branch htag0
      · have htag0' : (key.truncate 32 >>> 3 == 0#32) = true := by clear *- htag0; simp at htag0 ⊢; bv_omega
        have hdk_n := decodeKey_none_of_tag0 hdv hhi32' hlt6 htag0'
        simp only [decodeSubmessageLoop, genLoopCost, hnle, ↓reduceIte, hdk_n, forall_const] at hpa_in hsa_in herr_none herr_pa herr_sa
        sym_steps to 0x72c; sym_bind_regs rErr
        refine reaches_forget_cursor bufPtrPtr slicePtr _ bs1 (by sep_frame; exact Entails.rfl) ?_
        exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_frame)
          (chain_err_mk_word_u_at_72c E mode depth 5 chainPtr bufPtrPtr slicePtr dataPtr dq mk ch bs res
            paCur saCur physOut slotsOut rb hsp hsp256 hd2 herr_none (by decide) (by omega) (by omega)
            hpl hcode hrt (chainSavedRegs_upd rErr hs) rfl)
      · have htag_nz : (key.truncate 32 >>> 3 == 0#32) = false := by clear *- htag0; simp at htag0 ⊢; bv_omega
        obtain ⟨wt, hwt_eq, htag_eq, htag1, htag29, hdk_s⟩ := decodeKey_some_of_valid hdv hhi32' hlt6 htag_nz
        simp only [decodeSubmessageLoop, genLoopCost, hnle, ↓reduceIte, hdk_s] at hpa_in hsa_in herr_none herr_pa herr_sa
        sym_bind_regs rFld
        exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_frame)
          (chain_mk_field_at_388 (r := rFld) E mode depth (key.toNat / 8) wt
            chainPtr bufPtrPtr slicePtr dataPtr dq mk ch bs bs1 res paCur saCur physOut slotsOut rb
            hsp hsp256 hd2 hd32 htag1 htag29 hbs_cap hbnd hbs1_le hbs1_drop (by omega) (by omega)
            (fun hm_n => herr_none (by rw [hm_n]))
            (fun hm_n => by have hp := herr_pa (by rw [hm_n]); rw [hm_n] at hp; dsimp at hp; omega)
            (fun hm_n => by have hs0 := herr_sa (by rw [hm_n]); rw [hm_n] at hs0; dsimp at hs0; omega)
            hpl hcode hrt (chainSavedRegs_upd rFld hs)
            hwt_eq (by dsimp only [rFld]; clear *- htag_eq; simp [← htag_eq]; bv_omega) rfl rfl hx22 rfl
            (fun rNext mk' bs2 paN saN hm_ok hbs2_le hbs2_drop hsN h19N h20N h21N h22N h24N h25N h26N h28N hpaN hsaN =>
              hk_step rNext mk' bs2 (key.toNat / 8) wt paN saN hdk_s hm_ok hbs2_le hbs2_drop hsN
                h19N h20N (h21N.trans hx21) (h22N.trans hx22_eq) (h24N.trans hx24) h25N
                (h26N.trans hx26) (h28N.trans hx28) hpaN hsaN))

set_option maxHeartbeats 400000 in
theorem mk_loop_key_varint_at_310 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (E : ProtoMergeEnv onExit pl ctx) (mode : ChainCapMode) (depth targetRem fuel : Nat)
    (chainPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (mk : ProtoMessageKeyData) (ch : ProtoChainData)
    (bs cur : List (BitVec 8)) (res : Option (ProtoChainData × List (BitVec 8)))
    (paCur saCur physOut slotsOut : Nat) (rb rInit : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp256 : 256 + E.chainSubStack depth ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hd32 : depth < 2 ^ 32)
    (hbs_cap : bs.length ≤ PROTO_LEN_CAP) (hbnd : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hbp8 : bufPtrPtr.toNat + 8 ≤ 2 ^ 64) (hsl16 : slicePtr.toNat + 16 ≤ 2 ^ 64)
    (hcur_le : cur.length ≤ bs.length) (hdrop : cur = bs.drop (bs.length - cur.length))
    (hgt_rem : targetRem < cur.length)
    (hpa_in : genLoopCost (mergeMessageKeyField (depth - 2)) E.mkFieldP E.errP targetRem
        (fuel + 1) mk cur + E.grow104P mode ch.messageKeys.length ≤ paCur)
    (hsa_in : genLoopCost (mergeMessageKeyField (depth - 2)) E.mkFieldS E.errS targetRem
        (fuel + 1) mk cur + E.grow104S mode ch.messageKeys.length ≤ saCur)
    (herr_none : decodeSubmessageLoop (mergeMessageKeyField (depth - 2)) targetRem (fuel + 1) mk cur = none → res = none)
    (herr_pa : decodeSubmessageLoop (mergeMessageKeyField (depth - 2)) targetRem (fuel + 1) mk cur = none →
      physOut ≤ paCur - (genLoopCost (mergeMessageKeyField (depth - 2)) E.mkFieldP E.errP
        targetRem (fuel + 1) mk cur + E.grow104P mode ch.messageKeys.length))
    (herr_sa : decodeSubmessageLoop (mergeMessageKeyField (depth - 2)) targetRem (fuel + 1) mk cur = none →
      slotsOut ≤ saCur - (genLoopCost (mergeMessageKeyField (depth - 2)) E.mkFieldS E.errS
        targetRem (fuel + 1) mk cur + E.grow104S mode ch.messageKeys.length))
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded chainMergeAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hs : ChainSavedRegs rb r)
    (hx2 : r.x2 = BitVec.ofNat 64 cur.length) (hx19 : r.x19 = bufPtrPtr) (hx20 : r.x20 = chainPtr)
    (hx21 : r.x21 = rInit.x21) (hx22_eq : r.x22 = rInit.x22)
    (hx22 : r.x22.truncate 32 = BitVec.ofNat 32 (depth - 2))
    (hx24 : r.x24 = rInit.x24) (hx25 : r.x25 = rb.sp - 256#64 + 8#64)
    (hx26 : r.x26 = rInit.x26) (hx27 : r.x27 = slicePtr) (hx28 : r.x28 = BitVec.ofNat 64 targetRem)
    (hk_step : ∀ (rNext : MachineRegs) (mk' : ProtoMessageKeyData) (bs1 bs2 : List (BitVec 8))
        (tag : Nat) (wt : WireType) (paNext saNext : Nat),
      decodeKey cur = some ((tag, wt), bs1) →
      mergeMessageKeyField (depth - 2) mk tag wt bs1 = some (mk', bs2) →
      bs2.length ≤ bs.length → bs2 = bs.drop (bs.length - bs2.length) → ChainSavedRegs rb rNext →
      rNext.x19 = bufPtrPtr → rNext.x20 = chainPtr → rNext.x21 = rInit.x21 → rNext.x22 = rInit.x22 →
      rNext.x24 = rInit.x24 → rNext.x25 = rb.sp - 256#64 + 8#64 → rNext.x26 = rInit.x26 →
      rNext.x28 = BitVec.ofNat 64 targetRem →
      paCur - E.mkFieldP mk tag wt bs1 ≤ paNext → saCur - E.mkFieldS mk tag wt bs1 ≤ saNext →
      Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x300#64)
        (ctx ∗ regsOwn rNext ∗ ChainSavedArea rb (E.chainSubStack depth) ∗
          ptsToUninit (rb.sp - 256#64) 8 ∗ ProtoMessageKeyOwn E.Block (rb.sp - 256#64 + 8#64) .full mk' ∗
          ptsToUninit (rb.sp - 256#64 + 112#64) 48 ∗ ProtoChainModeOwn mode E.Block chainPtr .full ch ∗
          ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs2.length)) bs2 ∗
          ptsTo dataPtr dq bs ∗ E.Heap paNext saNext)
        (ChainMergeUnifiedPost E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb)) :
    Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x310#64)
      (ctx ∗ regsOwn r ∗ ChainSavedArea rb (E.chainSubStack depth) ∗
        ptsToUninit (rb.sp - 256#64) 8 ∗ ProtoMessageKeyOwn E.Block (rb.sp - 256#64 + 8#64) .full mk ∗
        ptsToUninit (rb.sp - 256#64 + 112#64) 48 ∗ ProtoChainModeOwn mode E.Block chainPtr .full ch ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (bs.length - cur.length)) ∗
        ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 cur.length) ∗
        ptsTo dataPtr dq bs ∗ E.Heap paCur saCur)
      (ChainMergeUnifiedPost E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  have hsp0_bd := chain_sub256_bound hsp256; have hsp_al := chain_sp0_aligned hsp hsp256
  have hst_bnds := E.chainSubStack_bounds depth hd2
  have hst_sl := hst_bnds.1; have hst_slow := hst_bnds.2.1
  have hv340 := hpl.no_veneers chainMergeAtom.id 0x340
  have hv44c := hpl.no_veneers chainMergeAtom.id 0x44c
  have hbs_lt64 := proto_cap_lt64 hbs_cap
  have hcur_lt64 : cur.length < 2 ^ 64 := Nat.lt_of_le_of_lt hcur_le hbs_lt64
  have hcur_bd := sub_ptr_bound hbs_lt64 hbnd hcur_le; have hnle : ¬ cur.length ≤ targetRem := by omega
  have hpa_ve : E.errP ≤ paCur := by
    simp only [genLoopCost, hnle, ↓reduceIte] at hpa_in
    cases hd : decodeKey cur with
    | none => simp only [hd] at hpa_in; omega
    | some p => rcases p with ⟨⟨_, _⟩, _⟩; simp only [hd] at hpa_in; omega
  have hsa_ve : E.errS ≤ saCur := by
    simp only [genLoopCost, hnle, ↓reduceIte] at hsa_in
    cases hd : decodeKey cur with
    | none => simp only [hd] at hsa_in; omega
    | some p => rcases p with ⟨⟨_, _⟩, _⟩; simp only [hd] at hsa_in; omega
  rcases cur with _ | ⟨b0, rest⟩; · simp at hgt_rem
  have hsp_r := hs.1; have hx29_r := hs.2.1
  have hr_eq : r = { r with
      x2 := BitVec.ofNat 64 (b0 :: rest).length, x19 := bufPtrPtr, x20 := chainPtr,
      x25 := rb.sp - 256#64 + 8#64, x27 := slicePtr, x28 := BitVec.ofNat 64 targetRem,
      x29 := (rb.sp - 256#64) + 160#64, sp := rb.sp - 256#64 } := by
    cases r; dsimp at hsp_r hx29_r hx2 hx19 hx20 hx25 hx27 hx28
    subst hsp_r hx29_r hx2 hx19 hx20 hx25 hx27 hx28; rfl
  rw [hr_eq]
  have hcons_bs := ptsTo_sub_cons_u8 (dq := dq) hbs_cap hbnd hcur_le hdrop
  dsimp only at hcons_bs; rw [hcons_bs]; dsimp only [ChainSavedArea]
  sym_steps; sym_branch htbnz63
  · sep_rw [Entails.of_eq hcons_bs.symm]
    have hne : b0 :: rest ≠ [] := List.cons_ne_nil _ _
    have hslice_path : ∀ (rS : MachineRegs), ChainSavedRegs rb rS →
        rS.x1 = dataPtr + BitVec.ofNat 64 (bs.length - (b0 :: rest).length) →
        rS.x2 = BitVec.ofNat 64 (b0 :: rest).length →
        rS.x19 = bufPtrPtr → rS.x20 = chainPtr → rS.x21 = rInit.x21 → rS.x22 = rInit.x22 →
        rS.x24 = rInit.x24 → rS.x25 = rb.sp - 256#64 + 8#64 →
        rS.x26 = rInit.x26 → rS.x27 = slicePtr → rS.x28 = BitVec.ofNat 64 targetRem →
        (11 ≤ (b0 :: rest).length ∨ ((b0 :: rest).getLast hne).getLsbD 7 = false) →
        Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x33c#64)
          (ctx ∗ regsOwn rS ∗ ChainSavedArea rb (E.chainSubStack depth) ∗
            ptsToUninit (rb.sp - 256#64) 8 ∗ ProtoMessageKeyOwn E.Block (rb.sp - 256#64 + 8#64) .full mk ∗
            ptsToUninit (rb.sp - 256#64 + 112#64) 48 ∗ ProtoChainModeOwn mode E.Block chainPtr .full ch ∗
            ptsToU64 bufPtrPtr .full slicePtr ∗
            ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (bs.length - (b0 :: rest).length)) ∗
            ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 (b0 :: rest).length) ∗
            ptsTo dataPtr dq bs ∗ E.Heap paCur saCur)
          (ChainMergeUnifiedPost E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
      intro rS hsS hx1S hx2S hx19S hx20S hx21S hx22S hx24S hx25S hx26S hx27S hx28S hcond
      have hspS := hsS.1; have hx29S := hsS.2.1
      have hrS_eq : rS = { rS with
          x1 := dataPtr + BitVec.ofNat 64 (bs.length - (b0 :: rest).length),
          x2 := BitVec.ofNat 64 (b0 :: rest).length, x19 := bufPtrPtr, x20 := chainPtr,
          x25 := rb.sp - 256#64 + 8#64, x27 := slicePtr, x28 := BitVec.ofNat 64 targetRem,
          x29 := (rb.sp - 256#64) + 160#64, sp := rb.sp - 256#64 } := by
        cases rS; dsimp at hspS hx29S hx1S hx2S hx19S hx20S hx25S hx27S hx28S
        subst hspS hx29S hx1S hx2S hx19S hx20S hx25S hx27S hx28S; rfl
      rw [hrS_eq]; dsimp only [ChainSavedArea]
      rw [uninit_split (rb.sp - 256#64) 112 24 160 (by omega) (by omega)]; sym_steps
      simp only [show (rb.sp - 256#64 + 160#64) - 48#64 = rb.sp - 256#64 + 112#64 by bv_omega]
      have hsret24 : (rb.sp - 256#64 + 112#64).toNat + 24 ≤ 2 ^ 64 := by
        rw [BitVec.toNat_add, show (112#64 : BitVec 64).toNat = 112 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
      have hex : ∃ (hne' : b0 :: rest ≠ []), 10 ≤ rest.length ∨ ((b0 :: rest).getLast hne').getLsbD 7 = false :=
        ⟨hne, hcond.imp (fun h => by simp at h; omega) id⟩
      sym_call (E.sub_decode_varint_slice_ok (rb.sp - 256#64 + 112#64) dataPtr dq bs (b0 :: rest) paCur saCur)
      have hs_sl := chainSavedRegs_of_call hsS ‹_›
      cases hdv : decodeVarint (b0 :: rest) with
      | some p =>
        rcases p with ⟨key, bs1⟩; dsimp only
        obtain ⟨hnlt, hbs1_le, hbs1_drop, hcur_adv⟩ := slice_varint_cursor_advance_u64 hbs_cap hbp8 hsl16 hbnd hcur_le hdrop hdv
        sym_steps; sym_branch hblo
        · exact absurd (by simpa using hblo) hnlt
        · sym_steps to 0x36c; sym_bind_regs rVal
          have h128 : ptsToU64 (rb.sp - 256#64 + 128#64) .full (BitVec.ofNat 64 (rest.length + 1 - bs1.length)) =
              ptsTo (rb.sp - 256#64 + 128#64) .full (leBytes64 (BitVec.ofNat 64 (rest.length + 1 - bs1.length))) := rfl
          refine forget_sret24_at_112 (rb.sp - 256#64) 0#64 key (leBytes64 (BitVec.ofNat 64 (rest.length + 1 - bs1.length)))
            hsp0_bd (by simp [leBytes64]) (by rw [h128]; sep_frame; exact Entails.rfl) ?_
          exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_rw [hcur_adv]; sep_frame)
            (mk_loop_key_validate_at_36c (r := rVal) E mode depth targetRem fuel
              chainPtr bufPtrPtr slicePtr dataPtr key dq mk ch bs (b0 :: rest) bs1 res
              paCur saCur physOut slotsOut rb rInit hsp hsp256 hd2 hd32 hbs_cap hbnd
              hbs1_le hbs1_drop hgt_rem hdv hpa_in hsa_in herr_none herr_pa herr_sa hpl hcode hrt
              (chainSavedRegs_upd rVal hs_sl) rfl rfl hx21S hx22S
              (by dsimp only [rVal]; rw [hx22S, ← hx22_eq, hx22]) rfl hx24S rfl hx26S rfl
              (fun rNext mk' bs2 tag wt paN saN hdk hm_ok => hk_step rNext mk' bs1 bs2 tag wt paN saN hdk hm_ok))
      | none =>
        dsimp only; sym_open_inv as ⟨boxPtr, pad8, hpad8, _⟩
        have hdk_n := decodeKey_none_of_varint_none hdv
        simp only [decodeSubmessageLoop, genLoopCost, hnle, ↓reduceIte, hdk_n, forall_const] at hpa_in hsa_in herr_none herr_pa herr_sa
        have hsum := E.err_sum_eq; sym_steps to 0x73c; sym_bind_regs rErr
        refine reaches_forget_sliceRef slicePtr _ (b0 :: rest).length
          (by unfold SliceRefOwn; simp only [List.length_cons]; sep_frame; exact Entails.rfl) ?_
        refine forget_sret24_at_112 (rb.sp - 256#64) 1#64 boxPtr pad8 hsp0_bd hpad8 (by sep_frame; exact Entails.rfl) ?_
        exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_frame)
          (chain_err_mk_drop_u_at_73c E mode depth chainPtr bufPtrPtr slicePtr dataPtr boxPtr dq mk ch bs res
            (paCur - E.err72P) (saCur - E.err72S) physOut slotsOut rb hsp hsp256 hd2 herr_none
            (by omega) (by omega) hpl hcode hrt (chainSavedRegs_upd rErr hs_sl) rfl)
    sym_steps; sym_branch hbhi10
    · have h11 := len_ge11_of_hbhi10 hcur_lt64 (by simpa using hbhi10)
      sym_bind_regs rS
      exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; simp only [List.length_cons]; sep_frame)
        (hslice_path rS (chainSavedRegs_upd rS hs) (by dsimp only [rS]; simp only [List.length_cons])
          (by dsimp only [rS]; simp only [List.length_cons]) rfl rfl hx21 hx22_eq hx24 rfl hx26 rfl rfl (Or.inl h11))
    · have hlast_bs := ptsTo_sub_last_u8 (dq := dq) hne hbs_cap hbnd hcur_le hdrop
      dsimp only at hlast_bs; simp only [List.length_cons] at hlast_bs; rw [hlast_bs]
      sym_steps; sym_branch hlast31
      · sep_rw [Entails.of_eq hlast_bs.symm]; sym_steps
        have hcur_pack := pack_cursor_u64 (cur := b0 :: rest) hbp8 hsl16 hcur_bd
        simp only [List.length_cons] at hcur_pack; sep_rw [hcur_pack]
        sym_call (E.sub_decode_varint_slow_ok bufPtrPtr slicePtr dataPtr dq bs (b0 :: rest) paCur saCur)
        have hs_sw := chainSavedRegs_of_call hs ‹_›
        cases hdv : decodeVarint (b0 :: rest) with
        | some p =>
          rcases p with ⟨key, bs1⟩; dsimp only; sym_open_inv as ⟨hx0_0, hx1_k, hbs1_le, hbs1_drop⟩
          rw [hx0_0, hx1_k]; sym_steps to 0x36c; sym_bind_regs rVal
          exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_frame)
            (mk_loop_key_validate_at_36c (r := rVal) E mode depth targetRem fuel
              chainPtr bufPtrPtr slicePtr dataPtr key dq mk ch bs (b0 :: rest) bs1 res
              paCur saCur physOut slotsOut rb rInit hsp hsp256 hd2 hd32 hbs_cap hbnd
              hbs1_le hbs1_drop hgt_rem hdv hpa_in hsa_in herr_none herr_pa herr_sa hpl hcode hrt
              (chainSavedRegs_upd rVal hs_sw) rfl rfl hx21 hx22_eq (by dsimp only [rVal]; exact hx22) rfl hx24 rfl hx26 rfl
              (fun rNext mk' bs2 tag wt paN saN hdk hm_ok => hk_step rNext mk' bs1 bs2 tag wt paN saN hdk hm_ok))
        | none =>
          dsimp only; sym_open_inv as ⟨hx0_1, _⟩
          have hdk_n := decodeKey_none_of_varint_none hdv
          simp only [decodeSubmessageLoop, genLoopCost, hnle, ↓reduceIte, hdk_n, forall_const] at hpa_in hsa_in herr_none herr_pa herr_sa
          have hsum := E.err_sum_eq; rw [hx0_1]; sym_steps to 0x73c; sym_bind_regs rErr
          refine reaches_forget_sliceRef slicePtr _ _ (by sep_frame; exact Entails.rfl) ?_
          exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_frame)
            (chain_err_mk_drop_u_at_73c E mode depth chainPtr bufPtrPtr slicePtr dataPtr rb_ret.x1 dq mk ch bs res
              (paCur - E.err72P) (saCur - E.err72S) physOut slotsOut rb hsp hsp256 hd2 herr_none
              (by omega) (by omega) hpl hcode hrt (chainSavedRegs_upd rErr hs_sw) rfl)
      · sep_rw [Entails.of_eq hlast_bs.symm]
        have hb7 : ((b0 :: rest).getLast hne).getLsbD 7 = false := by clear *- hlast31; simp at hlast31 ⊢; bv_omega
        sym_bind_regs rS
        exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; simp only [List.length_cons]; sep_frame)
          (hslice_path rS (chainSavedRegs_upd rS hs) (by dsimp only [rS]; simp only [List.length_cons])
            (by dsimp only [rS]; simp only [List.length_cons]) rfl rfl hx21 hx22_eq hx24 rfl hx26 rfl rfl (Or.inr hb7))
  · sep_rw [Entails.of_eq hcons_bs.symm]
    have hdv := decodeVarint_fast1 (rest := rest) (by rw [signExtend64_lsb63_eq]; simpa using htbnz63)
    obtain ⟨hr_le, hr_drop, hcur_adv⟩ := fast1_cursor_advance_u64 hbs_cap hbp8 hsl16 hbnd hcur_le hdrop
    sym_steps to 0x36c; sym_bind_regs rVal
    exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_rw [hcur_adv]; sep_frame)
      (mk_loop_key_validate_at_36c (r := rVal) E mode depth targetRem fuel
        chainPtr bufPtrPtr slicePtr dataPtr (b0.signExtend 64) dq mk ch bs (b0 :: rest) rest res
        paCur saCur physOut slotsOut rb rInit hsp hsp256 hd2 hd32 hbs_cap hbnd
        hr_le hr_drop hgt_rem hdv hpa_in hsa_in herr_none herr_pa herr_sa hpl hcode hrt
        (chainSavedRegs_upd rVal hs) rfl rfl hx21 hx22_eq (by dsimp only [rVal]; exact hx22) rfl hx24 rfl hx26 rfl
        (fun rNext mk' bs2 tag wt paN saN hdk hm_ok => hk_step rNext mk' rest bs2 tag wt paN saN hdk hm_ok))

end LibsignalBinary.Proofs.Protocol.SessionMerge3e
