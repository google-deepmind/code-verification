/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge1a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionMerge1
import LibsignalBinary.Proofs.Protocol.SessionMerge2a
import LibsignalBinary.Proofs.Protocol.SessionMerge3a
import LibsignalBinary.Proofs.Protocol.SessionMerge3b

/-!
# Shared Varint Cursor Advances & Tag-Comparison Helpers (`Protocol.SessionMerge3d`)

Proves `fast1_cursor_advance`, `slice_varint_cursor_advance`, tag-comparison contradiction lemmas,
and `reaches_err0_nz` (reused across `SessionStructure::merge_field` and
`SessionRecord::deserialize`), for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionMerge3d

open Arm64 (leBytes64)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Entails ptsTo ptsToU64 Reaches
  sepConj_assoc sepConj_mono_left pure_sepConj_intro_left
)
open CryptoVerification.LibsignalProtoCodec (decodeVarint)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  ProstBufCursorOwn ProstDecodeErr0Own prostDecodeErr0Own_peek_nz
)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (PROTO_LEN_CAP)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (
  drop_chain cursor_chain_ptr ptsToU64_pair_eq
)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (bv64_ofNat_sub)
open LibsignalBinary.Proofs.Protocol.SessionMerge3a (decodeVarint_len_drop)
open LibsignalBinary.Proofs.Protocol.SessionMerge3b (proto_cap_lt64 sub_ptr_bound)

theorem fast1_cursor_advance {bufPtrPtr slicePtr dataPtr : BitVec 64}
    {bs rest : List (BitVec 8)} {b0 : BitVec 8}
    (hbs_cap : bs.length ≤ PROTO_LEN_CAP)
    (hbp8 : bufPtrPtr.toNat + 8 ≤ 2 ^ 64) (hsl16 : slicePtr.toNat + 16 ≤ 2 ^ 64)
    (hbnd : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hcur_le : (b0 :: rest).length ≤ bs.length)
    (hdrop : b0 :: rest = bs.drop (bs.length - (b0 :: rest).length)) :
    rest.length < (b0 :: rest).length ∧ rest.length ≤ bs.length ∧
    rest = bs.drop (bs.length - rest.length) ∧
    (ptsToU64 bufPtrPtr .full slicePtr ∗
      ptsTo slicePtr .full
        (leBytes64 ((dataPtr + BitVec.ofNat 64 (bs.length - (b0 :: rest).length)) + 1#64) ++
         leBytes64 (BitVec.ofNat 64 (b0 :: rest).length - 1#64)) ⊢
      ProstBufCursorOwn bufPtrPtr slicePtr
        (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) rest) := by
  have hbs_lt64 := proto_cap_lt64 hbs_cap
  have hsuf : rest.length ≤ (b0 :: rest).length ∧
      rest = (b0 :: rest).drop ((b0 :: rest).length - rest.length) := ⟨by simp, by simp⟩
  obtain ⟨hr_le, hr_drop⟩ := drop_chain hcur_le hdrop hsuf.1 hsuf.2
  have hptr : (dataPtr + BitVec.ofNat 64 (bs.length - (b0 :: rest).length)) + 1#64 =
      dataPtr + BitVec.ofNat 64 (bs.length - rest.length) := by
    have h1 : (b0 :: rest).length - rest.length = 1 := by simp
    rw [← show BitVec.ofNat 64 ((b0 :: rest).length - rest.length) = 1#64 by rw [h1]]
    exact cursor_chain_ptr dataPtr hbs_lt64 hcur_le hsuf.1
  have hlen : BitVec.ofNat 64 (b0 :: rest).length - 1#64 = BitVec.ofNat 64 rest.length := by
    rw [List.length_cons]
    exact bv64_ofNat_sub (by omega) (Nat.lt_of_le_of_lt hcur_le hbs_lt64)
  refine ⟨by simp, hr_le, hr_drop, ?_⟩
  rw [hptr, hlen, ptsToU64_pair_eq]; unfold ProstBufCursorOwn
  exact pure_sepConj_intro_left ⟨hbp8, hsl16, sub_ptr_bound hbs_lt64 hbnd hr_le⟩ (by sep_frame)

theorem slice_varint_cursor_advance {bufPtrPtr slicePtr dataPtr : BitVec 64}
    {bs cur cur' : List (BitVec 8)} {val : BitVec 64}
    (hbs_cap : bs.length ≤ PROTO_LEN_CAP)
    (hbp8 : bufPtrPtr.toNat + 8 ≤ 2 ^ 64) (hsl16 : slicePtr.toNat + 16 ≤ 2 ^ 64)
    (hbnd : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hcur_le : cur.length ≤ bs.length)
    (hdrop : cur = bs.drop (bs.length - cur.length))
    (hd : decodeVarint cur = some (val, cur')) :
    ¬ (BitVec.ofNat 64 cur.length < BitVec.ofNat 64 (cur.length - cur'.length)) ∧
    cur'.length < cur.length ∧ cur'.length ≤ bs.length ∧
    cur' = bs.drop (bs.length - cur'.length) ∧
    (ptsToU64 bufPtrPtr .full slicePtr ∗
      ptsTo slicePtr .full
        (leBytes64 ((dataPtr + BitVec.ofNat 64 (bs.length - cur.length)) +
            BitVec.ofNat 64 (cur.length - cur'.length)) ++
         leBytes64 (BitVec.ofNat 64 cur.length - BitVec.ofNat 64 (cur.length - cur'.length))) ⊢
      ProstBufCursorOwn bufPtrPtr slicePtr
        (dataPtr + BitVec.ofNat 64 (bs.length - cur'.length)) cur') := by
  have hbs_lt64 := proto_cap_lt64 hbs_cap
  have hcur_lt64 : cur.length < 2 ^ 64 := Nat.lt_of_le_of_lt hcur_le hbs_lt64
  obtain ⟨_, hc'_lt, hc'_drop⟩ := decodeVarint_len_drop hd
  have hc'_le : cur'.length ≤ cur.length := Nat.le_of_lt hc'_lt
  obtain ⟨hr_le, hr_drop⟩ := drop_chain hcur_le hdrop hc'_le hc'_drop
  have hnlt : ¬ (BitVec.ofNat 64 cur.length < BitVec.ofNat 64 (cur.length - cur'.length)) := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hcur_lt64, Nat.mod_eq_of_lt (by omega)]; omega
  have hptr := cursor_chain_ptr dataPtr hbs_lt64 hcur_le hc'_le
  have hlen : BitVec.ofNat 64 cur.length - BitVec.ofNat 64 (cur.length - cur'.length) =
      BitVec.ofNat 64 cur'.length := by
    rw [bv64_ofNat_sub (by omega) hcur_lt64, show cur.length - (cur.length - cur'.length) = cur'.length by omega]
  refine ⟨hnlt, hc'_lt, hr_le, hr_drop, ?_⟩
  rw [hptr, hlen, ptsToU64_pair_eq]; unfold ProstBufCursorOwn
  exact pure_sepConj_intro_left ⟨hbp8, hsl16, sub_ptr_bound hbs_lt64 hbnd hr_le⟩ (by sep_frame)

theorem false_of_sle32_true {tag k : Nat} (hgt : k < tag) (hlt29 : tag < 2 ^ 29) (hk : k < 2 ^ 29)
    (h : BitVec.sle (BitVec.ofNat 32 tag) (BitVec.ofNat 32 k) = true) : False := by
  have h31 : (2 : Nat) ^ 29 < 2 ^ 31 := by decide
  have h32 : (2 : Nat) ^ 29 < 2 ^ 32 := by decide
  unfold BitVec.sle BitVec.toInt at h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  simp only [decide_eq_true_eq] at h; omega

theorem false_of_slt32_false {tag k : Nat} (hgt : k < tag) (hlt29 : tag < 2 ^ 29) (hk : k < 2 ^ 29)
    (h : BitVec.slt (BitVec.ofNat 32 k) (BitVec.ofNat 32 tag) = false) : False := by
  rw [← Bool.not_eq_true', ← BitVec.sle_eq_not_slt] at h
  exact false_of_sle32_true hgt hlt29 hk h

theorem false_of_beq32_true {tag k : Nat} (hne : tag ≠ k) (ht : tag < 2 ^ 29) (hk : k < 2 ^ 29)
    (h : (BitVec.ofNat 32 tag == BitVec.ofNat 32 k) = true) : False := by
  have h32 : (2 : Nat) ^ 29 < 2 ^ 32 := by decide
  rw [beq_iff_eq] at h
  have ht_eq := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht_eq
  exact hne ht_eq

theorem false_of_bne32_false {tag k : Nat} (hne : tag ≠ k) (ht : tag < 2 ^ 29) (hk : k < 2 ^ 29)
    (h : (BitVec.ofNat 32 tag != BitVec.ofNat 32 k) = false) : False := by
  rw [bne_eq_false_iff_eq, ← beq_iff_eq] at h
  exact false_of_beq32_true hne ht hk h

theorem reaches_err0_nz {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {block : BitVec 64 → Nat → SepProp} {P F : SepProp} (boxPtr : BitVec 64)
    {post : BitVec 64 → SepProp}
    (hextract : P ⊢ ProstDecodeErr0Own block boxPtr ∗ F)
    (hk : boxPtr ≠ 0#64 → Reaches onExit pc (ProstDecodeErr0Own block boxPtr ∗ F) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre
    (Entails.trans hextract (sepConj_mono_left F (prostDecodeErr0Own_peek_nz block boxPtr))) ?_
  rw [sepConj_assoc]; exact Reaches.pure_left hk

end LibsignalBinary.Proofs.Protocol.SessionMerge3d
