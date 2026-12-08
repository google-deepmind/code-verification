/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Runtime.Spec

/-!
# UTF-8 Validation Core Pure Helpers (`LibsignalBinary.Proofs.Runtime.Utf8Core`)

Pure UTF-8 byte-range, lookup-table, and 16-byte SWAR ASCII fast-path helpers for
`core::str::converts::from_utf8`
([LibsignalBinary](../../../README.md)).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Runtime.Utf8Core

open Arm64
open LibsignalBinary.Generated.Runtime (
  lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom
)
open LibsignalBinary.Proofs.Runtime.Defs (
  isUtf8Cont utf8StepChar utf8ValidateAux
)

@[expose] def utf8WidthByte (b : BitVec 8) : BitVec 8 :=
  let x := b.toNat
  if x < 0x80 then 1#8
  else if 0xC2 ≤ x ∧ x ≤ 0xDF then 2#8
  else if 0xE0 ≤ x ∧ x ≤ 0xEF then 3#8
  else if 0xF0 ≤ x ∧ x ≤ 0xF4 then 4#8
  else 0#8

theorem utf8WidthByte_eq_4 {b0 : BitVec 8} (h : 0xF0 ≤ b0.toNat ∧ b0.toNat ≤ 0xF4) :
    utf8WidthByte b0 = 4#8 := by
  unfold utf8WidthByte
  have h1 : ¬ (b0.toNat < 0x80) := by omega
  have h2 : ¬ (0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xDF) := by omega
  have h3 : ¬ (0xE0 ≤ b0.toNat ∧ b0.toNat ≤ 0xEF) := by omega
  simp [h1, h2, h3, h]

theorem utf8WidthByte_eq_3 {b0 : BitVec 8} (h : 0xE0 ≤ b0.toNat ∧ b0.toNat ≤ 0xEF) :
    utf8WidthByte b0 = 3#8 := by
  unfold utf8WidthByte
  have h1 : ¬ (b0.toNat < 0x80) := by omega
  have h2 : ¬ (0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xDF) := by omega
  simp [h1, h2, h]

theorem utf8WidthByte_eq_2 {b0 : BitVec 8} (h : 0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xDF) :
    utf8WidthByte b0 = 2#8 := by
  unfold utf8WidthByte
  have h1 : ¬ (b0.toNat < 0x80) := by omega
  simp [h1, h]

theorem utf8WidthByte_eq_0 {b0 : BitVec 8}
    (h80 : 0x80 ≤ b0.toNat)
    (hc2 : ¬ (0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xDF))
    (he3 : ¬ (0xE0 ≤ b0.toNat ∧ b0.toNat ≤ 0xEF))
    (hf4 : ¬ (0xF0 ≤ b0.toNat ∧ b0.toNat ≤ 0xF4)) :
    utf8WidthByte b0 = 0#8 := by
  unfold utf8WidthByte
  have h1 : ¬ (b0.toNat < 0x80) := by omega
  simp [h1, hc2, he3, hf4]

theorem of_nibble16 {P : BitVec 8 → Prop}
    (h : ∀ hi lo : Fin 16, P (BitVec.ofNat 8 (16 * hi.val + lo.val))) (b : BitVec 8) : P b := by
  have hb := b.isLt
  have heq : BitVec.ofNat 8 (16 * (b.toNat / 16) + b.toNat % 16) = b := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  exact heq ▸ h ⟨b.toNat / 16, by omega⟩ ⟨b.toNat % 16, by omega⟩

private theorem utf8StepChar_singleton_eof {b0 : BitVec 8}
    (h : 0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xF4) :
    utf8StepChar [b0] = .inr none :=
  of_nibble16 (P := fun b => (0xC2 ≤ b.toNat ∧ b.toNat ≤ 0xF4) → utf8StepChar [b] = .inr none)
    (by decide) b0 h

theorem utf8ValidateAux_singleton_eof (idx : Nat) {b0 : BitVec 8}
    (h : 0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xF4) :
    utf8ValidateAux idx [b0] = some { validUpTo := idx, errorLen := none } := by
  unfold utf8ValidateAux
  rw [utf8StepChar_singleton_eof h]

private theorem ite_false_of_not {α : Type} {c : Prop} [Decidable c] (hc : ¬ c) (t e : α) :
    (if c then t else e) = e :=
  ite_eq_right_iff.mpr fun h => absurd h hc

theorem utf8StepChar_invalid_lead {b0 : BitVec 8}
    (h : 0x80 ≤ b0.toNat ∧ ¬ (0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xF4))
    (rest : List (BitVec 8)) :
    utf8StepChar (b0 :: rest) = .inr (some 1) := by
  rcases h with ⟨h80, hnot⟩
  unfold utf8StepChar; dsimp only
  rw [ite_false_of_not (by omega), ite_false_of_not (by omega), ite_false_of_not (by omega),
      ite_false_of_not (by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> omega), ite_false_of_not (by omega),
      ite_false_of_not (by omega), ite_false_of_not (by omega), ite_false_of_not (by omega)]

private def utf8Seg (base : Nat) : List (BitVec 8) :=
  List.ofFn (fun i : Fin 64 => utf8WidthByte (BitVec.ofNat 8 (base + i.val)))

private theorem utf8Seg_length (base : Nat) : (utf8Seg base).length = 64 :=
  List.length_ofFn

private theorem utf8Seg_getElem (base k : Nat) (hk : k < 64) :
    (utf8Seg base)[k]'(by rw [utf8Seg_length]; exact hk) = utf8WidthByte (BitVec.ofNat 8 (base + k)) := by
  unfold utf8Seg
  rw [List.getElem_ofFn]

private theorem utf8_table_decomp :
    lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom.bytes =
      (utf8Seg 0 ++ utf8Seg 64) ++ (utf8Seg 128 ++ utf8Seg 192) := by
  let tbl := lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom.bytes
  let lo := tbl.take 128
  let hi := tbl.drop 128
  have hlo0 : lo.take 64 = utf8Seg 0 := rfl
  have hlo1 : lo.drop 64 = utf8Seg 64 := rfl
  have hhi0 : hi.take 64 = utf8Seg 128 := rfl
  have hhi1 : hi.drop 64 = utf8Seg 192 := rfl
  have hlo : lo = utf8Seg 0 ++ utf8Seg 64 := by
    rw [← hlo0, ← hlo1, List.take_append_drop]
  have hhi : hi = utf8Seg 128 ++ utf8Seg 192 := by
    rw [← hhi0, ← hhi1, List.take_append_drop]
  change tbl = (utf8Seg 0 ++ utf8Seg 64) ++ (utf8Seg 128 ++ utf8Seg 192)
  rw [← hlo, ← hhi]
  exact (List.take_append_drop 128 tbl).symm

theorem utf8_table_length :
    lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom.bytes.length = 256 := by
  rw [utf8_table_decomp, List.length_append, List.length_append, List.length_append,
      utf8Seg_length, utf8Seg_length, utf8Seg_length, utf8Seg_length]

theorem utf8_table_byte (b : BitVec 8) :
    lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom.bytes[b.toNat]'(by rw [utf8_table_length]; exact b.isLt) =
      utf8WidthByte b := by
  have hb := b.isLt
  have hbv_id : BitVec.ofNat 8 b.toNat = b :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb])
  simp only [utf8_table_decomp]
  by_cases h128 : b.toNat < 128
  · rw [List.getElem_append_left (by simp [utf8Seg_length, h128])]
    by_cases h64 : b.toNat < 64
    · rw [List.getElem_append_left (by simp [utf8Seg_length, h64]),
          utf8Seg_getElem 0 b.toNat h64, Nat.zero_add, hbv_id]
    · rw [List.getElem_append_right (by simp [utf8Seg_length]; omega)]
      simp only [utf8Seg_length]
      rw [utf8Seg_getElem 64 (b.toNat - 64) (by omega),
          show 64 + (b.toNat - 64) = b.toNat from by omega, hbv_id]
  · rw [List.getElem_append_right (by simp [utf8Seg_length]; omega)]
    simp only [List.length_append, utf8Seg_length]
    by_cases h192 : b.toNat < 192
    · rw [List.getElem_append_left (by simp [utf8Seg_length]; omega),
          utf8Seg_getElem 128 (b.toNat - (64 + 64)) (by omega),
          show 128 + (b.toNat - (64 + 64)) = b.toNat from by omega, hbv_id]
    · rw [List.getElem_append_right (by simp [utf8Seg_length]; omega)]
      simp only [utf8Seg_length]
      rw [utf8Seg_getElem 192 (b.toNat - (64 + 64) - 64) (by omega),
          show 192 + (b.toNat - (64 + 64) - 64) = b.toNat from by omega, hbv_id]

private theorem byte_getLsbD7_iff (b : BitVec 8) :
    (b.getLsbD 7 == false) = decide (b.toNat < 0x80) :=
  by revert b; exact of_nibble16 (by decide)

theorem byte_lt80_of_getLsbD7_false {b : BitVec 8} (h : b.getLsbD 7 = false) :
    b.toNat < 0x80 := by
  have h1 := byte_getLsbD7_iff b
  rw [h] at h1
  exact of_decide_eq_true h1.symm

theorem byte_ge80_of_getLsbD7_true {b : BitVec 8} (h : b.getLsbD 7 = true) :
    0x80 ≤ b.toNat := by
  have h1 := byte_getLsbD7_iff b
  rw [h] at h1
  have hn : ¬ (b.toNat < 0x80) := of_decide_eq_false h1.symm
  omega

theorem sxtb32_zext64_getLsbD31 (b : BitVec 8) :
    ((b.signExtend 32).zeroExtend 64).getLsbD 31 = b.getLsbD 7 :=
  by revert b; exact of_nibble16 (by decide)

theorem and_ff_sxtb64 (b : BitVec 8) :
    BitVec.zeroExtend 64 (b.signExtend 32) &&& 0xff#64 = b.zeroExtend 64 :=
  by revert b; exact of_nibble16 (by decide)

theorem and_ff_sxtb32 (b : BitVec 8) :
    (b.signExtend 32) &&& 0xff#32 = b.zeroExtend 32 :=
  by revert b; exact of_nibble16 (by decide)

theorem sbfm_zext_byte0 (b : BitVec 8) :
    (Arm64.evalBitfield .W32 .SBFM 0#64 (b.zeroExtend 64) 0 7).truncate 32 = b.signExtend 32 :=
  by revert b; exact of_nibble16 (by decide)

theorem cmn_sxtb_41_le (b : BitVec 8) :
    ConditionHolds .LE (AtomSep.addPState (b.signExtend 32) 0x41#32) = isUtf8Cont b :=
  by revert b; exact of_nibble16 (by decide)

theorem cmn_sxtb_41_gt (b : BitVec 8) :
    ConditionHolds .GT (AtomSep.addPState (b.signExtend 32) 0x41#32) = !isUtf8Cont b :=
  by revert b; exact of_nibble16 (by decide)

theorem cmn_sxtb_40_lt (b : BitVec 8) :
    ConditionHolds .LT (AtomSep.addPState (b.signExtend 32) 0x40#32) = isUtf8Cont b :=
  by revert b; exact of_nibble16 (by decide)

theorem cmn_sxtb_40_ge (b : BitVec 8) :
    ConditionHolds .GE (AtomSep.addPState (b.signExtend 32) 0x40#32) = !isUtf8Cont b :=
  by revert b; exact of_nibble16 (by decide)

theorem cmn_sxtb_61_le (b : BitVec 8) :
    ConditionHolds .LE (AtomSep.addPState (b.signExtend 32) 0x61#32) =
      decide (0x80 ≤ b.toNat ∧ b.toNat ≤ 0x9F) :=
  by revert b; exact of_nibble16 (by decide)

theorem cmn_sxtb_71_le (b : BitVec 8) :
    ConditionHolds .LE (AtomSep.addPState (b.signExtend 32) 0x71#32) =
      decide (0x80 ≤ b.toNat ∧ b.toNat ≤ 0x8F) :=
  by revert b; exact of_nibble16 (by decide)

theorem cond_and_e0_eq_a0 (b : BitVec 8) :
    ConditionHolds .EQ (AtomSep.subPState (b.zeroExtend 32 &&& 0xe0#32) 0xa0#32) =
      decide (0xA0 ≤ b.toNat ∧ b.toNat ≤ 0xBF) :=
  by revert b; exact of_nibble16 (by decide)

theorem cond_sub_90_cc_30 (b : BitVec 8) :
    ConditionHolds .CC (AtomSep.subPState (b.zeroExtend 32 - 0x90#32) 0x30#32) =
      decide (0x90 ≤ b.toNat ∧ b.toNat ≤ 0xBF) :=
  by revert b; exact of_nibble16 (by decide)

theorem cond_sub_e1_cs_c (b : BitVec 8) :
    ConditionHolds .CS (AtomSep.subPState (b.zeroExtend 32 - 0xe1#32) 0xc#32) =
      decide (¬ (0xE1 ≤ b.toNat ∧ b.toNat ≤ 0xEC)) :=
  by revert b; exact of_nibble16 (by decide)

theorem cond_sub_f1_hi_2 (b : BitVec 8) :
    ConditionHolds .HI (AtomSep.subPState (b.zeroExtend 32 - 0xf1#32) 0x2#32) =
      decide (¬ (0xF1 ≤ b.toNat ∧ b.toNat ≤ 0xF3)) :=
  by revert b; exact of_nibble16 (by decide)

theorem cond_and_fe_ne_ee (b : BitVec 8) :
    ConditionHolds .NE (AtomSep.subPState (b.zeroExtend 32 &&& 0xfe#32) 0xee#32) =
      decide (¬ (0xEE ≤ b.toNat ∧ b.toNat ≤ 0xEF)) :=
  by revert b; exact of_nibble16 (by decide)

private theorem getLsbD_word32OfBytesLE_byte_bit7 (bs : List (BitVec 8)) (off : Nat)
    (j : Nat) (hj : j < 4) :
    (word32OfBytesLE bs off).getLsbD (8 * j + 7) = (bs.getD (off + j) 0#8).getLsbD 7 := by
  unfold word32OfBytesLE
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
  · rw [BitVec.getLsbD_append]; rfl
  · rw [BitVec.getLsbD_append, ite_false_of_not (by decide), BitVec.getLsbD_append]; rfl
  · rw [BitVec.getLsbD_append, ite_false_of_not (by decide), BitVec.getLsbD_append,
        ite_false_of_not (by decide), BitVec.getLsbD_append]; rfl
  · rw [BitVec.getLsbD_append, ite_false_of_not (by decide), BitVec.getLsbD_append,
        ite_false_of_not (by decide), BitVec.getLsbD_append, ite_false_of_not (by decide)]

private theorem getLsbD_word64OfBytesLE_byte_bit7 (bs : List (BitVec 8)) (off : Nat)
    (j : Nat) (hj : j < 8) :
    (word64OfBytesLE bs off).getLsbD (8 * j + 7) = (bs.getD (off + j) 0#8).getLsbD 7 := by
  unfold word64OfBytesLE
  by_cases hj4 : j < 4
  · have hlt32 : 8 * j + 7 < 32 := by omega
    simp only [BitVec.getLsbD_append, hlt32, ↓reduceIte]
    exact getLsbD_word32OfBytesLE_byte_bit7 bs off j hj4
  · have hge32 : ¬ (8 * j + 7 < 32) := by omega
    have hsub : 8 * j + 7 - 32 = 8 * (j - 4) + 7 := by omega
    simp only [BitVec.getLsbD_append, hge32, ↓reduceIte, hsub]
    have h := getLsbD_word32OfBytesLE_byte_bit7 bs (off + 4) (j - 4) (by omega)
    have hoff : off + 4 + (j - 4) = off + j := by omega
    rwa [hoff] at h

theorem swar16_all_ascii_of_tst_zero {chunk : List (BitVec 8)}
    (hlen : chunk.length = 16)
    (htst : (((word64OfBytesLE (chunk.drop 8) 0 ||| word64OfBytesLE (chunk.take 8) 0) &&&
      0x8080808080808080#64) == 0#64) = true) :
    ∀ i : Nat, (hi : i < 16) → (chunk[i]'(by omega)).toNat < 0x80 := by
  have hz : (word64OfBytesLE (chunk.drop 8) 0 ||| word64OfBytesLE (chunk.take 8) 0) &&&
      0x8080808080808080#64 = 0#64 := eq_of_beq htst
  intro i hi
  by_cases hi8 : i < 8
  · have hbit := congrArg (·.getLsbD (8 * i + 7)) hz
    have hmask : (0x8080808080808080#64 : BitVec 64).getLsbD (8 * i + 7) = true := by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero, hmask,
      Bool.and_true, Bool.or_eq_false_iff] at hbit
    have hlo := hbit.2
    rw [getLsbD_word64OfBytesLE_byte_bit7 (chunk.take 8) 0 i hi8, Nat.zero_add,
        List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp [hlen]; omega), Option.getD_some,
        List.getElem_take] at hlo
    exact byte_lt80_of_getLsbD7_false hlo
  · obtain ⟨j, rfl⟩ : ∃ j, i = 8 + j := ⟨i - 8, by omega⟩
    have hj8 : j < 8 := by omega
    have hbit := congrArg (·.getLsbD (8 * j + 7)) hz
    have hmask : (0x8080808080808080#64 : BitVec 64).getLsbD (8 * j + 7) = true := by
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero, hmask,
      Bool.and_true, Bool.or_eq_false_iff] at hbit
    have hhi := hbit.1
    rw [getLsbD_word64OfBytesLE_byte_bit7 (chunk.drop 8) 0 j hj8, Nat.zero_add,
        List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp [hlen]; omega), Option.getD_some,
        List.getElem_drop] at hhi
    exact byte_lt80_of_getLsbD7_false hhi

theorem utf8ValidateAux_step_ascii {idx : Nat} {b : BitVec 8} {rest : List (BitVec 8)}
    (h : b.toNat < 0x80) :
    utf8ValidateAux idx (b :: rest) = utf8ValidateAux (idx + 1) rest := by
  conv => lhs; unfold utf8ValidateAux
  simp [utf8StepChar, h]

theorem utf8ValidateAux_advance_ascii (bs : List (BitVec 8)) :
    ∀ (n idx : Nat), idx + n ≤ bs.length →
      (∀ i : Nat, (hi : idx + i < bs.length) → i < n → (bs[idx + i]'hi).toNat < 0x80) →
      utf8ValidateAux idx (bs.drop idx) = utf8ValidateAux (idx + n) (bs.drop (idx + n))
  | 0, idx, _, _ => by simp
  | n + 1, idx, _hle, hall => by
    have hlt : idx < bs.length := by omega
    have hdrop : bs.drop idx = (bs[idx]'hlt) :: bs.drop (idx + 1) :=
      List.drop_eq_getElem_cons hlt
    have hb0 : (bs[idx]'hlt).toNat < 0x80 := by
      simpa using hall 0 (by omega) (by omega)
    rw [hdrop, utf8ValidateAux_step_ascii hb0]
    have hih := utf8ValidateAux_advance_ascii bs n (idx + 1) (by omega) (fun i hi hin => by
      have hi' : idx + (1 + i) < bs.length := by omega
      have heq : (idx + 1) + i = idx + (1 + i) := by omega
      simpa [heq] using hall (1 + i) hi' (by omega))
    have hadd : (idx + 1) + n = idx + (n + 1) := by omega
    rwa [hadd] at hih

@[expose] def fromUtf8X10 (n : Nat) : BitVec 64 :=
  if decide (BitVec.ofNat 64 n < 15#64) then 0#64 else BitVec.ofNat 64 n - 15#64

@[expose] def fromUtf8X11 (slicePtr : BitVec 64) : BitVec 64 :=
  ((slicePtr + 7#64) &&& 0xfffffffffffffff8#64) - slicePtr

theorem idx_add16_le_of_lt_x10 {idx n : Nat} (hn : n < 2 ^ 64) (hidx : idx ≤ n)
    (hlt : idx < (fromUtf8X10 n).toNat) :
    idx + 16 ≤ n := by
  unfold fromUtf8X10 at hlt
  by_cases hn15 : BitVec.ofNat 64 n < 15#64
  · simp [hn15] at hlt
  · simp only [hn15, decide_false, Bool.false_eq_true, ↓reduceIte] at hlt
    have hn_ge15 : 15 ≤ n := by
      simp only [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at hn15
      omega
    have h15_le : (15#64 : BitVec 64) ≤ BitVec.ofNat 64 n := by
      simp only [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
      omega
    rw [BitVec.toNat_sub_of_le h15_le, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at hlt
    have : (15#64 : BitVec 64).toNat = 15 := rfl
    omega

end LibsignalBinary.Proofs.Runtime.Utf8Core
