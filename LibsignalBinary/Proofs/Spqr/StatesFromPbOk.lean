/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `States::from_pb` Pure `readSlice` / `writeSlice` Helpers (`StatesFromPbOk`)

Pure byte-slice reduction lemmas for the shared `Ok` epilogue (`0x26d0..0x2804`) in
`LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbOk

open Arm64
open AtomSep.Pure (readSlice writeSlice readSlice_length)

/-! ## 1. Pure `readSlice` / `writeSlice` Reduction Lemmas for `0x26d0..0x2804` -/

theorem leBytes64_word64_readSlice8 (bs : List (BitVec 8)) (off : Nat) (h : off + 8 ≤ bs.length) :
    leBytes64 (word64OfBytesLE (readSlice bs off 8) 0) = readSlice bs off 8 := by
  have hlen : (readSlice bs off 8).length = 8 := readSlice_length h
  rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega)]
  simp [List.take_of_length_le (Nat.le_of_eq hlen)]

theorem leBytes128_word128_readSlice16 (bs : List (BitVec 8)) (off : Nat) (h : off + 16 ≤ bs.length) :
    leBytes128 (word128OfBytesLE (readSlice bs off 16) 0) = readSlice bs off 16 := by
  have hlen : (readSlice bs off 16).length = 16 := readSlice_length h
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]
  simp [List.take_of_length_le (Nat.le_of_eq hlen)]

theorem readSlice_adj_append (bs : List (BitVec 8)) (off m n : Nat)
    (h : off + m + n ≤ bs.length) :
    readSlice bs off m ++ readSlice bs (off + m) n = readSlice bs off (m + n) := by
  unfold readSlice
  have hd : bs.drop (off + m) = (bs.drop off).drop m := by
    rw [List.drop_drop, Nat.add_comm]
  rw [hd, ← List.take_append_drop m (List.drop off bs)]
  have htm : ((List.drop off bs).take m).length = m := by simp [List.length_take]; omega
  rw [List.take_append_of_le_length (by omega), List.take_append, htm]
  simp

private theorem eq_list8 {α : Type} {xs : List α} (h : xs.length = 8) :
    ∃ x0 x1 x2 x3 x4 x5 x6 x7, xs = [x0, x1, x2, x3, x4, x5, x6, x7] := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try simp at h
  exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, rfl⟩

private theorem eq_list16 {α : Type} {xs : List α} (h : xs.length = 16) :
    ∃ a b, a.length = 8 ∧ b.length = 8 ∧ xs = a ++ b := by
  refine ⟨xs.take 8, xs.drop 8, ?_, ?_, (List.take_append_drop 8 xs).symm⟩
  · simp [List.length_take, h]
  · simp [List.length_drop, h]

private theorem word128OfBytesLE_append_16 (xs ys : List (BitVec 8)) (h : xs.length = 16) :
    word128OfBytesLE (xs ++ ys) 0 = word128OfBytesLE xs 0 ∧
      word128OfBytesLE (xs ++ ys) 16 = word128OfBytesLE ys 0 := by
  obtain ⟨a, b, ha, hb, rfl⟩ := eq_list16 h
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl⟩ := eq_list8 ha
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩ := eq_list8 hb
  exact ⟨rfl, rfl⟩

theorem leBytes128_word128_readSlice32_lo (bs : List (BitVec 8)) (off : Nat)
    (h : off + 32 ≤ bs.length) :
    leBytes128 (word128OfBytesLE (readSlice bs off 32) 0) = readSlice bs off 16 := by
  rw [← readSlice_adj_append bs off 16 16 (by omega),
    (word128OfBytesLE_append_16 _ _ (readSlice_length (by omega))).1,
    leBytes128_word128_readSlice16 bs off (by omega)]

theorem leBytes128_word128_readSlice32_hi (bs : List (BitVec 8)) (off : Nat)
    (h : off + 32 ≤ bs.length) :
    leBytes128 (word128OfBytesLE (readSlice bs off 32) 16) = readSlice bs (off + 16) 16 := by
  rw [← readSlice_adj_append bs off 16 16 (by omega),
    (word128OfBytesLE_append_16 _ _ (readSlice_length (by omega))).2,
    leBytes128_word128_readSlice16 bs (off + 16) (by omega)]

theorem truncate8_word32_exact4 (b4 : List (BitVec 8)) (h : b4.length = 4) :
    (BitVec.zeroExtend 64 (word32OfBytesLE b4 0)).truncate 8 = b4.getD 0 0#8 := by
  rcases b4 with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | _⟩⟩⟩⟩ <;> try simp at h
  have hle : leBytes32 (word32OfBytesLE [c0, c1, c2, c3] 0) = [c0, c1, c2, c3] := by
    rw [AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [c0, c1, c2, c3]) (by simp)]; rfl
  have h0 : (leBytes32 (word32OfBytesLE [c0, c1, c2, c3] 0))[0]? = some c0 := by rw [hle]; rfl
  have hex : (leBytes32 (word32OfBytesLE [c0, c1, c2, c3] 0))[0]? =
      some ((word32OfBytesLE [c0, c1, c2, c3] 0).truncate 8) := rfl
  have heq : (word32OfBytesLE [c0, c1, c2, c3] 0).truncate 8 = c0 := Option.some.inj (hex.symm.trans h0)
  have htr : (BitVec.zeroExtend 64 (word32OfBytesLE [c0, c1, c2, c3] 0)).truncate 8 =
      (word32OfBytesLE [c0, c1, c2, c3] 0).truncate 8 := by bv_omega
  rw [htr, heq]; rfl

theorem x28_bytes7_eq (w : BitVec 64) :
    leBytes32 (w.truncate 32) ++ leBytes16 ((w >>> 32).truncate 16) ++ [((w >>> 48).truncate 8)] =
      (leBytes64 w).take 7 := by
  simp only [leBytes32, leBytes16, leBytes64, List.take, List.cons_append, List.nil_append,
    List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext i hi; simp [← Nat.add_assoc, show 8 + i < 16 by omega]; try omega)

theorem ws_split_at15 (p16 b7 w8 : List (BitVec 8))
    (hp16 : p16.length = 16) (hb7 : b7.length = 7) (hw8 : w8.length = 8) :
    writeSlice p16 15 (readSlice w8 0 1) ++ writeSlice b7 0 (readSlice w8 1 7) =
      p16.take 15 ++ w8 := by
  have hr1 : (readSlice w8 0 1).length = 1 := readSlice_length (by omega)
  have hr7 : (readSlice w8 1 7).length = 7 := readSlice_length (by omega)
  have hwa : writeSlice p16 15 (readSlice w8 0 1) = p16.take 15 ++ readSlice w8 0 1 := by
    unfold writeSlice
    rw [hr1, List.drop_eq_nil_of_le (by omega), List.append_nil]
  have hwb : writeSlice b7 0 (readSlice w8 1 7) = readSlice w8 1 7 := by
    unfold writeSlice
    rw [List.take_zero, List.nil_append, Nat.zero_add, hr7,
      List.drop_eq_nil_of_le (by omega), List.append_nil]
  have hread : readSlice w8 0 1 ++ readSlice w8 1 7 = w8 := by
    rw [readSlice_adj_append w8 0 1 7 (by omega)]
    unfold readSlice
    rw [List.drop_zero, List.take_of_length_le (by omega)]
  rw [hwa, hwb, List.append_assoc, hread]

end LibsignalBinary.Proofs.Spqr.StatesFromPbOk
