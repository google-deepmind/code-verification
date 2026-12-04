/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.DslWordCodecProofs  -- proof-setup: allow-public-import

/-!
# Word-level memory lemmas (op-call templates, H7)

**Not trusted.**

* `wordsFor_mul`: `wordsFor W (W * n) = n` for `0 < W`.
* `unpackWords_full` (**lemma (b)**): reading `W * n` bits at `a` is the concatenation of the
  `W`-bit expansions of the `n` words `mem a, …, mem (a + n - 1)`; with `unpackWords_list`, if those
  words are the list `ws` it is `ws.flatMap (wordBits W)`. No word needs to fit.
* `writeWords_*`: reading back a `writeWords` block and its frame.
* `packBits_natToBits_lt`: the limbs of a fitting `n` are `[]` (for `0`) or `[n]`.
-/

public section

set_option autoImplicit false

open MainSecurity (wordsFor unpackWords wordBits writeWords packBits natToBits bitsToNat)

namespace Computational.Proofs.WordRAM.Compile.MacroWord.Words


theorem wordsFor_mul {W : Nat} (hW : 0 < W) (n : Nat) : wordsFor W (W * n) = n := by
  unfold wordsFor
  simp only [show ¬(W = 0) by omega, ite_false]
  have : W * n + W - 1 = (W - 1) + W * n := by
    cases n with
    | zero => simp
    | succ n => rw [Nat.mul_succ]; omega
  rw [this, Nat.add_mul_div_left _ _ hW, Nat.div_eq_of_lt (by omega)]
  simp

theorem range_flatMap_eq {W : Nat} (mem : Nat → Nat) (a : Nat) :
    ∀ (ws : List Nat), (∀ i (hi : i < ws.length), mem (a + i) = ws[i]) →
      (List.range ws.length).flatMap (fun i => wordBits W (mem (a + i))) = ws.flatMap (wordBits W)
  | [], _ => by simp
  | x :: ws, h => by
      rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_cons,
        List.flatMap_map]
      have h0 := h 0 (by simp)
      simp only [Nat.add_zero, List.getElem_cons_zero] at h0
      rw [Nat.add_zero, h0]
      congr 1
      have := range_flatMap_eq (W := W) mem (a + 1) ws (fun i hi => by
        have := h (i + 1) (by simp; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using this)
      rw [← this]
      congr 1
      funext i
      rw [Nat.add_assoc, Nat.add_comm 1 i]

/-- **Lemma (b).** Reading `W * ws.length` bits at `a`, where the words at `a` are `ws`. -/
theorem unpackWords_list {W : Nat} (hW : 0 < W) (mem : Nat → Nat) (a : Nat) (ws : List Nat)
    (h : ∀ i (hi : i < ws.length), mem (a + i) = ws[i]) :
    unpackWords W mem a (W * ws.length) = ws.flatMap (wordBits W) := by
  unfold unpackWords
  rw [wordsFor_mul hW, range_flatMap_eq mem a ws h, List.take_of_length_le]
  rw [DslWordCodecProofs.flatMap_wordBits_length, Nat.mul_comm]

theorem writeWords_in (mem : Nat → Nat) (a : Nat) (ws : List Nat) (i : Nat) (hi : i < ws.length) :
    writeWords mem a ws (a + i) = ws[i] := by
  simp [writeWords, hi, List.getD_eq_getElem?_getD]

theorem writeWords_out (mem : Nat → Nat) (a : Nat) (ws : List Nat) (x : Nat)
    (hx : x < a ∨ a + ws.length ≤ x) : writeWords mem a ws x = mem x := by
  unfold writeWords
  split
  · omega
  · rfl

theorem packBitsAux_nil (W : Nat) : ∀ k, MainSecurity.packBitsAux W k [] = []
  | 0 => rfl
  | _ + 1 => rfl

theorem packBitsAux_one (W : Nat) (bs : List Bool) (hb : bs ≠ []) (hl : bs.length ≤ W) :
    MainSecurity.packBitsAux W 1 bs = [bitsToNat bs] := by
  cases bs with
  | nil => exact absurd rfl hb
  | cons b bs =>
      simp [MainSecurity.packBitsAux, List.take_of_length_le hl]

/-- The limbs of a fitting natural number. -/
theorem packBits_natToBits_lt {W n : Nat} (hW : 0 < W) (hn : n < 2 ^ W) :
    packBits W (natToBits n) = if n = 0 then [] else [n] := by
  split
  · subst n; simp [packBits, natToBits, packBitsAux_nil]
  · rename_i h0
    have hl := DslWordCodecProofs.natToBits_length_le_of_lt W n hn
    have hne : natToBits n ≠ [] := by
      intro he
      have := Computational.Proofs.MainSecurity.BitCodecProofs.bitsToNat_natToBits n
      rw [he] at this; simp [bitsToNat] at this; omega
    have hpos : 0 < (natToBits n).length := List.length_pos_iff.2 hne
    have hw1 : wordsFor W (natToBits n).length = 1 := by
      unfold wordsFor
      simp only [show ¬(W = 0) by omega, ite_false]
      refine Nat.div_eq_of_lt_le ?_ ?_ <;> omega
    unfold packBits
    rw [hw1, packBitsAux_one W _ hne hl, Computational.Proofs.MainSecurity.BitCodecProofs.bitsToNat_natToBits]

end Computational.Proofs.WordRAM.Compile.MacroWord.Words
