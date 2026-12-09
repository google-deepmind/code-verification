/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.DslWordCodecProofs  -- proof-setup: allow-public-import

/-! # Word-level memory lemmas (op-call templates, H7). **Not trusted.** -/

public section

set_option autoImplicit false

open MainSecurity (wordsFor unpackWords wordBits writeWords)

namespace Computational.Proofs.WordRAM.Compile.MacroWord.Words

theorem wordsFor_mul {W : Nat} (hW : 0 < W) (n : Nat) : wordsFor W (W * n) = n := by
  unfold wordsFor; simp only [show ¬(W = 0) by omega, ite_false]
  rw [show W * n + W - 1 = (W - 1) + W * n by cases n <;> [simp; (rw [Nat.mul_succ]; omega)],
    Nat.add_mul_div_left _ _ hW, Nat.div_eq_of_lt (by omega), Nat.zero_add]

theorem range_flatMap_eq {W : Nat} (mem : Nat → Nat) (a : Nat) :
    ∀ (ws : List Nat), (∀ i (hi : i < ws.length), mem (a + i) = ws[i]) →
      (List.range ws.length).flatMap (fun i => wordBits W (mem (a + i))) = ws.flatMap (wordBits W)
  | [], _ => rfl
  | _ :: ws, h => by
      rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_cons,
        List.flatMap_map, Nat.add_zero, show mem a = _ from h 0 (Nat.zero_lt_succ _)]
      congr 1
      have ih := range_flatMap_eq (W := W) mem (a + 1) ws fun i hi => by
        simpa only [Nat.add_assoc, Nat.add_comm 1 i, List.getElem_cons_succ] using h (i + 1) (Nat.succ_lt_succ hi)
      rw [← ih]; congr 1; funext i; rw [Nat.add_assoc, Nat.add_comm 1 i]

/-- **Lemma (b).** Reading `W * ws.length` bits at `a`, where the words at `a` are `ws`. -/
theorem unpackWords_list {W : Nat} (hW : 0 < W) (mem : Nat → Nat) (a : Nat) (ws : List Nat)
    (h : ∀ i (hi : i < ws.length), mem (a + i) = ws[i]) :
    unpackWords W mem a (W * ws.length) = ws.flatMap (wordBits W) := by
  unfold unpackWords
  rw [wordsFor_mul hW, range_flatMap_eq mem a ws h, List.take_of_length_le]
  rw [DslWordCodecProofs.flatMap_wordBits_length, Nat.mul_comm]

theorem writeWords_in (mem : Nat → Nat) (a : Nat) (ws : List Nat) (i : Nat) (hi : i < ws.length) :
    writeWords mem a ws (a + i) = ws[i] := by
  simp only [writeWords, Nat.le_add_right, Nat.add_lt_add_left hi, and_self, ite_true,
    Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

theorem writeWords_out (mem : Nat → Nat) (a : Nat) (ws : List Nat) (x : Nat)
    (hx : x < a ∨ a + ws.length ≤ x) : writeWords mem a ws x = mem x := by
  unfold writeWords; split <;> [omega; rfl]

end Computational.Proofs.WordRAM.Compile.MacroWord.Words
