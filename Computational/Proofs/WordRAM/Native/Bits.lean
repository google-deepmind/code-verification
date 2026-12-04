/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Native.Code  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.QueryG  -- proof-setup: allow-public-import

/-!
# Native bit codecs: the bit-stream predicate `BitsAt` (NativeDes)

**Not trusted.** Facts about `Code.BitsAt`:
* `bitsAt_zero_iff`: `BitsAt w mem a 0 bs ↔ unpackWords w mem a |bs| = bs`;
* `bitsAt_of_packBits`: packed words at `a` give `BitsAt` at bit offset `0`, and
  `bitsAt_of_packBits_append` gives it at offset `|pre|` for the suffix;
* splitting lemmas (`bitsAt_append`, `bitsAt_cons`), memory congruence (`bitsAt_congr`);
* `packBits_length_le'` (`|packBits w bs| ≤ |bs|`) and the bit-extraction identity used by `rdBit`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Native.Bits

open _root_.MainSecurity (packBits unpackWords wordsFor writeWords)
open Computational.Proofs.WordRAM.Compile.SpecG (WordsAt)
open Computational.Proofs.WordRAM.Native.Code (BitsAt)

variable {w : Nat}

/-- `BitsAt` splits along `++`. -/
theorem bitsAt_append {mem : Nat → Nat} {a off : Nat} {xs ys : List Bool} :
    BitsAt w mem a off (xs ++ ys) ↔ BitsAt w mem a off xs ∧ BitsAt w mem a (off + xs.length) ys := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have := h i (by simp; omega)
      rwa [List.getElem_append_left hi] at this
    · have := h (xs.length + i) (by simp; omega)
      rw [List.getElem_append_right (by omega)] at this
      simpa [Nat.add_assoc] using this
  · rintro ⟨h1, h2⟩ i hi
    by_cases hlt : i < xs.length
    · rw [List.getElem_append_left hlt]; exact h1 i hlt
    · rw [List.getElem_append_right (by omega)]
      have := h2 (i - xs.length) (by simp at hi; omega)
      rwa [show off + xs.length + (i - xs.length) = off + i by omega] at this

/-- `BitsAt` only reads the words `a + off / w ..` up to `a + (off + |bs| - 1) / w`. -/
theorem bitsAt_congr {mem mem' : Nat → Nat} {a off : Nat} {bs : List Bool}
    (hm : ∀ j, off / w ≤ j → j * w < off + bs.length → mem' (a + j) = mem (a + j))
    (h : BitsAt w mem a off bs) : BitsAt w mem' a off bs := by
  intro i hi
  rcases Nat.eq_zero_or_pos w with hw | hw
  · subst hw
    have e := hm 0 (by simp) (by simp; omega)
    have hi' := h i hi
    simp only [Nat.div_zero, Nat.add_zero, Nat.mod_zero] at e hi' ⊢
    rw [e]; exact hi'
  rw [hm ((off + i) / w) (Nat.div_le_div_right (by omega))
    (lt_of_le_of_lt (Nat.div_mul_le_self _ _) (by omega))]
  exact h i hi

/-- At bit offset `0`, `BitsAt` is exactly the `unpackWords` round trip. -/
theorem bitsAt_zero_iff (hw : 0 < w) (mem : Nat → Nat) (a : Nat) (bs : List Bool) :
    BitsAt w mem a 0 bs ↔ unpackWords w mem a bs.length = bs := by
  open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (unpackWords_getElem
    unpackWords_length_eq) in
  constructor
  · intro h
    apply List.ext_getElem (unpackWords_length_eq hw _ _ _)
    intro i h1 h2
    rw [unpackWords_getElem hw mem a _ i h2]
    simpa using h i h2
  · intro h i hi
    have := unpackWords_getElem hw mem a bs.length i hi
    simp only [Nat.zero_add]
    rw [← this]
    simp only [h]

/-- Packed words at `a` give the bits at offset `0`. -/
theorem bitsAt_of_packBits (hw : 0 < w) {mem : Nat → Nat} {a : Nat} {bs : List Bool}
    (h : WordsAt mem a (packBits w bs)) : BitsAt w mem a 0 bs := by
  open Computational.Proofs.WordRAM.Compile.Prims (unpackWords_congr) in
  open Computational.Proofs.WordRAM.Compile.QueryG (unpackWords_writeWords_packBits) in
  rw [bitsAt_zero_iff hw]
  have hl := Computational.Proofs.WordRAM.DslWordCodecProofs.packBits_length hw bs
  refine (unpackWords_congr w a bs.length fun j hj => ?_).trans
    (unpackWords_writeWords_packBits hw mem a bs)
  have hj' : j < (packBits w bs).length := by rw [hl]; exact hj
  simp only [writeWords, show a ≤ a + j by omega, show a + j < a + (packBits w bs).length by omega,
    and_self, ite_true, Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hj', Option.getD_some]
  exact h j hj'

/-- Packed words of `pre ++ bs` at `a` give `bs` at bit offset `|pre|`. -/
theorem bitsAt_of_packBits_append (hw : 0 < w) {mem : Nat → Nat} {a : Nat} {pre bs : List Bool}
    (h : WordsAt mem a (packBits w (pre ++ bs))) : BitsAt w mem a pre.length bs := by
  have := (bitsAt_append.mp (bitsAt_of_packBits hw h)).2
  simpa using this

theorem packBits_length_le' (hw : 0 < w) (bs : List Bool) : (packBits w bs).length ≤ bs.length :=
  Computational.Proofs.WordRAM.DslWordCodecProofs.packBits_length_le hw bs

/-- The bit extraction of `rdBit`: `(x &&& 2 ^ k) / 2 ^ k` is bit `k` of `x`. -/
theorem and_two_pow_div (x k : Nat) : (x &&& 2 ^ k) / 2 ^ k = if x.testBit k then 1 else 0 := by
  have h : x &&& 2 ^ k = if x.testBit k then 2 ^ k else 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow]
    by_cases hik : k = i
    · subst hik; cases x.testBit k <;> simp
    · split <;> simp [hik]
  rw [h]
  split
  · exact Nat.div_self (Nat.two_pow_pos k)
  · simp

end Computational.Proofs.WordRAM.Native.Bits
