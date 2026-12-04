/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW -- proof-setup: allow-public-import

/-!
# Packed bit streams: field reader, field writer (lane L1c, pure part)

Untrusted. Bit-level arithmetic behind the macro-free bit-stream templates (`copyBits`):

* `sb w mem a i`: bit `i` of the little-endian stream of `w`-bit words at `a` (only the low `w`
  bits of each word count, as in `unpackWords`);
* `rdVal`: the `k`-bit field at bit offset `r` of the word pair `(x0, x1)`, computed without
  `w`-bit overflow even when the words carry junk above bit `w`;
* `memW`: append a `k`-bit field `g` at stream position `P` (two stores, branch-free), with the
  writer invariant `mem (d + P / w) < 2 ^ (P % w)` (bits at and above the cursor are clear).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.BitStream

open _root_.MainSecurity (Fits unpackWords wordsFor)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (unpackWords_length_eq
  unpackWords_getElem and_two_pow_sub_one)

/-! ## 1. Stream bits -/

/-- Bit `i` of the packed little-endian `w`-bit word stream at `a`. -/
@[expose] def sb (w : Nat) (mem : Nat → Nat) (a i : Nat) : Bool :=
  (mem (a + i / w)).testBit (i % w)

theorem unpackWords_eq_iff_sb {w : Nat} (hw : 0 < w) (mem : Nat → Nat) (a : Nat)
    (bs : List Bool) :
    unpackWords w mem a bs.length = bs ↔ ∀ i (hi : i < bs.length), sb w mem a i = bs[i] := by
  constructor
  · intro h i hi
    have := unpackWords_getElem hw mem a bs.length i hi
    simp only [h] at this
    rw [this]; rfl
  · intro h
    apply List.ext_getElem (unpackWords_length_eq hw mem a bs.length)
    intro i h1 h2
    rw [unpackWords_getElem hw mem a bs.length i h2]
    exact h i h2

/-- `n = q * w + r` with `r < w` determines `n / w` and `n % w`. -/
theorem divmod_of_eq {n w q r : Nat} (hw : 0 < w) (hr : r < w) (h : n = q * w + r) :
    n / w = q ∧ n % w = r := by
  subst h
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt hr, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

theorem testBit_false_of_lt_pow {x R j : Nat} (h : x < 2 ^ R) (hj : R ≤ j) :
    x.testBit j = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) hj))

/-! ## 2. Field reader -/

/-- The `k`-bit field starting at bit `r` of `x0` (continuing into `x1`), in the exact form the
machine computes it without `w`-bit overflow: `x0` is masked to `w` bits before the shift, only the
needed `k + r - w` low bits of `x1` are kept, and the final mask `2 ^ k - 1` is formed as
`(2 ^ w - 1) >>> (w - k)`. -/
@[expose] def rdVal (w x0 x1 r k : Nat) : Nat :=
  (((x0 &&& (2 ^ w - 1)) >>> r) ||| ((x1 &&& (2 ^ (k + r - w) - 1)) <<< (w - r))) &&&
    ((2 ^ w - 1) >>> (w - k))

theorem mask_shr {w k : Nat} (hk : k ≤ w) : (2 ^ w - 1) >>> (w - k) = 2 ^ k - 1 := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
  by_cases h : t < k
  · simp [h, show w - k + t < w by omega]
  · simp [h, show ¬ (w - k + t < w) by omega]

theorem rdVal_testBit {w x0 x1 r k t : Nat} (hr : r < w) (hk : k ≤ w) (ht : t < k) :
    (rdVal w x0 x1 r k).testBit t =
      if r + t < w then x0.testBit (r + t) else x1.testBit (r + t - w) := by
  unfold rdVal
  rw [mask_shr hk, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_or,
    Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftLeft]
  simp only [ht, decide_true, Bool.and_true]
  by_cases h : r + t < w
  · simp only [h, decide_true, Bool.and_true, ite_true]
    have : ¬ (t ≥ w - r) := by omega
    simp [this]
  · simp only [h, decide_false, Bool.and_false, Bool.false_or, ite_false]
    have h1 : t ≥ w - r := by omega
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
    have h3 : t - (w - r) = r + t - w := by omega
    have h4 : r + t - w < k + r - w := by omega
    simp [h1, h3, h4]

theorem rdVal_lt {w : Nat} (x0 x1 r k : Nat) (hk : k ≤ w) : rdVal w x0 x1 r k < 2 ^ k := by
  unfold rdVal
  rw [mask_shr hk, and_two_pow_sub_one]
  exact Nat.mod_lt _ (Nat.two_pow_pos k)

/-- Reading the field at stream position `p`: bit `t < k` is stream bit `p + t`. -/
theorem rdVal_sb {w : Nat} (hw : 0 < w) (mem : Nat → Nat) (a p k t : Nat) (hk : k ≤ w)
    (ht : t < k) :
    (rdVal w (mem (a + p / w)) (mem (a + p / w + 1)) (p % w) k).testBit t = sb w mem a (p + t) := by
  rw [rdVal_testBit (Nat.mod_lt p hw) hk ht]
  have hdm := Nat.div_add_mod p w
  unfold sb
  split
  · rename_i h
    obtain ⟨h1, h2⟩ := divmod_of_eq (n := p + t) (q := p / w) (r := p % w + t) hw h
      (by rw [Nat.mul_comm]; omega)
    rw [h1, h2]
  · rename_i h
    obtain ⟨h1, h2⟩ := divmod_of_eq (n := p + t) (q := p / w + 1) (r := p % w + t - w) hw
      (by have := Nat.mod_lt p hw; omega) (by rw [Nat.add_mul, Nat.mul_comm]; omega)
    rw [h1, h2, Nat.add_assoc]

/-! ## 3. Field writer -/

/-- High part of a field written at word offset `R`: the bits that spill into the next word. -/
@[expose] def wrHi (w R g : Nat) : Nat := g >>> (w - R)

/-- Low part of a field written at word offset `R`: `g mod 2 ^ (w - R)`. -/
@[expose] def wrLo (w R g : Nat) : Nat := g - (g >>> (w - R) <<< (w - R))

theorem wrLo_eq (w R g : Nat) : wrLo w R g = g % 2 ^ (w - R) := by
  unfold wrLo
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mod_eq_sub_mul_div, Nat.mul_comm]

/-- Memory after appending field `g` at stream position `P` of the stream at `d`. -/
@[expose] def memW (w : Nat) (mem : Nat → Nat) (d P g : Nat) : Nat → Nat :=
  Function.update (Function.update mem (d + P / w)
      (mem (d + P / w) ||| (wrLo w (P % w) g <<< (P % w))))
    (d + P / w + 1) (wrHi w (P % w) g)

theorem memW_other {w : Nat} (mem : Nat → Nat) (d P g x : Nat) (h0 : x ≠ d + P / w)
    (h1 : x ≠ d + P / w + 1) : memW w mem d P g x = mem x := by
  unfold memW
  rw [Function.update_of_ne h1, Function.update_of_ne h0]

theorem memW_lo_word {w : Nat} (mem : Nat → Nat) (d P g : Nat) :
    memW w mem d P g (d + P / w) = mem (d + P / w) ||| (wrLo w (P % w) g <<< (P % w)) := by
  unfold memW
  rw [Function.update_of_ne (by omega), Function.update_self]

theorem memW_hi_word {w : Nat} (mem : Nat → Nat) (d P g : Nat) :
    memW w mem d P g (d + P / w + 1) = wrHi w (P % w) g := by
  unfold memW
  rw [Function.update_self]

/-- Old stream bits below the cursor are preserved. -/
theorem sb_memW_lt {w : Nat} (_hw : 0 < w) (mem : Nat → Nat) (d P g i : Nat) (hi : i < P) :
    sb w (memW w mem d P g) d i = sb w mem d i := by
  unfold sb
  have hq : i / w ≤ P / w := Nat.div_le_div_right (le_of_lt hi)
  rcases Nat.lt_or_ge (i / w) (P / w) with h | h
  · rw [memW_other mem d P g _ (by omega) (by omega)]
  · have he : i / w = P / w := le_antisymm hq h
    have hr : i % w < P % w := by
      have := Nat.div_add_mod i w; have := Nat.div_add_mod P w
      rw [he] at *; omega
    rw [he, memW_lo_word, Nat.testBit_or, Nat.testBit_shiftLeft]
    have : ¬ (i % w ≥ P % w) := by omega
    simp [this]

/-- The appended field's bits. -/
theorem sb_memW_new {w : Nat} (hw : 0 < w) (mem : Nat → Nat) (d P g t : Nat)
    (hinv : mem (d + P / w) < 2 ^ (P % w)) :
    sb w (memW w mem d P g) d (P + t) = (if P % w + t < 2 * w then g.testBit t else
      sb w (memW w mem d P g) d (P + t)) := by
  split
  · rename_i hlt
    unfold sb
    have hdm := Nat.div_add_mod P w
    have hR := Nat.mod_lt P hw
    by_cases h : P % w + t < w
    · obtain ⟨h1, h2⟩ := divmod_of_eq (n := P + t) (q := P / w) (r := P % w + t) hw h
        (by rw [Nat.mul_comm]; omega)
      rw [h1, h2, memW_lo_word, Nat.testBit_or, Nat.testBit_shiftLeft, wrLo_eq,
        Nat.testBit_mod_two_pow, testBit_false_of_lt_pow hinv (by omega)]
      have e1 : P % w + t - P % w = t := by omega
      have e2 : t < w - P % w := by omega
      simp [e1, e2]
    · obtain ⟨h1, h2⟩ := divmod_of_eq (n := P + t) (q := P / w + 1) (r := P % w + t - w) hw
        (by omega) (by rw [Nat.add_mul, Nat.mul_comm]; omega)
      rw [h1, h2, ← Nat.add_assoc, memW_hi_word, wrHi, Nat.testBit_shiftRight]
      congr 1; omega
  · rfl

theorem sb_memW_field {w : Nat} (hw : 0 < w) (mem : Nat → Nat) (d P g t : Nat) (ht : t < w)
    (hinv : mem (d + P / w) < 2 ^ (P % w)) :
    sb w (memW w mem d P g) d (P + t) = g.testBit t := by
  have := sb_memW_new hw mem d P g t hinv
  have h2 : P % w + t < 2 * w := by have := Nat.mod_lt P hw; omega
  simp only [h2, ite_true] at this
  exact this

/-- The writer invariant is re-established after appending a `k`-bit field (`k ≤ w`). -/
theorem memW_inv {w : Nat} (hw : 0 < w) (mem : Nat → Nat) (d P g k : Nat) (hk : k ≤ w)
    (hg : g < 2 ^ k) (hinv : mem (d + P / w) < 2 ^ (P % w)) :
    memW w mem d P g (d + (P + k) / w) < 2 ^ ((P + k) % w) := by
  have hdm := Nat.div_add_mod P w
  have hR := Nat.mod_lt P hw
  by_cases h : P % w + k < w
  · obtain ⟨h1, h2⟩ := divmod_of_eq (n := P + k) (q := P / w) (r := P % w + k) hw h
      (by rw [Nat.mul_comm]; omega)
    rw [h1, h2, memW_lo_word]
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le hinv (Nat.pow_le_pow_right (by norm_num) (by omega))
    · rw [Nat.shiftLeft_eq, wrLo_eq, Nat.pow_add, Nat.mul_comm (2 ^ (P % w))]
      apply Nat.mul_lt_mul_of_pos_right _ (Nat.two_pow_pos _)
      exact lt_of_le_of_lt (Nat.mod_le _ _) hg
  · obtain ⟨h1, h2⟩ := divmod_of_eq (n := P + k) (q := P / w + 1) (r := P % w + k - w) hw
      (by omega) (by rw [Nat.add_mul, Nat.mul_comm]; omega)
    rw [h1, h2, ← Nat.add_assoc, memW_hi_word, wrHi, Nat.shiftRight_eq_div_pow]
    apply Nat.div_lt_of_lt_mul
    rw [← Nat.pow_add]
    exact lt_of_lt_of_le hg (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- Fits facts for the writer's intermediate values. -/
theorem wr_fits {w : Nat} (_hw : 0 < w) (R g k old : Nat) (hR : R < w) (hk : k ≤ w)
    (hg : g < 2 ^ k) (hold : old < 2 ^ R) :
    wrHi w R g < 2 ^ w ∧ (wrHi w R g <<< (w - R)) ≤ g ∧ wrLo w R g < 2 ^ w ∧
      wrLo w R g <<< R < 2 ^ w ∧ (old ||| (wrLo w R g <<< R)) < 2 ^ w := by
  have hgw : g < 2 ^ w := lt_of_lt_of_le hg (Nat.pow_le_pow_right (by norm_num) hk)
  have hhi : (wrHi w R g <<< (w - R)) ≤ g := by
    unfold wrHi; rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; exact Nat.div_mul_le_self _ _
  have hlo : wrLo w R g < 2 ^ (w - R) := by rw [wrLo_eq]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hlos : wrLo w R g <<< R < 2 ^ w := by
    rw [Nat.shiftLeft_eq]
    calc wrLo w R g * 2 ^ R < 2 ^ (w - R) * 2 ^ R :=
          Nat.mul_lt_mul_of_pos_right hlo (Nat.two_pow_pos R)
      _ = 2 ^ w := by rw [← Nat.pow_add, Nat.sub_add_cancel (le_of_lt hR)]
  refine ⟨lt_of_le_of_lt (by unfold wrHi; exact Nat.shiftRight_le _ _) hgw, hhi,
    lt_of_le_of_lt (by unfold wrLo; exact Nat.sub_le _ _) hgw, hlos, ?_⟩
  exact Nat.or_lt_two_pow (lt_of_lt_of_le hold (Nat.pow_le_pow_right (by norm_num) (le_of_lt hR)))
    hlos

end Computational.Proofs.WordRAM.Compile.Templates.BitStream
