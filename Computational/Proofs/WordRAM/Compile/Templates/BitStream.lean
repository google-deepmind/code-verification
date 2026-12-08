/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW -- proof-setup: allow-public-import

/-! # Packed bit streams: field reader and writer (lane L1c, pure part) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.BitStream

open _root_.MainSecurity (unpackWords)
open Templates.BlobEqW (unpackWords_length_eq unpackWords_getElem and_two_pow_sub_one)

@[expose] def sb (w : Nat) (mem : Nat → Nat) (a i : Nat) : Bool := (mem (a + i / w)).testBit (i % w)

theorem unpackWords_eq_iff_sb {w : Nat} (hw : 0 < w) (mem : Nat → Nat) (a : Nat) (bs : List Bool) :
    unpackWords w mem a bs.length = bs ↔ ∀ i (hi : i < bs.length), sb w mem a i = bs[i] :=
  ⟨fun h i hi => by have := unpackWords_getElem hw mem a bs.length i hi; simp only [h] at this; rw [this]; rfl,
   fun h => List.ext_getElem (unpackWords_length_eq hw mem a bs.length) fun i _ h2 => by
     rw [unpackWords_getElem hw mem a bs.length i h2]; exact h i h2⟩

theorem divmod_of_eq {n w q r : Nat} (hw : 0 < w) (hr : r < w) (h : n = q * w + r) : n / w = q ∧ n % w = r := by
  subst h
  exact ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt hr, Nat.zero_add],
    by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]⟩

private theorem divmod_add_lt {w p t : Nat} (hw : 0 < w) (h : p % w + t < w) :
    (p + t) / w = p / w ∧ (p + t) % w = p % w + t :=
  divmod_of_eq hw h (by have := Nat.div_add_mod p w; rw [Nat.mul_comm]; omega)

private theorem divmod_add_ge {w p t : Nat} (hw : 0 < w) (ht : t ≤ w) (h : ¬ p % w + t < w) :
    (p + t) / w = p / w + 1 ∧ (p + t) % w = p % w + t - w :=
  divmod_of_eq hw (by have := Nat.mod_lt p hw; omega)
    (by have := Nat.div_add_mod p w; rw [Nat.add_mul, Nat.mul_comm]; omega)

theorem testBit_false_of_lt_pow {x R j : Nat} (h : x < 2 ^ R) (hj : R ≤ j) : x.testBit j = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) hj))

@[expose] def rdVal (w x0 x1 r k : Nat) : Nat :=
  (((x0 &&& (2 ^ w - 1)) >>> r) ||| ((x1 &&& (2 ^ (k + r - w) - 1)) <<< (w - r))) &&& ((2 ^ w - 1) >>> (w - k))

theorem mask_shr {w k : Nat} (hk : k ≤ w) : (2 ^ w - 1) >>> (w - k) = 2 ^ k - 1 :=
  Nat.eq_of_testBit_eq fun t => by
    rw [Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
    by_cases h : t < k <;> simp [h, show (w - k + t < w ↔ t < k) by omega]

theorem rdVal_testBit {w x0 x1 r k t : Nat} (hr : r < w) (hk : k ≤ w) (ht : t < k) :
    (rdVal w x0 x1 r k).testBit t = if r + t < w then x0.testBit (r + t) else x1.testBit (r + t - w) := by
  unfold rdVal; rw [mask_shr hk, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_or,
    Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftLeft]
  simp only [ht, decide_true, Bool.and_true]
  by_cases h : r + t < w
  · simp [h, show ¬ (t ≥ w - r) by omega]
  · simp only [h, decide_false, Bool.and_false, Bool.false_or, ite_false]; rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
    simp [show t ≥ w - r by omega, show t - (w - r) = r + t - w by omega, show r + t - w < k + r - w by omega]

theorem rdVal_lt {w : Nat} (x0 x1 r k : Nat) (hk : k ≤ w) : rdVal w x0 x1 r k < 2 ^ k := by
  unfold rdVal; rw [mask_shr hk, and_two_pow_sub_one]; exact Nat.mod_lt _ (Nat.two_pow_pos k)

theorem rdVal_sb {w : Nat} (hw : 0 < w) (mem : Nat → Nat) (a p k t : Nat) (hk : k ≤ w) (ht : t < k) :
    (rdVal w (mem (a + p / w)) (mem (a + p / w + 1)) (p % w) k).testBit t = sb w mem a (p + t) := by
  rw [rdVal_testBit (Nat.mod_lt p hw) hk ht]; unfold sb; split
  · rename_i h; obtain ⟨h1, h2⟩ := divmod_add_lt hw h; rw [h1, h2]
  · rename_i h; obtain ⟨h1, h2⟩ := divmod_add_ge hw (by omega) h; rw [h1, h2, Nat.add_assoc]

@[expose] def wrHi (w R g : Nat) : Nat := g >>> (w - R)
@[expose] def wrLo (w R g : Nat) : Nat := g - (g >>> (w - R) <<< (w - R))

private theorem wrLo_eq (w R g : Nat) : wrLo w R g = g % 2 ^ (w - R) := by
  unfold wrLo; rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mod_eq_sub_mul_div, Nat.mul_comm]

@[expose] def memW (w : Nat) (mem : Nat → Nat) (d P g : Nat) : Nat → Nat :=
  Function.update (Function.update mem (d + P / w) (mem (d + P / w) ||| (wrLo w (P % w) g <<< (P % w))))
    (d + P / w + 1) (wrHi w (P % w) g)

theorem memW_other {w : Nat} (mem : Nat → Nat) (d P g x : Nat) (h0 : x ≠ d + P / w) (h1 : x ≠ d + P / w + 1) :
    memW w mem d P g x = mem x := by unfold memW; rw [Function.update_of_ne h1, Function.update_of_ne h0]

theorem sb_memW_lt {w : Nat} (_hw : 0 < w) (mem : Nat → Nat) (d P g i : Nat) (hi : i < P) :
    sb w (memW w mem d P g) d i = sb w mem d i := by
  unfold sb; have hq : i / w ≤ P / w := Nat.div_le_div_right (le_of_lt hi)
  rcases Nat.lt_or_ge (i / w) (P / w) with h | h
  · rw [memW_other mem d P g _ (by omega) (by omega)]
  · have he : i / w = P / w := le_antisymm hq h
    have hr : i % w < P % w := by have := Nat.div_add_mod i w; have := Nat.div_add_mod P w; rw [he] at *; omega
    rw [he, memW, Function.update_of_ne (by omega), Function.update_self, Nat.testBit_or, Nat.testBit_shiftLeft]
    simp [show ¬ (i % w ≥ P % w) by omega]

theorem sb_memW_field {w : Nat} (hw : 0 < w) (mem : Nat → Nat) (d P g t : Nat) (ht : t < w)
    (hinv : mem (d + P / w) < 2 ^ (P % w)) : sb w (memW w mem d P g) d (P + t) = g.testBit t := by
  unfold sb
  by_cases h : P % w + t < w
  · obtain ⟨h1, h2⟩ := divmod_add_lt hw h
    rw [h1, h2, memW, Function.update_of_ne (by omega), Function.update_self, Nat.testBit_or, Nat.testBit_shiftLeft,
      wrLo_eq, Nat.testBit_mod_two_pow, testBit_false_of_lt_pow hinv (by omega)]
    simp [show P % w + t - P % w = t by omega, show t < w - P % w by omega]
  · have := Nat.mod_lt P hw; obtain ⟨h1, h2⟩ := divmod_add_ge hw (by omega) h
    rw [h1, h2, ← Nat.add_assoc, memW, Function.update_self, wrHi, Nat.testBit_shiftRight]; congr 1; omega

theorem memW_inv {w : Nat} (hw : 0 < w) (mem : Nat → Nat) (d P g k : Nat) (hk : k ≤ w)
    (hg : g < 2 ^ k) (hinv : mem (d + P / w) < 2 ^ (P % w)) :
    memW w mem d P g (d + (P + k) / w) < 2 ^ ((P + k) % w) := by
  have hR := Nat.mod_lt P hw
  by_cases h : P % w + k < w
  · obtain ⟨h1, h2⟩ := divmod_add_lt hw h
    rw [h1, h2, memW, Function.update_of_ne (by omega), Function.update_self]
    refine Nat.or_lt_two_pow (lt_of_lt_of_le hinv (Nat.pow_le_pow_right (by norm_num) (by omega))) ?_
    rw [Nat.shiftLeft_eq, wrLo_eq, Nat.pow_add, Nat.mul_comm (2 ^ (P % w))]
    exact Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt (Nat.mod_le _ _) hg) (Nat.two_pow_pos _)
  · obtain ⟨h1, h2⟩ := divmod_add_ge hw hk h
    rw [h1, h2, ← Nat.add_assoc, memW, Function.update_self, wrHi, Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add]; exact lt_of_lt_of_le hg (Nat.pow_le_pow_right (by norm_num) (by omega)))

theorem wr_fits {w : Nat} (_hw : 0 < w) (R g k old : Nat) (hR : R < w) (hk : k ≤ w) (hg : g < 2 ^ k) (hold : old < 2 ^ R) :
    wrHi w R g < 2 ^ w ∧ (wrHi w R g <<< (w - R)) ≤ g ∧ wrLo w R g < 2 ^ w ∧
      wrLo w R g <<< R < 2 ^ w ∧ (old ||| (wrLo w R g <<< R)) < 2 ^ w := by
  have hgw : g < 2 ^ w := lt_of_lt_of_le hg (Nat.pow_le_pow_right (by norm_num) hk)
  have hlo : wrLo w R g < 2 ^ (w - R) := by rw [wrLo_eq]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hlos : wrLo w R g <<< R < 2 ^ w := by
    rw [Nat.shiftLeft_eq]; calc wrLo w R g * 2 ^ R < 2 ^ (w - R) * 2 ^ R := Nat.mul_lt_mul_of_pos_right hlo (Nat.two_pow_pos R)
      _ = 2 ^ w := by rw [← Nat.pow_add, Nat.sub_add_cancel (le_of_lt hR)]
  exact ⟨lt_of_le_of_lt (by unfold wrHi; exact Nat.shiftRight_le _ _) hgw,
    by unfold wrHi; rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; exact Nat.div_mul_le_self _ _,
    lt_of_le_of_lt (by unfold wrLo; exact Nat.sub_le _ _) hgw, hlos,
    Nat.or_lt_two_pow (lt_of_lt_of_le hold (Nat.pow_le_pow_right (by norm_num) (le_of_lt hR))) hlos⟩

end Computational.Proofs.WordRAM.Compile.Templates.BitStream
