/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.MacroWord.SerComb  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWord.SerList  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWord.DesComb  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWord.DesList  -- proof-setup: allow-public-import

/-!
# Compositional (de)serializer bound combinators (`OpExtraComb`)

**Not trusted.** Monotonicity, `wordsFor` scaling, and `SerB` / `DesB` upper-bound predicates.
-/

public section

set_option autoImplicit false

open MainSecurity (wordsFor)
open ReductionDsl (Sig Ty SigCodec bits)

namespace Computational.Proofs.WordRAM.Compile.MacroWord.OpExtraComb

open Computational.Proofs.WordRAM.DslBitCodecProofs (tyFlat tyNodes)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (serLen serTime_le)
open Computational.Proofs.WordRAM.Compile.MacroWord.Des (desAlloc)
open Computational.Proofs.WordRAM.Compile.MacroWord.DesComp (desTime_le)
open Computational.Proofs.WordRAM.Compile.MacroWord.OpIface (SerI DesI serFlat desFlat)

theorem sum_map_le {α : Type} (f : α → Nat) (c : Nat) :
    ∀ (l : List α), (∀ x ∈ l, f x ≤ c) → (l.map f).sum ≤ l.length * c
  | [], _ => Nat.zero_le _
  | x :: xs, h => by
      have hx := h x List.mem_cons_self
      have hxs := sum_map_le f c xs fun y hy => h y (List.mem_cons_of_mem _ hy)
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]; omega

theorem sum_map_le_of_le {α : Type} (f g : α → Nat) :
    ∀ (l : List α), (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum
  | [], _ => le_rfl
  | x :: xs, h => by
      have hx := h x List.mem_cons_self
      have hxs := sum_map_le_of_le f g xs fun y hy => h y (List.mem_cons_of_mem _ hy)
      simp only [List.map_cons, List.sum_cons]; omega

theorem wordsFor_mono {w m n : Nat} (h : m ≤ n) : wordsFor w m ≤ wordsFor w n := by
  unfold wordsFor; split <;> [exact le_rfl; exact Nat.div_le_div_right (by omega)]

/-- If `c ≤ w`, then `c * k` bits fit in at most `k` words. -/
theorem wordsFor_mul_small {w c k : Nat} (hc : c ≤ w) : wordsFor w (c * k) ≤ k := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · exact Nat.zero_le _
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · unfold wordsFor; rw [ite_eq_right (by omega), Nat.mul_zero, Nat.zero_add, Nat.div_eq_of_lt (by omega)]
    · unfold wordsFor; rw [ite_eq_right (by omega)]
      refine Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hw).mpr ?_)
      have hck : c * k ≤ w * k := Nat.mul_le_mul_right k hc
      have h3 : (k + 1) * w = w * k + w := by ring
      change c * k + w - 1 < (k + 1) * w; omega

/-- Overcharge identity: `wordsFor w n * w ≤ n + w`. -/
theorem wordsFor_mul_le (w n : Nat) : wordsFor w n * w ≤ n + w := by
  unfold wordsFor; split
  · simp only [Nat.zero_mul]; exact Nat.zero_le _
  · exact (Nat.div_mul_le_self (n + w - 1) w).trans (by omega)

theorem bits_mono {a b : Nat} (h : a ≤ b) : bits a ≤ bits b :=
  Nat.add_le_add_right (Nat.log_mono_right h) 1

theorem length_flatMap_eq_sum_map {α β : Type} (f : α → List β) :
    ∀ l : List α, (l.flatMap f).length = (l.map fun x => (f x).length).sum
  | [] => rfl
  | x :: xs => by
      simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons,
        length_flatMap_eq_sum_map f xs]

variable {S : Sig} [SigCodec S]

/-- Upper bound on a serializer run on `v`: at most `N` words written and at most `TS` steps. -/
@[expose] def SerB {w : Nat} {t : Ty S} (ser : SerI w t) (v : t.denote) (N TS : Nat) : Prop :=
  ser.words v ≤ N ∧ ser.time v ≤ TS

/-- Upper bound on a codomain value `v`: `wordEnc` has at most `M` words, and `des` allocates at
most `AD` words in at most `TD` steps. -/
@[expose] def DesB (w : Nat) {t : Ty S} (des : DesI w t) (v : t.denote) (M AD TD : Nat) : Prop :=
  (t.wordEnc w v).length ≤ M ∧ des.alloc v ≤ AD ∧ des.time v ≤ TD

theorem SerB.mono {w : Nat} {t : Ty S} {ser : SerI w t} {v : t.denote} {N N' TS TS' : Nat}
    (h : SerB ser v N TS) (hN : N ≤ N') (hT : TS ≤ TS') : SerB ser v N' TS' :=
  ⟨h.1.trans hN, h.2.trans hT⟩

theorem DesB.mono {w : Nat} {t : Ty S} {des : DesI w t} {v : t.denote}
    {M M' AD AD' TD TD' : Nat} (h : DesB w des v M AD TD)
    (hM : M ≤ M') (hA : AD ≤ AD') (hT : TD ≤ TD') : DesB w des v M' AD' TD' :=
  ⟨h.1.trans hM, h.2.1.trans hA, h.2.2.trans hT⟩

theorem serB_flat {w : Nat} (hw : 0 < w) (t : Ty S) (ht : tyFlat t) (v : t.denote)
    {N : Nat} (hN : serLen w t v ≤ N) :
    SerB (serFlat w hw t ht) v N (tyNodes t * (2 * tyNodes t + 8) + 7 * N) := by
  have ht0 := serTime_le w t v []
  simp only [List.length_nil, Nat.mul_zero, Nat.zero_add] at ht0
  exact ⟨hN, by dsimp only [serFlat]; omega⟩

theorem desB_flat {w : Nat} (hw : 0 < w) (t : Ty S) (ht : tyFlat t) (v : t.denote)
    {M AD : Nat} (hM : (t.wordEnc w v).length ≤ M) (hA : desAlloc w t v ≤ AD) :
    DesB w (desFlat w hw t ht) v M AD (tyNodes t * (2 * tyNodes t + 14) + 7 * AD) := by
  have ht0 := desTime_le w t v [] false
  simp only [List.length_nil, Nat.mul_zero, Nat.zero_add] at ht0
  exact ⟨hM, hA, by dsimp only [desFlat]; omega⟩

end Computational.Proofs.WordRAM.Compile.MacroWord.OpExtraComb
