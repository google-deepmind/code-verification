/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Mathlib.Data.Nat.Log
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Elab.Tactic.ElabTerm
public meta import Lean.Elab.Tactic.Omega

/-!
# Linear-Time Monotone Upper-Bound Synthesizer (`rdsl_ub` / `rdsl_ub_step`)

Synthesizes a compositional `Nat` upper bound `lhs ≤ ub` in a single linear pass over a
`ReductionDsl` measure expression (`Expr.cost`, `Comp.cost`, `Expr.size`, `Comp.size`,
`atomicExprDescBits`, `atomicCompDescBits`, `exprSizeW`, `compSizeW`, `exprExcessUB`,
`compExcessUB`, etc.) without exponential `simp`, `whnf`, or manual `generalize` boilerplate.

Usage:
- `rdsl_ub_step [def₁, def₂, ...] using [le_thm₁, eq_thm₂, ...]`:
  reduces a goal `⊢ lhs ≤ rhs` to `⊢ ub ≤ rhs` by recursively applying user `≤`/`=` lemmas
  (matching at reducible transparency before unfolding), 1-step structural equation reductions
  of measure functions, constant-folding concrete `Nat` arithmetic and `bits` numerals, and
  monotone `Nat` combinators (`+`, `*`, `max`, `ite`, `succ`).
- `rdsl_ub [def₁, def₂, ...] using [le_thm₁, eq_thm₂, ...]`:
  runs `rdsl_ub_step` and discharges the resulting linear `Nat` inequality with `omega`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Tactics.RdslBoundTactic

theorem nat_le_of_eq_le {a b c : Nat} (h1 : a = b) (h2 : b ≤ c) : a ≤ c :=
  h1 ▸ h2

theorem nat_max_le_max {a a' b b' : Nat} (ha : a ≤ a') (hb : b ≤ b') :
    max a b ≤ max a' b' :=
  Nat.max_le.mpr ⟨Nat.le_trans ha (Nat.le_max_left a' b'), Nat.le_trans hb (Nat.le_max_right a' b')⟩

theorem nat_ite_le_ite {c : Prop} [Decidable c] {a a' b b' : Nat}
    (ha : a ≤ a') (hb : b ≤ b') :
    (if c then a else b) ≤ (if c then a' else b') := by
  split <;> assumption

theorem apply_ite_le {α : Sort _} (f : α → Nat) {c : Prop} [Decidable c]
    {x y : α} {a b : Nat} (hx : f x ≤ a) (hy : f y ≤ b) :
    f (if c then x else y) ≤ (if c then a else b) := by
  split <;> assumption

theorem nat_add_le_lit {a b c d s : Nat} (ha : a ≤ c) (hb : b ≤ d) (hs : c + d = s) :
    a + b ≤ s :=
  hs ▸ Nat.add_le_add ha hb

theorem nat_mul_le_lit {a b c d s : Nat} (ha : a ≤ c) (hb : b ≤ d) (hs : c * d = s) :
    a * b ≤ s :=
  hs ▸ Nat.mul_le_mul ha hb

theorem nat_max_le_lit {a b c d s : Nat} (ha : a ≤ c) (hb : b ≤ d) (hs : max c d = s) :
    max a b ≤ s :=
  hs ▸ nat_max_le_max ha hb

theorem nat_div_le_lit {a b c d s : Nat} (ha : a ≤ c) (hb : b = d) (hs : c / d = s) :
    a / b ≤ s :=
  hs ▸ hb ▸ Nat.div_le_div_right ha

theorem nat_div_le_left {a c d : Nat} (ha : a ≤ c) : a / d ≤ c / d :=
  Nat.div_le_div_right ha

theorem nat_le_of_arg_eq_val (f : Nat → Nat) {x y z : Nat} (h1 : x = y) (h2 : f y = z) :
    f x ≤ z :=
  Nat.le_of_eq ((congrArg f h1).trans h2)

theorem nat_bits_le_of_lt_pow (f : Nat → Nat) {x n k : Nat}
    (hfn : f n = Nat.log 2 n + 1) (hx : x = n) (hn : n ≠ 0) (hlt : n < 2 ^ k) :
    f x ≤ k := by
  rw [hx, hfn]
  exact Nat.log_lt_of_lt_pow hn hlt

theorem nat_max_le_right_of_const_le {a b a' b' k : Nat}
    (ha : a ≤ a') (hb : b ≤ b') (ha' : a' ≤ k) (hkb : k ≤ b') :
    max a b ≤ b' :=
  Nat.max_le.mpr ⟨Nat.le_trans ha (Nat.le_trans ha' hkb), hb⟩

theorem nat_max_le_left_of_const_le {a b a' b' k : Nat}
    (ha : a ≤ a') (hb : b ≤ b') (hb' : b' ≤ k) (hka : k ≤ a') :
    max a b ≤ a' :=
  Nat.max_le.mpr ⟨ha, Nat.le_trans hb (Nat.le_trans hb' hka)⟩

theorem nat_le_add_right_of_le {c a b : Nat} (h : c ≤ a) : c ≤ a + b :=
  Nat.le_trans h (Nat.le_add_right a b)

theorem nat_le_add_left_of_le {c a b : Nat} (h : c ≤ b) : c ≤ a + b :=
  Nat.le_trans h (Nat.le_add_left b a)

theorem nat_add_const_le_add {ca cb a b s : Nat} (ha : ca ≤ a) (hb : cb ≤ b) (hs : s = ca + cb) :
    s ≤ a + b :=
  hs ▸ Nat.add_le_add ha hb

theorem nat_le_of_ble {a b : Nat} (h : Nat.ble a b = true) : a ≤ b := Nat.le_of_ble_eq_true h
theorem nat_zero_add_le {b b' : Nat} (hb : b ≤ b') : 0 + b ≤ b' := by rw [Nat.zero_add]; exact hb
theorem nat_add_zero_l {a b b' : Nat} (ha : a ≤ 0) (hb : b ≤ b') : a + b ≤ b' := by
  rw [Nat.eq_zero_of_le_zero ha, Nat.zero_add]; exact hb
theorem nat_add_zero_r {a b a' : Nat} (ha : a ≤ a') (hb : b ≤ 0) : a + b ≤ a' := by
  rw [Nat.eq_zero_of_le_zero hb, Nat.add_zero]; exact ha
theorem nat_add_const_r {a c1 x c2 : Nat} (ha : a ≤ c1 + x) : a + c2 ≤ (c1 + c2) + x := by
  have h := Nat.add_le_add_right ha c2; rw [Nat.add_assoc, Nat.add_comm x c2, ← Nat.add_assoc] at h; exact h
theorem nat_add_const_l {b c2 y c1 : Nat} (hb : b ≤ c2 + y) : c1 + b ≤ (c1 + c2) + y := by
  have h := Nat.add_le_add_left hb c1; rw [← Nat.add_assoc] at h; exact h
theorem nat_add_rconst_r {a x c1 c2 : Nat} (ha : a ≤ x + c1) : a + c2 ≤ x + (c1 + c2) := by
  rw [← Nat.add_assoc]; exact Nat.add_le_add_right ha c2
theorem nat_add_rconst_lit {a b x c1 c2 : Nat} (ha : a ≤ x + c1) (hb : b ≤ c2) : a + b ≤ x + (c1 + c2) := by
  rw [← Nat.add_assoc]; exact Nat.add_le_add ha hb
theorem nat_add_cs_lit {a b c1 x c2 : Nat} (ha : a ≤ c1 + x) (hb : b ≤ c2) : a + b ≤ (c1 + c2) + x := by
  have h := Nat.add_le_add ha hb; rw [Nat.add_assoc, Nat.add_comm x c2, ← Nat.add_assoc] at h; exact h
theorem nat_add_lit_cs {a b c1 c2 y : Nat} (ha : a ≤ c1) (hb : b ≤ c2 + y) : a + b ≤ (c1 + c2) + y := by
  have h := Nat.add_le_add ha hb; rw [← Nat.add_assoc] at h; exact h
theorem nat_add_s_lit {a x c2 : Nat} (ha : a ≤ x) : a + c2 ≤ c2 + x := Nat.add_comm x c2 ▸ Nat.add_le_add_right ha c2
theorem nat_add_s_le_lit {a b x c2 : Nat} (ha : a ≤ x) (hb : b ≤ c2) : a + b ≤ c2 + x := Nat.add_comm x c2 ▸ Nat.add_le_add ha hb
theorem nat_add_cc {a b c1 x c2 y : Nat} (ha : a ≤ c1 + x) (hb : b ≤ c2 + y) : a + b ≤ (c1 + c2) + (x + y) := by
  have h := Nat.add_le_add ha hb
  rw [Nat.add_assoc c1 x (c2 + y), ← Nat.add_assoc x c2 y, Nat.add_comm x c2, Nat.add_assoc c2 x y, ← Nat.add_assoc] at h; exact h
theorem nat_add_cs {a b c1 x y : Nat} (ha : a ≤ c1 + x) (hb : b ≤ y) : a + b ≤ c1 + (x + y) := Nat.add_assoc c1 x y ▸ Nat.add_le_add ha hb
theorem nat_add_sc {a b x c2 y : Nat} (ha : a ≤ x) (hb : b ≤ c2 + y) : a + b ≤ c2 + (x + y) := by
  have h := Nat.add_le_add ha hb; rw [← Nat.add_assoc, Nat.add_comm x c2, Nat.add_assoc] at h; exact h
theorem nat_zero_mul_le (b : Nat) : 0 * b ≤ 0 := by rw [Nat.zero_mul]
theorem nat_mul_zero_l {a b : Nat} (ha : a ≤ 0) : a * b ≤ 0 := by rw [Nat.eq_zero_of_le_zero ha, Nat.zero_mul]
theorem nat_mul_zero_r {a b : Nat} (hb : b ≤ 0) : a * b ≤ 0 := by rw [Nat.eq_zero_of_le_zero hb, Nat.mul_zero]
theorem nat_one_mul_le {b b' : Nat} (hb : b ≤ b') : 1 * b ≤ b' := by rw [Nat.one_mul]; exact hb
theorem nat_mul_one_le {a a' : Nat} (ha : a ≤ a') : a * 1 ≤ a' := by rw [Nat.mul_one]; exact ha
theorem nat_mul_one_l {a b b' : Nat} (ha : a ≤ 1) (hb : b ≤ b') : a * b ≤ b' := Nat.one_mul b' ▸ Nat.mul_le_mul ha hb
theorem nat_mul_one_r {a b a' : Nat} (ha : a ≤ a') (hb : b ≤ 1) : a * b ≤ a' := Nat.mul_one a' ▸ Nat.mul_le_mul ha hb
theorem nat_max_zero_l {b b' : Nat} (hb : b ≤ b') : max 0 b ≤ b' := Nat.max_le.mpr ⟨Nat.zero_le b', hb⟩
theorem nat_max_zero_r {a a' : Nat} (ha : a ≤ a') : max a 0 ≤ a' := Nat.max_le.mpr ⟨ha, Nat.zero_le a'⟩
theorem nat_max_same_le {a b u : Nat} (ha : a ≤ u) (hb : b ≤ u) : max a b ≤ u := Nat.max_le.mpr ⟨ha, hb⟩
theorem nat_max_lit_le_const_add {a b k c y : Nat} (ha : a ≤ k) (hb : b ≤ c + y) (hkc : Nat.ble k c = true) : max a b ≤ c + y :=
  Nat.max_le.mpr ⟨Nat.le_trans ha (Nat.le_trans (Nat.le_of_ble_eq_true hkc) (Nat.le_add_right c y)), hb⟩
theorem nat_max_const_add_le_lit {a b c x k : Nat} (ha : a ≤ c + x) (hb : b ≤ k) (hkc : Nat.ble k c = true) : max a b ≤ c + x :=
  Nat.max_le.mpr ⟨ha, Nat.le_trans hb (Nat.le_trans (Nat.le_of_ble_eq_true hkc) (Nat.le_add_right c x))⟩
theorem nat_bits_le_ble (f : Nat → Nat) {x n k : Nat} (hfn : f n = Nat.log 2 n + 1) (hx : x = n)
    (hpos : Nat.ble 1 n = true) (hlt : Nat.ble (n + 1) (2 ^ k) = true) : f x ≤ k := by
  rw [hx, hfn]; exact Nat.log_lt_of_lt_pow (Nat.ne_of_gt (Nat.le_of_ble_eq_true hpos)) (Nat.le_of_ble_eq_true hlt)
theorem nat_ite_le_of_le {c : Prop} [Decidable c] {a b r : Nat} (ha : a ≤ r) (hb : b ≤ r) : (if c then a else b) ≤ r := by split <;> assumption
theorem nat_eq_add1_1 {e a na : Nat} (heq : e = a + 1) (ha : a ≤ na) : e ≤ na + 1 := heq ▸ Nat.add_le_add_right ha 1
theorem nat_eq_add1_lit {e a na c : Nat} (heq : e = a + c) (ha : a ≤ na) : e ≤ na + c := heq ▸ Nat.add_le_add_right ha c
theorem nat_eq_add1_rconst {e a x c1 c : Nat} (heq : e = a + c) (ha : a ≤ x + c1) : e ≤ x + (c1 + c) := heq ▸ nat_add_rconst_r ha
theorem nat_eq_add1_cs {e a c1 x c : Nat} (heq : e = a + c) (ha : a ≤ c1 + x) : e ≤ (c1 + c) + x := heq ▸ nat_add_const_r ha
theorem nat_eq_add1_sym {e a x c : Nat} (heq : e = a + c) (ha : a ≤ x) : e ≤ c + x := heq ▸ nat_add_s_lit ha
theorem nat_eq_ladd1_lit {e c a na : Nat} (heq : e = c + a) (ha : a ≤ na) : e ≤ c + na := heq ▸ Nat.add_le_add_left ha c
theorem nat_eq_ladd1_cs {e c a c1 x : Nat} (heq : e = c + a) (ha : a ≤ c1 + x) : e ≤ (c + c1) + x := heq ▸ nat_add_const_l ha
theorem nat_eq_add_lit {e a b na nb : Nat} (heq : e = a + b) (ha : a ≤ na) (hb : b ≤ nb) : e ≤ na + nb := heq ▸ Nat.add_le_add ha hb
theorem nat_eq_add_rrefl {e a na nb : Nat} (heq : e = a + nb) (ha : a ≤ na) : e ≤ na + nb := heq ▸ Nat.add_le_add_right ha nb
theorem nat_eq_add_lrefl {e b na nb : Nat} (heq : e = na + b) (hb : b ≤ nb) : e ≤ na + nb := heq ▸ Nat.add_le_add_left hb na
theorem nat_eq_add_cs_lit {e a b c1 x nb : Nat} (heq : e = a + b) (ha : a ≤ c1 + x) (hb : b ≤ nb) : e ≤ (c1 + nb) + x := heq ▸ nat_add_cs_lit ha hb
theorem nat_eq_add_lit_cs {e a b na c2 y : Nat} (heq : e = a + b) (ha : a ≤ na) (hb : b ≤ c2 + y) : e ≤ (na + c2) + y := heq ▸ nat_add_lit_cs ha hb
theorem nat_eq_add_cs_rrefl {e a c1 x nb : Nat} (heq : e = a + nb) (ha : a ≤ c1 + x) : e ≤ (c1 + nb) + x := heq ▸ nat_add_const_r ha
theorem nat_eq_add_lrefl_cs {e b na c2 y : Nat} (heq : e = na + b) (hb : b ≤ c2 + y) : e ≤ (na + c2) + y := heq ▸ nat_add_const_l hb
theorem nat_eq_add_cc {e a b c1 x c2 y : Nat} (heq : e = a + b) (ha : a ≤ c1 + x) (hb : b ≤ c2 + y) : e ≤ (c1 + c2) + (x + y) := heq ▸ nat_add_cc ha hb
theorem nat_eq_add_cs {e a b c1 x y : Nat} (heq : e = a + b) (ha : a ≤ c1 + x) (hb : b ≤ y) : e ≤ c1 + (x + y) := heq ▸ nat_add_cs ha hb
theorem nat_eq_add_sc {e a b x c2 y : Nat} (heq : e = a + b) (ha : a ≤ x) (hb : b ≤ c2 + y) : e ≤ c2 + (x + y) := heq ▸ nat_add_sc ha hb
theorem nat_eq_add_s_lit {e a b x nb : Nat} (heq : e = a + b) (ha : a ≤ x) (hb : b ≤ nb) : e ≤ nb + x := heq ▸ nat_add_s_le_lit ha hb
theorem nat_eq_add_lit_s {e a b na y : Nat} (heq : e = a + b) (ha : a ≤ na) (hb : b ≤ y) : e ≤ na + y := heq ▸ Nat.add_le_add ha hb
theorem nat_eq_add2_1 {e a b na nb : Nat} (heq : e = a + b + 1) (ha : a ≤ na) (hb : b ≤ nb) : e ≤ (na + nb) + 1 := heq ▸ Nat.add_le_add_right (Nat.add_le_add ha hb) 1
theorem nat_eq_add2_r1 {e a na nb : Nat} (heq : e = a + nb + 1) (ha : a ≤ na) : e ≤ (na + nb) + 1 := heq ▸ Nat.add_le_add_right (Nat.add_le_add_right ha nb) 1
theorem nat_eq_add2_l1 {e b na nb : Nat} (heq : e = na + b + 1) (hb : b ≤ nb) : e ≤ (na + nb) + 1 := heq ▸ Nat.add_le_add_right (Nat.add_le_add_left hb na) 1
theorem nat_eq_add2_lit {e a b na nb c : Nat} (heq : e = a + b + c) (ha : a ≤ na) (hb : b ≤ nb) : e ≤ (na + nb) + c := heq ▸ Nat.add_le_add_right (Nat.add_le_add ha hb) c
theorem nat_eq_add2_rrefl {e a na nb c : Nat} (heq : e = a + nb + c) (ha : a ≤ na) : e ≤ (na + nb) + c := heq ▸ Nat.add_le_add_right (Nat.add_le_add_right ha nb) c
theorem nat_eq_add2_lrefl {e b na nb c : Nat} (heq : e = na + b + c) (hb : b ≤ nb) : e ≤ (na + nb) + c := heq ▸ Nat.add_le_add_right (Nat.add_le_add_left hb na) c
theorem nat_eq_add2_cs_rrefl {e a c1 x nb c : Nat} (heq : e = a + nb + c) (ha : a ≤ c1 + x) : e ≤ ((c1 + nb) + c) + x := heq ▸ nat_add_const_r (nat_add_const_r ha)
theorem nat_eq_add2_lrefl_cs {e b na c2 y c : Nat} (heq : e = na + b + c) (hb : b ≤ c2 + y) : e ≤ ((na + c2) + c) + y := heq ▸ nat_add_const_r (nat_add_const_l hb)
theorem nat_eq_add2_s_rrefl {e a x nb c : Nat} (heq : e = a + nb + c) (ha : a ≤ x) : e ≤ (nb + c) + x := heq ▸ nat_add_const_r (nat_add_s_lit ha)
theorem nat_eq_add2_lrefl_s {e b na y c : Nat} (heq : e = na + b + c) (hb : b ≤ y) : e ≤ (na + c) + y := heq ▸ nat_add_const_r (Nat.add_le_add_left hb na)
theorem nat_eq_add2_cs_lit {e a b c1 x nb c : Nat} (heq : e = a + b + c) (ha : a ≤ c1 + x) (hb : b ≤ nb) : e ≤ ((c1 + nb) + c) + x := heq ▸ nat_add_const_r (nat_add_cs_lit ha hb)
theorem nat_eq_add2_lit_cs {e a b na c2 y c : Nat} (heq : e = a + b + c) (ha : a ≤ na) (hb : b ≤ c2 + y) : e ≤ ((na + c2) + c) + y := heq ▸ nat_add_const_r (nat_add_lit_cs ha hb)
theorem nat_eq_add2_cc {e a b c1 x c2 y c : Nat} (heq : e = a + b + c) (ha : a ≤ c1 + x) (hb : b ≤ c2 + y) : e ≤ ((c1 + c2) + c) + (x + y) := heq ▸ nat_add_const_r (nat_add_cc ha hb)
theorem nat_eq_add2_cs {e a b c1 x y c : Nat} (heq : e = a + b + c) (ha : a ≤ c1 + x) (hb : b ≤ y) : e ≤ (c1 + c) + (x + y) := heq ▸ nat_add_const_r (nat_add_cs ha hb)
theorem nat_eq_add2_sc {e a b x c2 y c : Nat} (heq : e = a + b + c) (ha : a ≤ x) (hb : b ≤ c2 + y) : e ≤ (c2 + c) + (x + y) := heq ▸ nat_add_const_r (nat_add_sc ha hb)
theorem nat_eq_add2_ss {e a b x y c : Nat} (heq : e = a + b + c) (ha : a ≤ x) (hb : b ≤ y) : e ≤ c + (x + y) := heq ▸ nat_add_s_lit (Nat.add_le_add ha hb)
theorem nat_eq_add2_s_lit {e a b x nb c : Nat} (heq : e = a + b + c) (ha : a ≤ x) (hb : b ≤ nb) : e ≤ (nb + c) + x := heq ▸ nat_add_const_r (nat_add_s_le_lit ha hb)
theorem nat_eq_add2_lit_s {e a b na y c : Nat} (heq : e = a + b + c) (ha : a ≤ na) (hb : b ≤ y) : e ≤ (na + c) + y := heq ▸ nat_add_const_r (Nat.add_le_add ha hb)

/-! ### Verified Reflective `Nat` Polynomial + `max` Inequality Checker -/

inductive MonoCmp where | lt | eq | gt
inductive PolyTerm where
  | const (n : Nat) | var (i : Nat) | add (a b : PolyTerm) | mul (a b : PolyTerm) | max (a b : PolyTerm)

@[expose] noncomputable def envLookup (env : List Nat) (n : Nat) : Nat :=
  @List.rec Nat (fun _ => Nat → Nat)
    (fun _ => 0)
    (fun x _ ih k => @Nat.casesOn (fun _ => Nat) k x (fun k' => ih k'))
    env n
@[expose] noncomputable def PolyTerm.eval (env : List Nat) (t : PolyTerm) : Nat :=
  @PolyTerm.rec (fun _ => Nat)
    (fun n => n)
    (fun i => envLookup env i)
    (fun _ _ ia ib => ia + ib)
    (fun _ _ ia ib => ia * ib)
    (fun _ _ ia ib => Max.max ia ib)
    t
@[expose] def natMax (a b : Nat) : Nat := Bool.casesOn (Nat.ble a b) a b
@[expose] def natMin (a b : Nat) : Nat := Bool.casesOn (Nat.ble a b) b a
@[expose] noncomputable def monoCmp (m1 m2 : List Nat) : MonoCmp :=
  @List.rec Nat (fun _ => List Nat → MonoCmp)
    (fun l2 => @List.casesOn Nat (fun _ => MonoCmp) l2 .eq (fun _ _ => .lt))
    (fun a _ ih l2 => @List.casesOn Nat (fun _ => MonoCmp) l2 .gt (fun b bs =>
      Bool.casesOn (Nat.beq a b)
        (Bool.casesOn (Nat.ble a b) .gt .lt)
        (ih bs)))
    m1 m2
@[expose] noncomputable def monoInsert (a : Nat) (l : List Nat) : List Nat :=
  @List.rec Nat (fun _ => List Nat)
    [a]
    (fun b bs ih => Bool.casesOn (Nat.ble a b) (b :: ih) (a :: b :: bs))
    l
@[expose] noncomputable def monoMul (as bs : List Nat) : List Nat :=
  @List.rec Nat (fun _ => List Nat)
    bs
    (fun a _ ih => monoInsert a ih)
    as
@[expose] noncomputable def polyInsertAdd (m : List Nat) (c : Nat) (p : List (List Nat × Nat)) : List (List Nat × Nat) :=
  @List.rec (List Nat × Nat) (fun _ => List (List Nat × Nat))
    (Bool.casesOn (Nat.beq c 0) [(m, c)] [])
    (fun hd rest ih =>
      MonoCmp.casesOn (monoCmp m hd.1)
        (Bool.casesOn (Nat.beq c 0) ((m, c) :: hd :: rest) (hd :: rest))
        ((hd.1, Nat.add c hd.2) :: rest)
        (hd :: ih))
    p
@[expose] noncomputable def polyAdd (p q : List (List Nat × Nat)) : List (List Nat × Nat) :=
  @List.rec (List Nat × Nat) (fun _ => List (List Nat × Nat))
    q
    (fun hd _ ih => polyInsertAdd hd.1 hd.2 ih)
    p
@[expose] noncomputable def polyExtract (m : List Nat) (p : List (List Nat × Nat)) : Nat × List (List Nat × Nat) :=
  @List.rec (List Nat × Nat) (fun _ => Nat × List (List Nat × Nat))
    (0, [])
    (fun hd rest ih =>
      MonoCmp.casesOn (monoCmp m hd.1)
        (ih.1, hd :: ih.2)
        (hd.2, rest)
        (ih.1, hd :: ih.2))
    p
@[expose] noncomputable def polyMax (p q : List (List Nat × Nat)) : List (List Nat × Nat) :=
  @List.rec (List Nat × Nat) (fun _ => List (List Nat × Nat) → List (List Nat × Nat))
    (fun q => q)
    (fun hd _ ih q =>
      let r := polyExtract hd.1 q
      polyInsertAdd hd.1 (natMax hd.2 r.1) (ih r.2))
    p q
@[expose] noncomputable def polyMin (p q : List (List Nat × Nat)) : List (List Nat × Nat) :=
  @List.rec (List Nat × Nat) (fun _ => List (List Nat × Nat) → List (List Nat × Nat))
    (fun _ => [])
    (fun hd _ ih q =>
      let r := polyExtract hd.1 q
      polyInsertAdd hd.1 (natMin hd.2 r.1) (ih r.2))
    p q
@[expose] noncomputable def polyMulTerm (m : List Nat) (c : Nat) (p : List (List Nat × Nat)) : List (List Nat × Nat) :=
  @List.rec (List Nat × Nat) (fun _ => List (List Nat × Nat))
    []
    (fun hd _ ih => (monoMul m hd.1, Nat.mul c hd.2) :: ih)
    p
@[expose] noncomputable def polyMul (p q : List (List Nat × Nat)) : List (List Nat × Nat) :=
  @List.rec (List Nat × Nat) (fun _ => List (List Nat × Nat))
    []
    (fun hd _ ih => polyAdd (polyMulTerm hd.1 hd.2 q) ih)
    p
@[expose] noncomputable def polyConsumeNz (m : List Nat) (c : Nat) (p : List (List Nat × Nat)) : Option (List (List Nat × Nat)) :=
  @List.rec (List Nat × Nat) (fun _ => Option (List (List Nat × Nat)))
    none
    (fun hd rest ih =>
      MonoCmp.casesOn (monoCmp m hd.1)
        none
        (Bool.casesOn (Nat.ble c hd.2) none (some ((hd.1, Nat.sub hd.2 c) :: rest)))
        (Option.casesOn ih none (fun rest' => some (hd :: rest'))))
    p
@[expose] noncomputable def polyConsume (m : List Nat) (c : Nat) (p : List (List Nat × Nat)) : Option (List (List Nat × Nat)) :=
  Bool.casesOn (Nat.beq c 0) (polyConsumeNz m c p) (some p)
@[expose] noncomputable def polyLe (p q : List (List Nat × Nat)) : Bool :=
  @List.rec (List Nat × Nat) (fun _ => List (List Nat × Nat) → Bool)
    (fun _ => true)
    (fun hd _ ih q =>
      Option.casesOn (polyConsume hd.1 hd.2 q) false (fun q' => ih q'))
    p q
@[expose] noncomputable def PolyTerm.toUpperPoly (t : PolyTerm) : List (List Nat × Nat) :=
  @PolyTerm.rec (fun _ => List (List Nat × Nat))
    (fun n => Bool.casesOn (Nat.beq n 0) [([], n)] [])
    (fun i => [([i], 1)])
    (fun _ _ ia ib => polyAdd ia ib)
    (fun _ _ ia ib => polyMul ia ib)
    (fun _ _ ia ib => polyMax ia ib)
    t
@[expose] noncomputable def PolyTerm.toLowerPoly (t : PolyTerm) : List (List Nat × Nat) :=
  @PolyTerm.rec (fun _ => List (List Nat × Nat))
    (fun n => Bool.casesOn (Nat.beq n 0) [([], n)] [])
    (fun i => [([i], 1)])
    (fun _ _ ia ib => polyAdd ia ib)
    (fun _ _ ia ib => polyMul ia ib)
    (fun _ _ ia ib => polyMin ia ib)
    t

private noncomputable def monoEval (env : List Nat) : List Nat → Nat
  | [] => 1 | i :: is => envLookup env i * monoEval env is
private noncomputable def polyEval (env : List Nat) : List (List Nat × Nat) → Nat
  | [] => 0 | (m, c) :: ps => c * monoEval env m + polyEval env ps
private theorem natMax_ge_left (a b : Nat) : a ≤ natMax a b := by
  unfold natMax; cases h : Nat.ble a b; exact Nat.le_refl a; exact Nat.le_of_ble_eq_true h
private theorem natMax_ge_right (a b : Nat) : b ≤ natMax a b := by
  unfold natMax; cases h : Nat.ble a b
  · have hlt : b < a := Nat.lt_of_not_le (fun hle => by rw [Nat.ble_eq.mpr hle] at h; cases h)
    exact Nat.le_of_lt hlt
  · exact Nat.le_refl b
private theorem natMin_le_left (a b : Nat) : natMin a b ≤ a := by
  unfold natMin; cases h : Nat.ble a b
  · have hlt : b < a := Nat.lt_of_not_le (fun hle => by rw [Nat.ble_eq.mpr hle] at h; cases h)
    exact Nat.le_of_lt hlt
  · exact Nat.le_refl a
private theorem natMin_le_right (a b : Nat) : natMin a b ≤ b := by
  unfold natMin; cases h : Nat.ble a b; exact Nat.le_refl b; exact Nat.le_of_ble_eq_true h
private theorem monoCmp_eq : ∀ {m1 m2 : List Nat}, monoCmp m1 m2 = .eq → m1 = m2
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [monoCmp] at h
  | _ :: _, [], h => by simp [monoCmp] at h
  | a :: as, b :: bs, h => by
    change @Bool.casesOn (fun _ => MonoCmp) (Nat.beq a b)
      (@Bool.casesOn (fun _ => MonoCmp) (Nat.ble a b) MonoCmp.gt MonoCmp.lt) (monoCmp as bs) = MonoCmp.eq at h
    cases hab : Nat.beq a b
    · rw [hab] at h; cases hble : Nat.ble a b <;> rw [hble] at h <;> cases h
    · rw [hab] at h; exact congrArg₂ List.cons (Nat.eq_of_beq_eq_true hab) (monoCmp_eq h)
private theorem monoEval_insert (env : List Nat) (a : Nat) :
    ∀ bs, monoEval env (monoInsert a bs) = envLookup env a * monoEval env bs
  | [] => rfl
  | b :: bs => by
    change monoEval env (Bool.casesOn (Nat.ble a b) (b :: monoInsert a bs) (a :: b :: bs)) = _
    cases Nat.ble a b
    · simp only [monoEval, monoEval_insert env a bs]
      rw [← Nat.mul_assoc, Nat.mul_comm (envLookup env b) (envLookup env a), Nat.mul_assoc]
    · rfl
private theorem monoEval_mul (env : List Nat) :
    ∀ as bs, monoEval env (monoMul as bs) = monoEval env as * monoEval env bs
  | [], bs => by simp [monoMul, monoEval]
  | a :: as, bs => by
    change monoEval env (monoInsert a (monoMul as bs)) = _
    simp only [monoEval, monoEval_insert, monoEval_mul env as bs, Nat.mul_assoc]
private theorem polyEval_insertAdd (env : List Nat) (m : List Nat) (c : Nat) :
    ∀ p, polyEval env (polyInsertAdd m c p) = c * monoEval env m + polyEval env p
  | [] => by
    change polyEval env (Bool.casesOn (Nat.beq c 0) [(m, c)] []) = _
    cases hc : Nat.beq c 0
    · simp [polyEval]
    · simp [Nat.eq_of_beq_eq_true hc, polyEval]
  | (m', c') :: rest => by
    change polyEval env (MonoCmp.casesOn (monoCmp m m')
      (Bool.casesOn (Nat.beq c 0) ((m, c) :: (m', c') :: rest) ((m', c') :: rest))
      ((m', Nat.add c c') :: rest)
      ((m', c') :: polyInsertAdd m c rest)) = _
    cases hcmp : monoCmp m m'
    · cases hc : Nat.beq c 0
      · simp [polyEval]
      · simp [Nat.eq_of_beq_eq_true hc, polyEval]
    · have hm := monoCmp_eq hcmp; subst hm
      show (c + c') * monoEval env m + polyEval env rest = _
      rw [Nat.add_mul, Nat.add_assoc]; rfl
    · simp only [polyEval, polyEval_insertAdd env m c rest]
      rw [← Nat.add_assoc, Nat.add_comm (c' * monoEval env m') (c * monoEval env m), Nat.add_assoc]
private theorem polyEval_add (env : List Nat) :
    ∀ p q, polyEval env (polyAdd p q) = polyEval env p + polyEval env q
  | [], q => by simp [polyAdd, polyEval]
  | (m, c) :: ps, q => by
    change polyEval env (polyInsertAdd m c (polyAdd ps q)) = _
    simp only [polyEval, polyEval_insertAdd, polyEval_add env ps q, Nat.add_assoc]
private theorem polyEval_extract (env : List Nat) (m : List Nat) :
    ∀ q, polyEval env q = (polyExtract m q).1 * monoEval env m + polyEval env (polyExtract m q).2
  | [] => by simp [polyExtract, polyEval]
  | (m', c') :: rest => by
    change polyEval env ((m', c') :: rest) =
      (@MonoCmp.casesOn (fun _ => Nat × List (List Nat × Nat)) (monoCmp m m')
        ((polyExtract m rest).1, (m', c') :: (polyExtract m rest).2)
        (c', rest)
        ((polyExtract m rest).1, (m', c') :: (polyExtract m rest).2)).1 * monoEval env m +
      polyEval env (@MonoCmp.casesOn (fun _ => Nat × List (List Nat × Nat)) (monoCmp m m')
        ((polyExtract m rest).1, (m', c') :: (polyExtract m rest).2)
        (c', rest)
        ((polyExtract m rest).1, (m', c') :: (polyExtract m rest).2)).2
    cases hcmp : monoCmp m m'
    · simp only [polyEval]; rw [polyEval_extract env m rest, ← Nat.add_assoc, Nat.add_comm (c' * monoEval env m'), Nat.add_assoc]
    · have hm := monoCmp_eq hcmp; subst hm; rfl
    · simp only [polyEval]; rw [polyEval_extract env m rest, ← Nat.add_assoc, Nat.add_comm (c' * monoEval env m'), Nat.add_assoc]
private theorem polyEval_max_left (env : List Nat) : ∀ p q, polyEval env p ≤ polyEval env (polyMax p q)
  | [], _ => Nat.zero_le _
  | (m, c) :: ps, q => by
    change c * monoEval env m + polyEval env ps ≤
      polyEval env (polyInsertAdd m (natMax c (polyExtract m q).1) (polyMax ps (polyExtract m q).2))
    rw [polyEval_insertAdd]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (natMax_ge_left c _)) (polyEval_max_left env ps _)
private theorem polyEval_max_right (env : List Nat) : ∀ p q, polyEval env q ≤ polyEval env (polyMax p q)
  | [], _ => Nat.le_refl _
  | (m, c) :: ps, q => by
    change polyEval env q ≤
      polyEval env (polyInsertAdd m (natMax c (polyExtract m q).1) (polyMax ps (polyExtract m q).2))
    rw [polyEval_insertAdd, polyEval_extract env m q]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (natMax_ge_right c _)) (polyEval_max_right env ps _)
private theorem polyEval_min_left (env : List Nat) : ∀ p q, polyEval env (polyMin p q) ≤ polyEval env p
  | [], _ => Nat.le_refl 0
  | (m, c) :: ps, q => by
    change polyEval env (polyInsertAdd m (natMin c (polyExtract m q).1) (polyMin ps (polyExtract m q).2)) ≤
      c * monoEval env m + polyEval env ps
    rw [polyEval_insertAdd]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (natMin_le_left c _)) (polyEval_min_left env ps _)
private theorem polyEval_mulTerm (env : List Nat) (m : List Nat) (c : Nat) :
    ∀ q, polyEval env (polyMulTerm m c q) = c * monoEval env m * polyEval env q
  | [] => by simp [polyMulTerm, polyEval]
  | (m', c') :: rest => by
    change polyEval env ((monoMul m m', Nat.mul c c') :: polyMulTerm m c rest) = _
    simp only [polyEval, monoEval_mul, polyEval_mulTerm env m c rest, Nat.mul_add]; congr 1
    show (c * c') * (monoEval env m * monoEval env m') = c * monoEval env m * (c' * monoEval env m')
    rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.mul_assoc c' (monoEval env m), Nat.mul_comm c' (monoEval env m), Nat.mul_assoc]
private theorem polyEval_mul (env : List Nat) : ∀ p q, polyEval env (polyMul p q) = polyEval env p * polyEval env q
  | [], _ => by simp [polyMul, polyEval]
  | (m, c) :: ps, q => by
    change polyEval env (polyAdd (polyMulTerm m c q) (polyMul ps q)) = _
    simp only [polyEval, polyEval_add, polyEval_mulTerm, polyEval_mul env ps q, Nat.add_mul]
private theorem polyEval_consumeNz (env : List Nat) (m : List Nat) (c : Nat) :
    ∀ {q q'}, polyConsumeNz m c q = some q' → c * monoEval env m + polyEval env q' = polyEval env q
  | [], _, h => by cases h
  | (m', c') :: rest, q', h => by
    change MonoCmp.casesOn (monoCmp m m') none
      (Bool.casesOn (Nat.ble c c') none (some ((m', Nat.sub c' c) :: rest)))
      (Option.casesOn (polyConsumeNz m c rest) none (fun rest' => some ((m', c') :: rest'))) = some q' at h
    cases hcmp : monoCmp m m'
    · rw [hcmp] at h; cases h
    · rw [hcmp] at h
      have hm := monoCmp_eq hcmp; subst hm
      cases hle : Nat.ble c c'
      · rw [hle] at h; cases h
      · rw [hle] at h; cases h
        show c * monoEval env m + ((c' - c) * monoEval env m + polyEval env rest) = c' * monoEval env m + polyEval env rest
        rw [← Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_cancel' (Nat.le_of_ble_eq_true hle)]
    · rw [hcmp] at h
      cases hrec : polyConsumeNz m c rest with
      | none => rw [hrec] at h; cases h
      | some rest' =>
        rw [hrec] at h; cases h
        simp only [polyEval]
        rw [← Nat.add_assoc, Nat.add_comm (c * monoEval env m), Nat.add_assoc, polyEval_consumeNz env m c hrec]
private theorem polyEval_consume (env : List Nat) (m : List Nat) (c : Nat) :
    ∀ {q q'}, polyConsume m c q = some q' → c * monoEval env m + polyEval env q' = polyEval env q := by
  intro q q' h
  unfold polyConsume at h
  cases hc : Nat.beq c 0
  · rw [hc] at h; exact polyEval_consumeNz env m c h
  · rw [hc] at h; cases h; simp [Nat.eq_of_beq_eq_true hc]
private theorem polyEval_le_of_polyLe (env : List Nat) : ∀ p q, polyLe p q = true → polyEval env p ≤ polyEval env q
  | [], _, _ => Nat.zero_le _
  | (m, c) :: ps, q, h => by
    change Option.casesOn (polyConsume m c q) false (fun q' => polyLe ps q') = true at h
    cases hcon : polyConsume m c q with
    | none => rw [hcon] at h; cases h
    | some q' =>
      rw [hcon] at h; simp only [polyEval]; rw [← polyEval_consume env m c hcon]
      exact Nat.add_le_add_left (polyEval_le_of_polyLe env ps q' h) _
private theorem polyTerm_eval_le_upper (env : List Nat) : ∀ t : PolyTerm, t.eval env ≤ polyEval env t.toUpperPoly
  | .const n => by
    change n ≤ polyEval env (Bool.casesOn (Nat.beq n 0) [([], n)] [])
    cases hn : Nat.beq n 0
    · simp [polyEval, monoEval]
    · simp [Nat.eq_of_beq_eq_true hn, polyEval]
  | .var _ => by
    change envLookup env _ ≤ 1 * (envLookup env _ * 1) + 0
    simp
  | .add a b => by
    change a.eval env + b.eval env ≤ polyEval env (polyAdd a.toUpperPoly b.toUpperPoly)
    rw [polyEval_add]; exact Nat.add_le_add (polyTerm_eval_le_upper env a) (polyTerm_eval_le_upper env b)
  | .mul a b => by
    change a.eval env * b.eval env ≤ polyEval env (polyMul a.toUpperPoly b.toUpperPoly)
    rw [polyEval_mul]; exact Nat.mul_le_mul (polyTerm_eval_le_upper env a) (polyTerm_eval_le_upper env b)
  | .max a b => by
    change max (a.eval env) (b.eval env) ≤ polyEval env (polyMax a.toUpperPoly b.toUpperPoly)
    exact Nat.max_le.mpr ⟨Nat.le_trans (polyTerm_eval_le_upper env a) (polyEval_max_left env _ _), Nat.le_trans (polyTerm_eval_le_upper env b) (polyEval_max_right env _ _)⟩
private theorem polyTerm_lower_le_eval (env : List Nat) : ∀ t : PolyTerm, polyEval env t.toLowerPoly ≤ t.eval env
  | .const n => by
    change polyEval env (Bool.casesOn (Nat.beq n 0) [([], n)] []) ≤ n
    cases hn : Nat.beq n 0 <;> simp [polyEval, monoEval]
  | .var _ => by
    change 1 * (envLookup env _ * 1) + 0 ≤ envLookup env _
    simp
  | .add a b => by
    change polyEval env (polyAdd a.toLowerPoly b.toLowerPoly) ≤ a.eval env + b.eval env
    rw [polyEval_add]; exact Nat.add_le_add (polyTerm_lower_le_eval env a) (polyTerm_lower_le_eval env b)
  | .mul a b => by
    change polyEval env (polyMul a.toLowerPoly b.toLowerPoly) ≤ a.eval env * b.eval env
    rw [polyEval_mul]; exact Nat.mul_le_mul (polyTerm_lower_le_eval env a) (polyTerm_lower_le_eval env b)
  | .max a b => by
    change polyEval env (polyMin a.toLowerPoly b.toLowerPoly) ≤ max (a.eval env) (b.eval env)
    exact Nat.le_trans (polyEval_min_left env _ _) (Nat.le_trans (polyTerm_lower_le_eval env a) (Nat.le_max_left _ _))
theorem polyTerm_le_of_check (env : List Nat) (lhs rhs : PolyTerm)
    (h : polyLe lhs.toUpperPoly rhs.toLowerPoly = true) : lhs.eval env ≤ rhs.eval env :=
  Nat.le_trans (polyTerm_eval_le_upper env lhs) (Nat.le_trans (polyEval_le_of_polyLe env _ _ h) (polyTerm_lower_le_eval env rhs))
theorem polyTerm_le_of_check_with_le (env : List Nat) (lhs rhs lTerm rTerm : PolyTerm)
    (hLR : lTerm.eval env ≤ rTerm.eval env)
    (h : polyLe (polyAdd lhs.toUpperPoly rTerm.toUpperPoly) (polyAdd rhs.toLowerPoly lTerm.toLowerPoly) = true) :
    lhs.eval env ≤ rhs.eval env := by
  have hchk := polyEval_le_of_polyLe env _ _ h; rw [polyEval_add, polyEval_add] at hchk
  have h1 : lhs.eval env + rTerm.eval env ≤ rhs.eval env + lTerm.eval env :=
    Nat.le_trans (Nat.add_le_add (polyTerm_eval_le_upper env lhs) (polyTerm_eval_le_upper env rTerm))
      (Nat.le_trans hchk (Nat.add_le_add (polyTerm_lower_le_eval env rhs) (polyTerm_lower_le_eval env lTerm)))
  exact Nat.le_of_add_le_add_right (Nat.le_trans (Nat.add_le_add_left hLR (lhs.eval env)) h1)

theorem polyTerm_le_of_check_env_eq (envL envR : List Nat) (hEnv : envL = envR)
    (lhs rhs : PolyTerm) (h : polyLe lhs.toUpperPoly rhs.toLowerPoly = true) :
    lhs.eval envL ≤ rhs.eval envR :=
  hEnv ▸ polyTerm_le_of_check envL lhs rhs h

theorem polyTerm_le_of_check_with_le_env_eq (envL envR : List Nat) (hEnv : envL = envR)
    (lhs rhs lTerm rTerm : PolyTerm) (hLR : lTerm.eval envL ≤ rTerm.eval envL)
    (h : polyLe (polyAdd lhs.toUpperPoly rTerm.toUpperPoly) (polyAdd rhs.toLowerPoly lTerm.toLowerPoly) = true) :
    lhs.eval envL ≤ rhs.eval envR :=
  hEnv ▸ polyTerm_le_of_check_with_le envL lhs rhs lTerm rTerm hLR h

theorem list_cons_eq_of_eq {α : Type _} {a b : α} {as bs : List α}
    (h1 : a = b) (h2 : as = bs) : a :: as = b :: bs :=
  h1 ▸ h2 ▸ rfl

theorem list_cons_eq_tail {α : Type _} (a : α) {as bs : List α}
    (h2 : as = bs) : a :: as = a :: bs :=
  h2 ▸ rfl

theorem list_cons_eq_head {α : Type _} {a b : α} (as : List α)
    (h1 : a = b) : a :: as = b :: as :=
  h1 ▸ rfl

open Lean Meta Elab Tactic

private meta structure RuleEntry where
  thmExpr : Expr
  thmType : Expr
  outerHead? : Option Name
  innerHead? : Option Name
  isEq : Bool

private meta structure UbCtx where
  unfoldDefs : NameSet
  noUnfoldDefs : NameSet
  autoUnfold : Bool
  foldConstLeft : Bool
  commuteMax : Bool
  rules : Array RuleEntry
  varWrapperHeads : NameSet
  hAddFn : Expr
  hMulFn : Expr
  hMaxFn : Expr

private meta structure UbState where
  memo : Std.HashMap (Expr × Bool × Bool) (Expr × Expr × Nat × Nat) := {}
  eqnDefEq : Std.HashMap Name Bool := {}
  fnDefKind : Std.HashMap Name UInt8 := {}  -- 0 = non-defeq/wf/compRec, 1 = flat def, 2 = Expr.brecOn

private meta abbrev UbM := StateRefT UbState MetaM

private meta def maxReflWeight : Nat := 12
private meta def maxReflDepth : Nat := 6
private meta def maxBrecWeight : Nat := 6
private meta def maxBrecDepth : Nat := 4

private meta def rflBoolTrue : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)

private meta def isMeasureHead (n : Name) : Bool :=
  match n with
  | .str _ s =>
    s == "cost" || s == "size" || s == "qCost" || s == "sCost" ||
    s == "exprSizeW" || s == "compSizeW" || s == "exprCostW" || s == "compCostW" ||
    s == "exprCostUB" || s == "compCostUB" || s == "exprExcessUB" || s == "compExcessUB" ||
    s == "exprCostBound" || s == "compCostBound" || s == "exprCostBoundUB" || s == "compCostBoundUB" ||
    s == "atomicExprDescBits" || s == "atomicCompDescBits" || s == "atomicTyDescBits" || s == "atomicSortDescBits" ||
    s == "varIdx" || s == "atomicPureOpDescBits" || s == "atomicSymOpDescBits" ||
    s == "atomicGroupOpDescBits" || s == "atomicPtEncOpDescBits" || s == "atomicPtDecOpDescBits" ||
    s == "atomicCurveCheckOpDescBits" || s == "atomicSpqrKemOpDescBits" ||
    s == "atomicSessionOpDescBits" || s == "atomicFig8OpDescBits" ||
    s == "ckaOpS" || s == "ckaSampS" || s == "ckaQueryS" || s == "ckaOpC" || s == "ckaSampC" || s == "ckaQueryC" ||
    s == "prngQueryC" || s == "fsQueryC" || s == "fsMultiQueryC" || s == "fsMultiQueryS" ||
    s == "smOpS" || s == "smSampS" || s == "smQueryS" || s == "smOpC" || s == "smSampC" || s == "smQueryC" ||
    s == "hybOpCU" || s == "swOpCU" || s == "prgSC" || s == "multiSC" || s == "multiQC" ||
    s == "slotSwSC" || s == "slotSwQC" || s == "opSize" || s == "nodes" || s == "length"
  | _ => false

private meta def isAutoUnfoldBlocked (n : Name) : Bool :=
  match n with
  | .str _ s =>
    s == "renameM" || s == "subst" || s == "lift" || s == "liftFig8Expr" ||
    s == "ite" || s == "dite" || s == "cond" || s == "map" || s == "foldr" ||
    s == "foldl" || s == "append" || s == "comp"
  | _ => false

private meta def isBitsHead (n : Name) : Bool :=
  match n with
  | .str _ "bits" => true
  | _ => false

private meta def defaultVarWrappers : NameSet :=
  let names : List Name := [
    `ReductionDsl.Expr.v0, `ReductionDsl.Expr.v1, `ReductionDsl.Expr.v2, `ReductionDsl.Expr.v3,
    `ReductionDsl.Expr.v4, `ReductionDsl.Expr.v5, `ReductionDsl.Expr.v6, `ReductionDsl.Expr.v7
  ]
  names.foldl (fun s n => s.insert n) {}

private meta def extractNatLe? (e : Expr) : Option (Expr × Expr) :=
  let e := e.consumeMData
  let fn := e.getAppFn.consumeMData
  let args := e.getAppArgs
  match fn.constName?, args with
  | some ``LE.le, #[_, _, a, b] => some (a, b)
  | some ``Nat.le, #[a, b] => some (a, b)
  | _, _ => none

private meta def extractEq? (e : Expr) : Option (Expr × Expr) :=
  let e := e.consumeMData
  let fn := e.getAppFn.consumeMData
  let args := e.getAppArgs
  match fn.constName?, args with
  | some ``Eq, #[_, a, b] => some (a, b)
  | _, _ => none

private meta def getInnerHead? (e : Expr) : Option Name :=
  let args := e.consumeMData.getAppArgs
  if args.isEmpty then none
  else args.back!.consumeMData.getAppFn.consumeMData.constName?

private meta partial def collectRuleEntries (xs : Array Expr) (prf body : Expr) :
    MetaM (Array RuleEntry) := do
  let body := body.consumeMData
  if body.isAppOfArity ``And 2 then
    let p := body.appFn!.appArg!
    let q := body.appArg!
    let e1 ← collectRuleEntries xs (mkApp3 (mkConst ``And.left) p q prf) p
    let e2 ← collectRuleEntries xs (mkApp3 (mkConst ``And.right) p q prf) q
    return e1 ++ e2
  else if let some (lhs, _) := extractNatLe? body then
    let thmExpr ← mkLambdaFVars xs prf
    let thmType ← mkForallFVars xs body
    return #[{
      thmExpr, thmType,
      outerHead? := lhs.consumeMData.getAppFn.consumeMData.constName?,
      innerHead? := getInnerHead? lhs,
      isEq := false
    }]
  else if let some (lhs, _) := extractEq? body then
    let thmExpr ← mkLambdaFVars xs prf
    let thmType ← mkForallFVars xs body
    return #[{
      thmExpr, thmType,
      outerHead? := lhs.consumeMData.getAppFn.consumeMData.constName?,
      innerHead? := getInnerHead? lhs,
      isEq := true
    }]
  else
    return #[]

private meta def mkRuleEntries (thmExpr : Expr) : MetaM (Array RuleEntry) := do
  let thmExpr ← instantiateMVars thmExpr
  let thmType ← instantiateMVars (← inferType thmExpr)
  forallTelescopeReducing thmType fun xs body => do
    let body ← instantiateMVars body
    collectRuleEntries xs (mkAppN thmExpr xs) body

private meta def tryDischargePropMVar (mvar : Expr) : MetaM Bool := do
  let mvarId := mvar.mvarId!
  if (← mvarId.isAssigned) then return true
  let target ← instantiateMVars (← mvarId.getType)
  if !(← isProp target) then return false
  let lctx ← getLCtx
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let ok ← withNewMCtxDepth do
      withTransparency .reducible (isDefEq ldecl.type target)
    if ok then
      if (← withTransparency .reducible (isDefEq ldecl.type target)) then
        mvarId.assign ldecl.toExpr
        return true
  if let some (a, b) := extractEq? target then
    if (← withTransparency .reducible (isDefEq a b)) then
      let prf ← mkEqRefl a
      mvarId.assign prf
      return true
  return false

private meta def tryApplyRule (rule : RuleEntry) (e : Expr) : MetaM (Option (Expr × Expr)) := do
  if let some oh := rule.outerHead? then
    if e.consumeMData.getAppFn.consumeMData.constName? != some oh then return none
  if let some ih := rule.innerHead? then
    if getInnerHead? e != some ih then return none
  let saved ← saveState
  try
    let (mvars, bis, body) ← forallMetaTelescopeReducing rule.thmType
    let some (lhs, rhs) := if rule.isEq then extractEq? body else extractNatLe? body
      | do restoreState saved; return none
    let matched ← withTransparency .reducible (isDefEq e lhs)
    if !matched then
      restoreState saved; return none
    for i in [:mvars.size] do
      let mv := mvars[i]!
      if !(← mv.mvarId!.isAssigned) then
        if bis[i]! == .instImplicit then
          let ty ← instantiateMVars (← mv.mvarId!.getType)
          if let some inst ← synthInstance? ty then
            mv.mvarId!.assign inst
    for mv in mvars do
      if !(← mv.mvarId!.isAssigned) then
        let _ ← tryDischargePropMVar mv
    for mv in mvars do
      if !(← mv.mvarId!.isAssigned) then
        restoreState saved; return none
    let prf ← instantiateMVars (mkAppN rule.thmExpr mvars)
    let rhs' ← instantiateMVars rhs
    if rule.isEq then
      let lePrf := mkApp3 (mkConst ``Nat.le_of_eq) e rhs' prf
      return some (rhs', lePrf)
    else
      return some (rhs', prf)
  catch _ =>
    restoreState saved
    return none

private meta def getFnDefKind (fName : Name) : UbM UInt8 := do
  if let some k := (← get).fnDefKind[fName]? then return k
  let env ← getEnv
  let k : UInt8 ← match env.find? fName with
    | some (.defnInfo di) =>
      if di.safety != .safe then pure 0
      else if (← isIrreducible fName) then pure 0
      else
        let hasBad := Option.isSome <| di.value.find? fun sub =>
          match sub with
          | .const n _ =>
            if n == ``WellFounded.fix || n == ``WellFounded.fixF || n == ``Acc.rec then true
            else if n == `ReductionDsl.Expr.brecOn then false
            else match n with
              | .str _ "brecOn" | .str _ "rec" | .str _ "recOn" => true
              | _ => false
          | _ => false
        if hasBad then pure 0
        else
          let hasExprBrec := Option.isSome <| di.value.find? fun sub =>
            match sub with | .const n _ => n == `ReductionDsl.Expr.brecOn | _ => false
          pure (if hasExprBrec then 2 else 1)
    | _ => pure 0
  modify fun s => { s with fnDefKind := s.fnDefKind.insert fName k }
  return k

private meta def isEqnDefEq (fName eqnName : Name) : UbM Bool := do
  if let some b := (← get).eqnDefEq[eqnName]? then return b
  let ok ← do
    if (← getFnDefKind fName) == 0 then pure false
    else
      try
        withNewMCtxDepth do
          let c ← mkConstWithFreshMVarLevels eqnName
          let ty ← inferType c
          forallTelescopeReducing ty fun _ body => do
            match extractEq? body with
            | some (lhs, rhs) => isDefEq lhs rhs
            | none => pure false
      catch _ => pure false
  modify fun s => { s with eqnDefEq := s.eqnDefEq.insert eqnName ok }
  return ok

private meta def tryEqnStep (fName : Name) (e : Expr) : UbM (Option (Expr × Option Expr × Bool)) := do
  let some eqns ← getEqnsFor? fName | return none
  for eqnName in eqns do
    let saved ← Meta.saveState
    try
      let c ← mkConstWithFreshMVarLevels eqnName
      let ty ← inferType c
      let (mvars, bis, body) ← forallMetaTelescopeReducing ty
      let some (lhs, rhs) := extractEq? body
        | do saved.restore; continue
      let matched ← withTransparency .reducible (isDefEq e lhs)
      if !matched then
        saved.restore; continue
      for i in [:mvars.size] do
        let mv := mvars[i]!
        if !(← mv.mvarId!.isAssigned) && bis[i]! == .instImplicit then
          let mty ← instantiateMVars (← mv.mvarId!.getType)
          if let some inst ← synthInstance? mty then
            mv.mvarId!.assign inst
      let mut allAssigned := true
      for mv in mvars do
        if !(← mv.mvarId!.isAssigned) then
          allAssigned := false
          break
      if !allAssigned then
        saved.restore; continue
      let rhs' ← instantiateMVars rhs
      let kind ← getFnDefKind fName
      let defEq ← isEqnDefEq fName eqnName
      if defEq && kind == 1 then
        return some (rhs', none, true)
      let prf ← instantiateMVars (mkAppN c mvars)
      return some (rhs', some prf, false)
    catch _ =>
      saved.restore
  return none

private meta def mkNatLeRefl (e : Expr) : Expr :=
  mkApp (mkConst ``Nat.le_refl) e

private meta def mkAddFast (ctx : UbCtx) (a b : Expr) : Expr := mkApp2 ctx.hAddFn a b
private meta def mkMulFast (ctx : UbCtx) (a b : Expr) : Expr := mkApp2 ctx.hMulFn a b
private meta def mkMaxFast (ctx : UbCtx) (a b : Expr) : Expr := mkApp2 ctx.hMaxFn a b

private meta def isNatAdd? (e : Expr) : Option (Expr × Expr) :=
  match e.consumeMData.getAppFn.consumeMData.constName?, e.consumeMData.getAppArgs with
  | some ``HAdd.hAdd, #[_, _, _, _, a, b] => some (a, b)
  | some ``Nat.add, #[a, b] => some (a, b)
  | _, _ => none

private meta def isNatMul? (e : Expr) : Option (Expr × Expr) :=
  match e.consumeMData.getAppFn.consumeMData.constName?, e.consumeMData.getAppArgs with
  | some ``HMul.hMul, #[_, _, _, _, a, b] => some (a, b)
  | some ``Nat.mul, #[a, b] => some (a, b)
  | _, _ => none

private meta def isNatMax? (e : Expr) : Option (Expr × Expr) :=
  match e.consumeMData.getAppFn.consumeMData.constName?, e.consumeMData.getAppArgs with
  | some ``Max.max, #[_, _, a, b] => some (a, b)
  | some ``Nat.max, #[a, b] => some (a, b)
  | _, _ => none

private meta def isNatDiv? (e : Expr) : Option (Expr × Expr) :=
  match e.consumeMData.getAppFn.consumeMData.constName?, e.consumeMData.getAppArgs with
  | some ``HDiv.hDiv, #[_, _, _, _, a, b] => some (a, b)
  | some ``Nat.div, #[a, b] => some (a, b)
  | _, _ => none

private meta def isIte? (e : Expr) : Option (Expr × Expr × Expr × Expr × Expr) :=
  match e.consumeMData.getAppFn.consumeMData.constName?, e.consumeMData.getAppArgs with
  | some ``ite, #[α, c, inst, t, f] => some (α, c, inst, t, f)
  | _, _ => none

private meta partial def evalNatLit? (e : Expr) : Option Nat :=
  let e := e.consumeMData
  if let some n := e.rawNatLit? then some n
  else match e.getAppFn.consumeMData.constName?, e.getAppArgs with
  | some ``OfNat.ofNat, #[_, n, _] => n.consumeMData.rawNatLit?
  | some ``Nat.zero, #[] => some 0
  | some ``Nat.succ, #[a] => (evalNatLit? a).map (· + 1)
  | _, _ => none

/-- Evaluate a small closed `Nat` expression (such as `varIdx (.succ .zero)` or `(32 : PNat).val`). -/
private meta def evalClosedSmallNat? (e : Expr) : MetaM (Option Nat) := do
  if let some n := evalNatLit? e then return some n
  if e.hasFVar then return none
  let e' ← whnf e
  return evalNatLit? e'

private meta def splitConstAdd? (e : Expr) : Option (Nat × Expr) :=
  match isNatAdd? e with
  | some (a, b) => match evalNatLit? a with | some c => if c > 0 then some (c, b) else none | none => none
  | none => none

private meta def splitRightConstAdd? (e : Expr) : Option (Expr × Nat) :=
  match isNatAdd? e with
  | some (a, b) => match evalNatLit? b with | some c => if c > 0 then some (a, c) else none | none => none
  | none => none

private meta def isMaxTerm (e : Expr) : Bool :=
  (isNatMax? e).isSome || match splitRightConstAdd? e with | some (x, _) => (isNatMax? x).isSome | none => false

private meta def combineAdd (ctx : UbCtx) (e a b a' b' pa pb : Expr) (wa wb da db : Nat) :
    Expr × Expr × Nat × Nat :=
  let dcomb := max da db + 1
  match evalNatLit? a', evalNatLit? b' with
  | some na, some nb =>
    let s := mkRawNatLit (na + nb)
    if wa > 0 && wb > 0 && wa + wb + 1 ≤ maxReflWeight && dcomb ≤ maxReflDepth then (s, mkNatLeRefl s, wa + wb + 1, dcomb)
    else if nb == 0 && wb > 0 then (a', pa, 0, 0)
    else if na == 0 && wa > 0 then (b', mkApp3 (mkConst ``nat_zero_add_le) b b' pb, 0, 0)
    else if wb > 0 then (s, mkApp4 (mkConst ``Nat.add_le_add_right) a a' pa (mkRawNatLit nb), 0, 0)
    else if wa > 0 then (s, mkApp4 (mkConst ``Nat.add_le_add_left) b b' pb (mkRawNatLit na), 0, 0)
    else (s, mkApp6 (mkConst ``Nat.add_le_add) a a' b b' pa pb, 0, 0)
  | some 0, none =>
    if wa > 0 then (b', mkApp3 (mkConst ``nat_zero_add_le) b b' pb, 0, 0)
    else (b', mkApp5 (mkConst ``nat_add_zero_l) a b b' pa pb, 0, 0)
  | none, some 0 =>
    if wb > 0 then (a', pa, 0, 0) else (a', mkApp5 (mkConst ``nat_add_zero_r) a b a' pa pb, 0, 0)
  | some c1, none =>
    let c1L := mkRawNatLit c1
    if ctx.foldConstLeft then
      if let some (c2, y) := splitConstAdd? b' then
        let ub := mkAddFast ctx (mkRawNatLit (c1 + c2)) y
        if wa > 0 then (ub, mkApp5 (mkConst ``nat_add_const_l) b (mkRawNatLit c2) y c1L pb, 0, 0)
        else (ub, mkApp7 (mkConst ``nat_add_lit_cs) a b c1L (mkRawNatLit c2) y pa pb, 0, 0)
      else
        let ub := mkAddFast ctx c1L b'
        if wa > 0 && wb > 0 && wa + wb + 1 ≤ maxReflWeight && dcomb ≤ maxReflDepth then (ub, mkNatLeRefl ub, wa + wb + 1, dcomb)
        else if wa > 0 then (ub, mkApp4 (mkConst ``Nat.add_le_add_left) b b' pb c1L, 0, 0)
        else if wb > 0 then (ub, mkApp4 (mkConst ``Nat.add_le_add_right) a c1L pa b', 0, 0)
        else (ub, mkApp6 (mkConst ``Nat.add_le_add) a c1L b b' pa pb, 0, 0)
    else
      let ub := mkAddFast ctx c1L b'
      if wa > 0 && wb > 0 && wa + wb + 1 ≤ maxReflWeight && dcomb ≤ maxReflDepth then (ub, mkNatLeRefl ub, wa + wb + 1, dcomb)
      else if wa > 0 then (ub, mkApp4 (mkConst ``Nat.add_le_add_left) b b' pb c1L, 0, 0)
      else if wb > 0 then (ub, mkApp4 (mkConst ``Nat.add_le_add_right) a c1L pa b', 0, 0)
      else (ub, mkApp6 (mkConst ``Nat.add_le_add) a c1L b b' pa pb, 0, 0)
  | none, some c2 =>
    let c2L := mkRawNatLit c2
    if !ctx.foldConstLeft then
      if wa > 0 && wb > 0 && a' == a && evalNatLit? b == some c2 then (e, mkNatLeRefl e, 1, 0)
      else
        let ub := mkAddFast ctx a' c2L
        if wb > 0 then (ub, mkApp4 (mkConst ``Nat.add_le_add_right) a a' pa c2L, 0, 0)
        else if wa > 0 then (ub, mkApp4 (mkConst ``Nat.add_le_add_left) b c2L pb a', 0, 0)
        else (ub, mkApp6 (mkConst ``Nat.add_le_add) a a' b c2L pa pb, 0, 0)
    else if !ctx.commuteMax && isMaxTerm a' then
      if let some (x, c1) := splitRightConstAdd? a' then
        let ub := mkAddFast ctx x (mkRawNatLit (c1 + c2))
        if wb > 0 then (ub, mkApp5 (mkConst ``nat_add_rconst_r) a x (mkRawNatLit c1) c2L pa, 0, 0)
        else (ub, mkApp7 (mkConst ``nat_add_rconst_lit) a b x (mkRawNatLit c1) c2L pa pb, 0, 0)
      else
        let ub := mkAddFast ctx a' c2L
        if wb > 0 then (ub, mkApp4 (mkConst ``Nat.add_le_add_right) a a' pa c2L, 0, 0)
        else if wa > 0 then (ub, mkApp4 (mkConst ``Nat.add_le_add_left) b c2L pb a', 0, 0)
        else (ub, mkApp6 (mkConst ``Nat.add_le_add) a a' b c2L pa pb, 0, 0)
    else if let some (c1, x) := splitConstAdd? a' then
      let ub := mkAddFast ctx (mkRawNatLit (c1 + c2)) x
      if wb > 0 then (ub, mkApp5 (mkConst ``nat_add_const_r) a (mkRawNatLit c1) x c2L pa, 0, 0)
      else (ub, mkApp7 (mkConst ``nat_add_cs_lit) a b (mkRawNatLit c1) x c2L pa pb, 0, 0)
    else
      let ub := mkAddFast ctx c2L a'
      if wb > 0 then (ub, mkApp4 (mkConst ``nat_add_s_lit) a a' c2L pa, 0, 0)
      else (ub, mkApp6 (mkConst ``nat_add_s_le_lit) a b a' c2L pa pb, 0, 0)
  | none, none =>
    if ctx.foldConstLeft then
      match splitConstAdd? a', splitConstAdd? b' with
      | some (c1, x), some (c2, y) =>
        (mkAddFast ctx (mkRawNatLit (c1 + c2)) (mkAddFast ctx x y),
         mkApp8 (mkConst ``nat_add_cc) a b (mkRawNatLit c1) x (mkRawNatLit c2) y pa pb, 0, 0)
      | some (c1, x), none =>
        (mkAddFast ctx (mkRawNatLit c1) (mkAddFast ctx x b'),
         mkApp7 (mkConst ``nat_add_cs) a b (mkRawNatLit c1) x b' pa pb, 0, 0)
      | none, some (c2, y) =>
        (mkAddFast ctx (mkRawNatLit c2) (mkAddFast ctx a' y),
         mkApp7 (mkConst ``nat_add_sc) a b a' (mkRawNatLit c2) y pa pb, 0, 0)
      | none, none =>
        let ub := mkAddFast ctx a' b'
        if wa > 0 && wb > 0 && wa + wb + 1 ≤ maxReflWeight && dcomb ≤ maxReflDepth then (ub, mkNatLeRefl ub, wa + wb + 1, dcomb)
        else if wb > 0 then (ub, mkApp4 (mkConst ``Nat.add_le_add_right) a a' pa b', 0, 0)
        else if wa > 0 then (ub, mkApp4 (mkConst ``Nat.add_le_add_left) b b' pb a', 0, 0)
        else (ub, mkApp6 (mkConst ``Nat.add_le_add) a a' b b' pa pb, 0, 0)
    else
      let ub := mkAddFast ctx a' b'
      if wa > 0 && wb > 0 && wa + wb + 1 ≤ maxReflWeight && dcomb ≤ maxReflDepth then (ub, mkNatLeRefl ub, wa + wb + 1, dcomb)
      else if wb > 0 then (ub, mkApp4 (mkConst ``Nat.add_le_add_right) a a' pa b', 0, 0)
      else if wa > 0 then (ub, mkApp4 (mkConst ``Nat.add_le_add_left) b b' pb a', 0, 0)
      else (ub, mkApp6 (mkConst ``Nat.add_le_add) a a' b b' pa pb, 0, 0)

private meta def combineEqAdd2 (ctx : UbCtx) (e a b cL : Expr) (nc : Nat) (heq a' b' pa pb : Expr)
    (wa wb da db : Nat) (canShallowRefl : Bool) : Expr × Expr × Nat × Nat :=
  let dcomb := max da db + 1
  match evalNatLit? a', evalNatLit? b' with
  | some na, some nb =>
    let s := mkRawNatLit (na + nb + nc)
    if canShallowRefl && wa > 0 && wb > 0 && wa + wb + 1 ≤ maxBrecWeight && dcomb ≤ maxBrecDepth then (s, mkNatLeRefl s, wa + wb + 1, dcomb)
    else if wa > 0 && wb > 0 then (s, mkApp3 (mkConst ``Nat.le_of_eq) e s heq, 0, 0)
    else if wb > 0 then
      if nc == 1 then (s, mkApp6 (mkConst ``nat_eq_add2_r1) e a (mkRawNatLit na) (mkRawNatLit nb) heq pa, 0, 0)
      else (s, mkApp7 (mkConst ``nat_eq_add2_rrefl) e a (mkRawNatLit na) (mkRawNatLit nb) cL heq pa, 0, 0)
    else if wa > 0 then
      if nc == 1 then (s, mkApp6 (mkConst ``nat_eq_add2_l1) e b (mkRawNatLit na) (mkRawNatLit nb) heq pb, 0, 0)
      else (s, mkApp7 (mkConst ``nat_eq_add2_lrefl) e b (mkRawNatLit na) (mkRawNatLit nb) cL heq pb, 0, 0)
    else if nc == 1 then (s, mkApp8 (mkConst ``nat_eq_add2_1) e a b (mkRawNatLit na) (mkRawNatLit nb) heq pa pb, 0, 0)
    else (s, mkApp9 (mkConst ``nat_eq_add2_lit) e a b (mkRawNatLit na) (mkRawNatLit nb) cL heq pa pb, 0, 0)
  | none, some nb =>
    if ctx.foldConstLeft && (ctx.commuteMax || !isMaxTerm a') then
      if let some (c1, x) := splitConstAdd? a' then
        let ub := mkAddFast ctx (mkRawNatLit (c1 + nb + nc)) x
        if wb > 0 then (ub, mkApp8 (mkConst ``nat_eq_add2_cs_rrefl) e a (mkRawNatLit c1) x (mkRawNatLit nb) cL heq pa, 0, 0)
        else (ub, mkApp10 (mkConst ``nat_eq_add2_cs_lit) e a b (mkRawNatLit c1) x (mkRawNatLit nb) cL heq pa pb, 0, 0)
      else
        let ub := mkAddFast ctx (mkRawNatLit (nb + nc)) a'
        if wb > 0 then (ub, mkApp7 (mkConst ``nat_eq_add2_s_rrefl) e a a' (mkRawNatLit nb) cL heq pa, 0, 0)
        else (ub, mkApp9 (mkConst ``nat_eq_add2_s_lit) e a b a' (mkRawNatLit nb) cL heq pa pb, 0, 0)
    else (mkAddFast ctx (mkAddFast ctx a' (mkRawNatLit nb)) cL, mkApp9 (mkConst ``nat_eq_add2_lit) e a b a' (mkRawNatLit nb) cL heq pa pb, 0, 0)
  | some na, none =>
    if ctx.foldConstLeft && (ctx.commuteMax || !isMaxTerm b') then
      if let some (c2, y) := splitConstAdd? b' then
        let ub := mkAddFast ctx (mkRawNatLit (na + c2 + nc)) y
        if wa > 0 then (ub, mkApp8 (mkConst ``nat_eq_add2_lrefl_cs) e b (mkRawNatLit na) (mkRawNatLit c2) y cL heq pb, 0, 0)
        else (ub, mkApp10 (mkConst ``nat_eq_add2_lit_cs) e a b (mkRawNatLit na) (mkRawNatLit c2) y cL heq pa pb, 0, 0)
      else
        let ub := mkAddFast ctx (mkRawNatLit (na + nc)) b'
        if wa > 0 then (ub, mkApp7 (mkConst ``nat_eq_add2_lrefl_s) e b (mkRawNatLit na) b' cL heq pb, 0, 0)
        else (ub, mkApp9 (mkConst ``nat_eq_add2_lit_s) e a b (mkRawNatLit na) b' cL heq pa pb, 0, 0)
    else (mkAddFast ctx (mkAddFast ctx (mkRawNatLit na) b') cL, mkApp9 (mkConst ``nat_eq_add2_lit) e a b (mkRawNatLit na) b' cL heq pa pb, 0, 0)
  | none, none =>
    if ctx.foldConstLeft then
      match splitConstAdd? a', splitConstAdd? b' with
      | some (c1, x), some (c2, y) =>
        (mkAddFast ctx (mkRawNatLit (c1 + c2 + nc)) (mkAddFast ctx x y),
         mkAppN (mkConst ``nat_eq_add2_cc) #[e, a, b, mkRawNatLit c1, x, mkRawNatLit c2, y, cL, heq, pa, pb], 0, 0)
      | some (c1, x), none =>
        (mkAddFast ctx (mkRawNatLit (c1 + nc)) (mkAddFast ctx x b'),
         mkApp10 (mkConst ``nat_eq_add2_cs) e a b (mkRawNatLit c1) x b' cL heq pa pb, 0, 0)
      | none, some (c2, y) =>
        (mkAddFast ctx (mkRawNatLit (c2 + nc)) (mkAddFast ctx a' y),
         mkApp10 (mkConst ``nat_eq_add2_sc) e a b a' (mkRawNatLit c2) y cL heq pa pb, 0, 0)
      | none, none =>
        (mkAddFast ctx cL (mkAddFast ctx a' b'), mkApp9 (mkConst ``nat_eq_add2_ss) e a b a' b' cL heq pa pb, 0, 0)
    else (mkAddFast ctx (mkAddFast ctx a' b') cL, mkApp9 (mkConst ``nat_eq_add2_lit) e a b a' b' cL heq pa pb, 0, 0)

private meta def combineEqAdd (ctx : UbCtx) (e lhs1 rhs1 heq a' b' pa pb : Expr)
    (wa wb da db : Nat) (canShallowRefl : Bool) : Expr × Expr × Nat × Nat :=
  let dcomb := max da db + 1
  match evalNatLit? a', evalNatLit? b' with
  | some na, some nb =>
    let s := mkRawNatLit (na + nb)
    if canShallowRefl && wa > 0 && wb > 0 && wa + wb + 1 ≤ maxBrecWeight && dcomb ≤ maxBrecDepth then (s, mkNatLeRefl s, wa + wb + 1, dcomb)
    else if wa > 0 && wb > 0 then (s, mkApp3 (mkConst ``Nat.le_of_eq) e s heq, 0, 0)
    else if wb > 0 then (s, mkApp6 (mkConst ``nat_eq_add_rrefl) e lhs1 (mkRawNatLit na) (mkRawNatLit nb) heq pa, 0, 0)
    else if wa > 0 then (s, mkApp6 (mkConst ``nat_eq_add_lrefl) e rhs1 (mkRawNatLit na) (mkRawNatLit nb) heq pb, 0, 0)
    else (s, mkApp8 (mkConst ``nat_eq_add_lit) e lhs1 rhs1 (mkRawNatLit na) (mkRawNatLit nb) heq pa pb, 0, 0)
  | none, some nb =>
    if ctx.foldConstLeft && (ctx.commuteMax || !isMaxTerm a') then
      if let some (c1, x) := splitConstAdd? a' then
        let ub := mkAddFast ctx (mkRawNatLit (c1 + nb)) x
        if wb > 0 then (ub, mkApp7 (mkConst ``nat_eq_add_cs_rrefl) e lhs1 (mkRawNatLit c1) x (mkRawNatLit nb) heq pa, 0, 0)
        else (ub, mkApp9 (mkConst ``nat_eq_add_cs_lit) e lhs1 rhs1 (mkRawNatLit c1) x (mkRawNatLit nb) heq pa pb, 0, 0)
      else (mkAddFast ctx (mkRawNatLit nb) a', mkApp8 (mkConst ``nat_eq_add_s_lit) e lhs1 rhs1 a' (mkRawNatLit nb) heq pa pb, 0, 0)
    else (mkAddFast ctx a' (mkRawNatLit nb), mkApp8 (mkConst ``nat_eq_add_lit) e lhs1 rhs1 a' (mkRawNatLit nb) heq pa pb, 0, 0)
  | some na, none =>
    if ctx.foldConstLeft then
      if let some (c2, y) := splitConstAdd? b' then
        let ub := mkAddFast ctx (mkRawNatLit (na + c2)) y
        if wa > 0 then (ub, mkApp7 (mkConst ``nat_eq_add_lrefl_cs) e rhs1 (mkRawNatLit na) (mkRawNatLit c2) y heq pb, 0, 0)
        else (ub, mkApp9 (mkConst ``nat_eq_add_lit_cs) e lhs1 rhs1 (mkRawNatLit na) (mkRawNatLit c2) y heq pa pb, 0, 0)
      else (mkAddFast ctx (mkRawNatLit na) b', mkApp8 (mkConst ``nat_eq_add_lit) e lhs1 rhs1 (mkRawNatLit na) b' heq pa pb, 0, 0)
    else (mkAddFast ctx (mkRawNatLit na) b', mkApp8 (mkConst ``nat_eq_add_lit) e lhs1 rhs1 (mkRawNatLit na) b' heq pa pb, 0, 0)
  | none, none =>
    if ctx.foldConstLeft then
      match splitConstAdd? a', splitConstAdd? b' with
      | some (c1, x), some (c2, y) =>
        (mkAddFast ctx (mkRawNatLit (c1 + c2)) (mkAddFast ctx x y),
         mkApp10 (mkConst ``nat_eq_add_cc) e lhs1 rhs1 (mkRawNatLit c1) x (mkRawNatLit c2) y heq pa pb, 0, 0)
      | some (c1, x), none =>
        (mkAddFast ctx (mkRawNatLit c1) (mkAddFast ctx x b'),
         mkApp9 (mkConst ``nat_eq_add_cs) e lhs1 rhs1 (mkRawNatLit c1) x b' heq pa pb, 0, 0)
      | none, some (c2, y) =>
        (mkAddFast ctx (mkRawNatLit c2) (mkAddFast ctx a' y),
         mkApp9 (mkConst ``nat_eq_add_sc) e lhs1 rhs1 a' (mkRawNatLit c2) y heq pa pb, 0, 0)
      | none, none => (mkAddFast ctx a' b', mkApp8 (mkConst ``nat_eq_add_lit) e lhs1 rhs1 a' b' heq pa pb, 0, 0)
    else (mkAddFast ctx a' b', mkApp8 (mkConst ``nat_eq_add_lit) e lhs1 rhs1 a' b' heq pa pb, 0, 0)

private meta partial def synthUB (ctx : UbCtx) (depth : Nat) (e : Expr) :
    UbM (Expr × Expr × Nat × Nat) := do
  if depth == 0 then return (e, mkNatLeRefl e, 1, 0)
  let key := (e, ctx.foldConstLeft, ctx.commuteMax)
  if let some res := (← get).memo[key]? then return res
  let res ← synthUBCore ctx (depth - 1) e
  modify fun s => { s with memo := s.memo.insert key res }
  return res
where
  synthUBCore (ctx : UbCtx) (d : Nat) (e : Expr) : UbM (Expr × Expr × Nat × Nat) := do
    let e := e.consumeMData
    let e0 := e.headBeta
    if e0 != e then
      let (u, p, w, rd) ← synthUB ctx d e0
      return (u, p, if w > 0 then w + 1 else 0, if w > 0 then rd + 1 else 0)
    if let .letE _ _ v b _ := e then
      let (u, p, w, rd) ← synthUB ctx d (b.instantiate1 v)
      return (u, p, if w > 0 then w + 1 else 0, if w > 0 then rd + 1 else 0)
    if let some n := evalNatLit? e then
      let lit := mkRawNatLit n; return (lit, mkNatLeRefl lit, 1, 0)
    for rule in ctx.rules do
      if let some (ub1, p1) ← tryApplyRule rule e then
        if ub1 != e then
          let (ub2, p2, w2, _) ← synthUB ctx d ub1
          if w2 > 0 then return (ub2, p1, 0, 0)
          return (ub2, mkApp5 (mkConst ``Nat.le_trans) e ub1 ub2 p1 p2, 0, 0)
    if let some (a, b) := isNatAdd? e then
      let (a', pa, wa, da) ← synthUB ctx d a
      let (b', pb, wb, db) ← synthUB ctx d b
      return combineAdd ctx e a b a' b' pa pb wa wb da db
    if let some (a, b) := isNatMul? e then
      let mulCtx := { ctx with foldConstLeft := false }
      let (a', pa, wa, da) ← synthUB mulCtx d a
      let (b', pb, wb, db) ← synthUB mulCtx d b
      let dcomb := max da db + 1
      match evalNatLit? a', evalNatLit? b' with
      | some na, some nb =>
        let s := mkRawNatLit (na * nb)
        if wa > 0 && wb > 0 && wa + wb + 1 ≤ maxReflWeight && dcomb ≤ maxReflDepth then
          return (s, mkNatLeRefl s, wa + wb + 1, dcomb)
        return (s, mkApp6 (mkConst ``Nat.mul_le_mul) a b a' b' pa pb, 0, 0)
      | some 0, none =>
        let z := mkRawNatLit 0
        if wa > 0 then return (z, mkApp (mkConst ``nat_zero_mul_le) b, 0, 0)
        return (z, mkApp3 (mkConst ``nat_mul_zero_l) a b pa, 0, 0)
      | none, some 0 =>
        let z := mkRawNatLit 0
        if wb > 0 then return (z, mkNatLeRefl z, 1, 0)
        return (z, mkApp3 (mkConst ``nat_mul_zero_r) a b pb, 0, 0)
      | some 1, none =>
        if wa > 0 then return (b', mkApp3 (mkConst ``nat_one_mul_le) b b' pb, 0, 0)
        return (b', mkApp5 (mkConst ``nat_mul_one_l) a b b' pa pb, 0, 0)
      | none, some 1 =>
        if wb > 0 then return (a', mkApp3 (mkConst ``nat_mul_one_le) a a' pa, 0, 0)
        return (a', mkApp5 (mkConst ``nat_mul_one_r) a b a' pa pb, 0, 0)
      | _, _ =>
        let ub := mkMulFast ctx a' b'
        if wa > 0 && wb > 0 && wa + wb + 1 ≤ maxReflWeight && dcomb ≤ maxReflDepth then
          return (ub, mkNatLeRefl ub, wa + wb + 1, dcomb)
        return (ub, mkApp6 (mkConst ``Nat.mul_le_mul) a b a' b' pa pb, 0, 0)
    if let some (a, b) := isNatMax? e then
      let (a', pa, wa, da) ← synthUB ctx d a
      let (b', pb, wb, db) ← synthUB ctx d b
      let dcomb := max da db + 1
      match evalNatLit? a', evalNatLit? b' with
      | some na, some nb =>
        let s := mkRawNatLit (max na nb)
        if wa > 0 && wb > 0 && wa + wb + 1 ≤ maxReflWeight && dcomb ≤ maxReflDepth then
          return (s, mkNatLeRefl s, wa + wb + 1, dcomb)
        return (s, mkApp6 (mkConst ``nat_max_le_max) a a' b b' pa pb, 0, 0)
      | some 0, none =>
        if wa > 0 then return (b', mkApp3 (mkConst ``nat_max_zero_l) b b' pb, 0, 0)
        return (b', mkApp5 (mkConst ``nat_max_same_le) a b b' (mkApp5 (mkConst ``Nat.le_trans) a (mkRawNatLit 0) b' pa (mkApp (mkConst ``Nat.zero_le) b')) pb, 0, 0)
      | none, some 0 =>
        if wb > 0 then return (a', mkApp3 (mkConst ``nat_max_zero_r) a a' pa, 0, 0)
        return (a', mkApp5 (mkConst ``nat_max_same_le) a b a' pa (mkApp5 (mkConst ``Nat.le_trans) b (mkRawNatLit 0) a' pb (mkApp (mkConst ``Nat.zero_le) a')), 0, 0)
      | some na, none =>
        if let some (c2, y) := splitConstAdd? b' then
          if na ≤ c2 then
            return (b', mkApp8 (mkConst ``nat_max_lit_le_const_add) a b (mkRawNatLit na) (mkRawNatLit c2) y pa pb rflBoolTrue, 0, 0)
        let ub := mkMaxFast ctx a' b'
        return (ub, mkApp6 (mkConst ``nat_max_le_max) a a' b b' pa pb, 0, 0)
      | none, some nb =>
        if let some (c1, x) := splitConstAdd? a' then
          if nb ≤ c1 then
            return (a', mkApp8 (mkConst ``nat_max_const_add_le_lit) a b (mkRawNatLit c1) x (mkRawNatLit nb) pa pb rflBoolTrue, 0, 0)
        let ub := mkMaxFast ctx a' b'
        return (ub, mkApp6 (mkConst ``nat_max_le_max) a a' b b' pa pb, 0, 0)
      | none, none =>
        if a' == b' then
          return (a', mkApp5 (mkConst ``nat_max_same_le) a b a' pa pb, 0, 0)
        let ub := mkMaxFast ctx a' b'
        if wa > 0 && wb > 0 && wa + wb + 1 ≤ maxReflWeight && dcomb ≤ maxReflDepth then
          return (ub, mkNatLeRefl ub, wa + wb + 1, dcomb)
        return (ub, mkApp6 (mkConst ``nat_max_le_max) a a' b b' pa pb, 0, 0)
    if let some (a, b) := isNatDiv? e then
      let (a', pa, wa, da) ← synthUB ctx d a
      if let (some na, some nb) := (evalNatLit? a', ← evalClosedSmallNat? b) then
        if nb > 0 then
          let bLit := mkRawNatLit nb
          if (← isDefEq b bLit) then
            let s := mkRawNatLit (na / nb)
            if wa > 0 && wa + 2 ≤ maxReflWeight && da + 1 ≤ maxReflDepth then
              return (s, mkNatLeRefl s, wa + 2, da + 1)
            return (s, mkApp4 (mkConst ``nat_div_le_left) a a' b pa, 0, 0)
      if wa > 0 && a' == a then return (e, mkNatLeRefl e, 1, 0)
      let rhs ← mkAppM ``HDiv.hDiv #[a', b]
      return (rhs, mkApp4 (mkConst ``nat_div_le_left) a a' b pa, 0, 0)
    if e.isAppOfArity ``Nat.succ 1 then
      let a := e.appArg!
      let (a', pa, wa, da) ← synthUB ctx d a
      if let some na := evalNatLit? a' then
        let s := mkRawNatLit (na + 1)
        if wa > 0 && wa + 1 ≤ maxReflWeight && da + 1 ≤ maxReflDepth then
          return (s, mkNatLeRefl s, wa + 1, da + 1)
        return (s, mkApp3 (mkConst ``Nat.succ_le_succ) a a' pa, 0, 0)
      if wa > 0 && a' == a then return (e, mkNatLeRefl e, 1, 0)
      return (mkApp (mkConst ``Nat.succ) a', mkApp3 (mkConst ``Nat.succ_le_succ) a a' pa, 0, 0)
    if let some (α, c, inst, t, f) := isIte? e then
      let (t', pt, wt, _) ← synthUB ctx d t
      let (f', pf, wf, _) ← synthUB ctx d f
      if wt > 0 && wf > 0 && t' == t && f' == f then
        return (e, mkNatLeRefl e, 1, 0)
      let rhs := mkApp5 e.getAppFn α c inst t' f'
      return (rhs, mkApp8 (mkConst ``nat_ite_le_ite) c inst t t' f f' pt pf, 0, 0)
    -- 3. `bits <small closed nat>` constant evaluation (including `bits (varIdx ...)`!)
    let fn := e.getAppFn.consumeMData
    let args := e.getAppArgs
    if let some fName := fn.constName? then
      if isBitsHead fName && args.size == 1 then
        let arg := args[0]!
        let nOpt ← do
          if let some n ← evalClosedSmallNat? arg then
            pure (some n)
          else if let some argHead := arg.consumeMData.getAppFn.consumeMData.constName? then
            if isMeasureHead argHead then
              let (arg', _, _, _) ← synthUB ctx d arg
              pure (evalNatLit? arg')
            else pure none
          else pure none
        if let some n := nOpt then
          if n == 0 then
            let nLit := mkRawNatLit 0
            let lit := mkRawNatLit 1
            if (← isDefEq arg nLit) && (← isDefEq (mkApp fn nLit) lit) then
              return (lit, mkNatLeRefl lit, 2, 1)
          else if n ≤ 1000000000000000000 then
            let nLit := mkRawNatLit n
            let k := Nat.log2 n + 1
            let kLit := mkRawNatLit k
            if (← isDefEq arg nLit) then
              let fnN := mkApp fn nLit
              let logPlus1 := mkAddFast ctx (mkApp2 (mkConst ``Nat.log) (mkRawNatLit 2) nLit) (mkRawNatLit 1)
              let fnNUnf? ← unfoldDefinition? fnN
              let defEqFn ← match fnNUnf? with
                | some u => withTransparency .reducible (isDefEq u logPlus1)
                | none => pure false
              if defEqFn then
                let hfn ← mkEqRefl logPlus1
                let hx ← mkEqRefl nLit
                let p := mkApp8 (mkConst ``nat_bits_le_ble) fn arg nLit kLit hfn hx rflBoolTrue rflBoolTrue
                return (kLit, p, 0, 0)
      -- 3.0 Reduce `Sum.elim f g (.inl x)` / `(.inr y)` directly
      if fName == ``Sum.elim && !args.isEmpty then
        let lastArg := args.back!.consumeMData
        if let some cName := lastArg.getAppFn.consumeMData.constName? then
          if cName == ``Sum.inl || cName == ``Sum.inr then
            let e' ← whnfCore e
            if e' != e then
              let (u, p, _, _) ← synthUB ctx d e'
              return (u, p, 0, 0)
      -- 3.1 Evaluate concrete `Subtype.val` / `PNat.val` / closed `Nat` wrappers
      if (fName == ``Subtype.val || fName == `PNat.val) && !e.hasFVar then
        if let some n ← evalClosedSmallNat? e then
          let lit := mkRawNatLit n
          if (← isDefEq e lit) then
            return (lit, mkNatLeRefl lit, 0, 0)
      -- 3a. If outer head itself is in unfoldDefs, unfold it one step
      if ctx.unfoldDefs.contains fName then
        if let some e' ← unfoldDefinition? e then
          let (u, p, _, _) ← synthUB ctx d e'
          return (u, p, 0, 0)
      -- 3b. If outer head is a measure function, inspect its last argument
      if isMeasureHead fName && !args.isEmpty then
        let lastIdx := args.size - 1
        let ast := args[lastIdx]!.consumeMData
        let ast0 := ast.headBeta
        if ast0 != ast then
          let (u, p, w, rd) ← synthUB ctx d (mkAppN fn (args.set! lastIdx ast0))
          return (u, p, if w > 0 then w + 1 else 0, if w > 0 then rd + 1 else 0)
        if let .letE _ _ v b _ := ast then
          let (u, p, w, rd) ← synthUB ctx d (mkAppN fn (args.set! lastIdx (b.instantiate1 v)))
          return (u, p, if w > 0 then w + 1 else 0, if w > 0 then rd + 1 else 0)
        -- Handle `if c then x else y` inside the AST argument
        if let some (α, c, inst, x, y) := isIte? ast then
          let ex := mkAppN fn (args.set! lastIdx x)
          let ey := mkAppN fn (args.set! lastIdx y)
          let (ux, px, _, _) ← synthUB ctx d ex
          let (uy, py, _, _) ← synthUB ctx d ey
          let fLam ← withLocalDeclD `x α fun xv =>
            mkLambdaFVars #[xv] (mkAppN fn (args.set! lastIdx xv))
          let rhs ← mkAppOptM ``ite #[some (mkConst ``Nat), some c, some inst, some ux, some uy]
          let p ← mkAppOptM ``apply_ite_le #[some α, some fLam, some c, some inst,
            some x, some y, some ux, some uy, some px, some py]
          return (rhs, p, 0, 0)
        -- Unfold wrapper / user-requested / auto-unfold definition at head of AST argument
        if let some astHead := ast.getAppFn.consumeMData.constName? then
          let env ← getEnv
          let isCtor := env.isConstructor astHead
          let shouldUnfold :=
            ctx.unfoldDefs.contains astHead ||
            ctx.varWrapperHeads.contains astHead ||
            (ctx.autoUnfold && !isCtor && !ctx.noUnfoldDefs.contains astHead &&
              !isAutoUnfoldBlocked astHead &&
              match env.find? astHead with | some (.defnInfo _) => true | _ => false)
          if shouldUnfold then
            if let some ast' ← unfoldDefinition? ast then
              if ast' != ast then
                let (u, p, w, rd) ← synthUB ctx d (mkAppN fn (args.set! lastIdx ast'))
                if ctx.varWrapperHeads.contains astHead then
                  return (u, p, if w > 0 then w + 1 else 0, if w > 0 then rd + 1 else 0)
                return (u, p, 0, 0)
          -- Only reduce the measure function when the AST head is a constructor!
          if isCtor then
            if let some (e', heq?, canShallowRefl) ← tryEqnStep fName e then
              match heq? with
              | none =>
                let (ub, p, _, _) ← synthUB ctx d e'
                return (ub, p, 0, 0)
              | some heq =>
                if let some n := evalNatLit? e' then
                  let lit := mkRawNatLit n
                  if canShallowRefl then
                    return (lit, mkNatLeRefl lit, 1, 1)
                  return (lit, mkApp3 (mkConst ``Nat.le_of_eq) e lit heq, 0, 0)
                if let some (lhs1, rhs1) := isNatAdd? e' then
                  if let some nc := evalNatLit? rhs1 then
                    let cL := mkRawNatLit nc
                    if let some (a, b) := isNatAdd? lhs1 then
                      let (a', pa, wa, da) ← synthUB ctx d a
                      let (b', pb, wb, db) ← synthUB ctx d b
                      return combineEqAdd2 ctx e a b cL nc heq a' b' pa pb wa wb da db canShallowRefl
                    else
                      let (a', pa, wa, da) ← synthUB ctx d lhs1
                      if let some na := evalNatLit? a' then
                        let s := mkRawNatLit (na + nc)
                        if canShallowRefl && wa > 0 && wa + 1 ≤ maxBrecWeight && da + 1 ≤ maxBrecDepth then
                          return (s, mkNatLeRefl s, wa + 1, da + 1)
                        if wa > 0 then return (s, mkApp3 (mkConst ``Nat.le_of_eq) e s heq, 0, 0)
                        if nc == 1 then return (s, mkApp5 (mkConst ``nat_eq_add1_1) e lhs1 (mkRawNatLit na) heq pa, 0, 0)
                        return (s, mkApp6 (mkConst ``nat_eq_add1_lit) e lhs1 (mkRawNatLit na) cL heq pa, 0, 0)
                      if !ctx.commuteMax && isMaxTerm a' then
                        if let some (x, c1) := splitRightConstAdd? a' then
                          return (mkAddFast ctx x (mkRawNatLit (c1 + nc)),
                            mkApp7 (mkConst ``nat_eq_add1_rconst) e lhs1 x (mkRawNatLit c1) cL heq pa, 0, 0)
                        return (mkAddFast ctx a' cL, mkApp6 (mkConst ``nat_eq_add1_lit) e lhs1 a' cL heq pa, 0, 0)
                      if ctx.foldConstLeft then
                        if let some (c1, x) := splitConstAdd? a' then
                          return (mkAddFast ctx (mkRawNatLit (c1 + nc)) x,
                            mkApp7 (mkConst ``nat_eq_add1_cs) e lhs1 (mkRawNatLit c1) x cL heq pa, 0, 0)
                        return (mkAddFast ctx cL a', mkApp6 (mkConst ``nat_eq_add1_sym) e lhs1 a' cL heq pa, 0, 0)
                      return (mkAddFast ctx a' cL, mkApp6 (mkConst ``nat_eq_add1_lit) e lhs1 a' cL heq pa, 0, 0)
                  else if let some nc := evalNatLit? lhs1 then
                    let cL := mkRawNatLit nc
                    let (a', pa, wa, da) ← synthUB ctx d rhs1
                    if let some na := evalNatLit? a' then
                      let s := mkRawNatLit (nc + na)
                      if canShallowRefl && wa > 0 && wa + 1 ≤ maxBrecWeight && da + 1 ≤ maxBrecDepth then
                        return (s, mkNatLeRefl s, wa + 1, da + 1)
                      if wa > 0 then return (s, mkApp3 (mkConst ``Nat.le_of_eq) e s heq, 0, 0)
                      return (s, mkApp6 (mkConst ``nat_eq_ladd1_lit) e cL rhs1 (mkRawNatLit na) heq pa, 0, 0)
                    if ctx.foldConstLeft then
                      if let some (c1, x) := splitConstAdd? a' then
                        return (mkAddFast ctx (mkRawNatLit (nc + c1)) x,
                          mkApp7 (mkConst ``nat_eq_ladd1_cs) e cL rhs1 (mkRawNatLit c1) x heq pa, 0, 0)
                    return (mkAddFast ctx cL a', mkApp6 (mkConst ``nat_eq_ladd1_lit) e cL rhs1 a' heq pa, 0, 0)
                  else
                    let (a', pa, wa, da) ← synthUB ctx d lhs1
                    let (b', pb, wb, db) ← synthUB ctx d rhs1
                    return combineEqAdd ctx e lhs1 rhs1 heq a' b' pa pb wa wb da db canShallowRefl
                let (ub, p, w, rd) ← synthUB ctx d e'
                if canShallowRefl && w > 0 && w + 1 ≤ maxBrecWeight && rd + 1 ≤ maxBrecDepth then
                  return (ub, p, w + 1, rd + 1)
                if w > 0 then
                  return (ub, mkApp3 (mkConst ``Nat.le_of_eq) e ub heq, 0, 0)
                return (ub, mkApp5 (mkConst ``nat_le_of_eq_le) e e' ub heq p, 0, 0)
            if let some e' ← unfoldDefinition? e then
              let e'' ← whnfCore e'
              if e'' != e then
                let (u, p, w, rd) ← synthUB ctx d e''
                return (u, p, if w > 0 then w + 1 else 0, if w > 0 then rd + 1 else 0)
            -- Handle projections like `Ops.cost (atomicSessionOps ...) (.inl ...)`
            let e' ← whnf e
            if e' != e && e'.getAppFn.consumeMData.constName? != some fName then
              let (u, p, _, _) ← synthUB ctx d e'
              return (u, p, 0, 0)
    return (e, mkNatLeRefl e, 1, 0)

private meta def resolveUnfoldName (stx : Term) : TacticM Name := do
  match stx with
  | `($id:ident) => resolveGlobalConstNoOverload id
  | _ => throwError "rdsl_ub: expected constant name in unfold list, got {stx}"

private meta partial def normRawLits (e : Expr) : Expr :=
  match e with
  | .lit (.natVal n) => mkNatLit n
  | .app f a =>
    if e.isAppOfArity ``OfNat.ofNat 3 then e
    else mkApp (normRawLits f) (normRawLits a)
  | .mdata md b => .mdata md (normRawLits b)
  | _ => e

/-! ### Meta Mirror of Reflective `PolyTerm` Solver -/

private meta inductive MPolyTerm where
  | const (n : Nat) | var (i : Nat)
  | add (a b : MPolyTerm) | mul (a b : MPolyTerm) | max (a b : MPolyTerm)

private meta def mMonoCmp : List Nat → List Nat → Int
  | [], [] => 0 | [], _ :: _ => -1 | _ :: _, [] => 1
  | a :: as, b :: bs => if a == b then mMonoCmp as bs else if a < b then -1 else 1

private meta def mMonoInsert (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: bs => if a ≤ b then a :: b :: bs else b :: mMonoInsert a bs

private meta def mMonoMul : List Nat → List Nat → List Nat
  | [], bs => bs
  | a :: as, bs => mMonoInsert a (mMonoMul as bs)

private meta def mPolyInsertAdd (m : List Nat) (c : Nat) :
    List (List Nat × Nat) → List (List Nat × Nat)
  | [] => if c == 0 then [] else [(m, c)]
  | (m', c') :: rest =>
    match mMonoCmp m m' with
    | -1 => if c == 0 then (m', c') :: rest else (m, c) :: (m', c') :: rest
    | 0 => (m', c + c') :: rest
    | _ => (m', c') :: mPolyInsertAdd m c rest

private meta def mPolyAdd : List (List Nat × Nat) → List (List Nat × Nat) → List (List Nat × Nat)
  | [], q => q
  | (m, c) :: ps, q => mPolyInsertAdd m c (mPolyAdd ps q)

private meta def mPolyExtract (m : List Nat) : List (List Nat × Nat) → Nat × List (List Nat × Nat)
  | [] => (0, [])
  | (m', c') :: rest =>
    if mMonoCmp m m' == 0 then (c', rest)
    else let r := mPolyExtract m rest; (r.1, (m', c') :: r.2)

private meta def mPolyMax : List (List Nat × Nat) → List (List Nat × Nat) → List (List Nat × Nat)
  | [], q => q
  | (m, c) :: ps, q => let r := mPolyExtract m q; mPolyInsertAdd m (max c r.1) (mPolyMax ps r.2)

private meta def mPolyMin : List (List Nat × Nat) → List (List Nat × Nat) → List (List Nat × Nat)
  | [], _ => []
  | (m, c) :: ps, q => let r := mPolyExtract m q; mPolyInsertAdd m (min c r.1) (mPolyMin ps r.2)

private meta def mPolyMulTerm (m : List Nat) (c : Nat) :
    List (List Nat × Nat) → List (List Nat × Nat)
  | [] => []
  | (m', c') :: rest => (mMonoMul m m', c * c') :: mPolyMulTerm m c rest

private meta def mPolyMul : List (List Nat × Nat) → List (List Nat × Nat) → List (List Nat × Nat)
  | [], _ => []
  | (m, c) :: ps, q => mPolyAdd (mPolyMulTerm m c q) (mPolyMul ps q)

private meta def mPolyConsume (m : List Nat) (c : Nat) :
    List (List Nat × Nat) → Option (List (List Nat × Nat))
  | [] => if c == 0 then some [] else none
  | (m', c') :: rest =>
    if mMonoCmp m m' == 0 then if c ≤ c' then some ((m', c' - c) :: rest) else none
    else (mPolyConsume m c rest).map fun rest' => (m', c') :: rest'

private meta def mPolyLe : List (List Nat × Nat) → List (List Nat × Nat) → Bool
  | [], _ => true
  | (m, c) :: ps, q => match mPolyConsume m c q with | some q' => mPolyLe ps q' | none => false

private meta def MPolyTerm.toUpper : MPolyTerm → List (List Nat × Nat)
  | .const n => if n == 0 then [] else [([], n)]
  | .var i => [([i], 1)]
  | .add a b => mPolyAdd a.toUpper b.toUpper
  | .mul a b => mPolyMul a.toUpper b.toUpper
  | .max a b => mPolyMax a.toUpper b.toUpper

private meta def MPolyTerm.toLower : MPolyTerm → List (List Nat × Nat)
  | .const n => if n == 0 then [] else [([], n)]
  | .var i => [([i], 1)]
  | .add a b => mPolyAdd a.toLower b.toLower
  | .mul a b => mPolyMul a.toLower b.toLower
  | .max a b => mPolyMin a.toLower b.toLower

private meta def MPolyTerm.quote : MPolyTerm → Expr
  | .const n => mkApp (mkConst ``PolyTerm.const) (mkRawNatLit n)
  | .var i => mkApp (mkConst ``PolyTerm.var) (mkRawNatLit i)
  | .add a b => mkApp2 (mkConst ``PolyTerm.add) a.quote b.quote
  | .mul a b => mkApp2 (mkConst ``PolyTerm.mul) a.quote b.quote
  | .max a b => mkApp2 (mkConst ``PolyTerm.max) a.quote b.quote

private meta def MPolyTerm.evalExpr (hAdd hMul hMax : Expr) (atoms : Array Expr) : MPolyTerm → Expr
  | .const n => mkRawNatLit n
  | .var i => atoms[i]!
  | .add a b => mkApp2 hAdd (a.evalExpr hAdd hMul hMax atoms) (b.evalExpr hAdd hMul hMax atoms)
  | .mul a b => mkApp2 hMul (a.evalExpr hAdd hMul hMax atoms) (b.evalExpr hAdd hMul hMax atoms)
  | .max a b => mkApp2 hMax (a.evalExpr hAdd hMul hMax atoms) (b.evalExpr hAdd hMul hMax atoms)

private meta def MPolyTerm.hasVar (v : Nat) : MPolyTerm → Bool
  | .const _ => false
  | .var i => i == v
  | .add a b | .mul a b | .max a b => a.hasVar v || b.hasVar v

private meta def quoteNatList (atoms : Array Expr) : Expr :=
  let natTy := mkConst ``Nat
  let nilE := mkApp (mkConst ``List.nil [Level.zero]) natTy
  let consFn := mkApp (mkConst ``List.cons [Level.zero]) natTy
  atoms.foldr (fun x acc => mkApp2 consFn x acc) nilE

private meta def findOrAddAtom (e : Expr) (allowNew : Bool) (recordRhs : Bool := false) :
    StateRefT (Array Expr × Array Expr) MetaM (Option Nat) := do
  let (arrL, arrR) ← get
  for i in [:arrL.size] do
    if arrL[i]! == e then return some i
  if recordRhs then
    for i in [:arrR.size] do
      if arrR[i]! == e then return some i
  for i in [:arrL.size] do
    if (← withTransparency .reducible (isDefEq arrL[i]! e)) then
      if recordRhs && arrR[i]! == arrL[i]! then
        set (arrL, arrR.set! i e)
      return some i
  if !allowNew then return none
  set (arrL.push e, arrR.push e)
  return some arrL.size

private meta partial def reifyPoly (allowNew : Bool) (e : Expr) (recordRhs : Bool := false) :
    StateRefT (Array Expr × Array Expr) MetaM (Option MPolyTerm) := do
  let e := e.consumeMData
  if let some n := evalNatLit? e then return some (.const n)
  if e.isAppOfArity ``Nat.succ 1 then
    let some a ← reifyPoly allowNew e.appArg! recordRhs | return none
    return some (.add a (.const 1))
  if let some (a, b) := isNatAdd? e then
    let some ta ← reifyPoly allowNew a recordRhs | return none
    let some tb ← reifyPoly allowNew b recordRhs | return none
    return some (.add ta tb)
  if let some (a, b) := isNatMul? e then
    let some ta ← reifyPoly allowNew a recordRhs | return none
    let some tb ← reifyPoly allowNew b recordRhs | return none
    return some (.mul ta tb)
  if let some (a, b) := isNatMax? e then
    let some ta ← reifyPoly allowNew a recordRhs | return none
    let some tb ← reifyPoly allowNew b recordRhs | return none
    return some (.max ta tb)
  let some idx ← findOrAddAtom e allowNew recordRhs | return none
  return some (.var idx)

/-- Prove `a = b` (for `a b : Nat` defeq) without letting the kernel unfold a shared
    recursive head constant (e.g. `Expr.cost`, `exprSizeW`, `exprExcessUB`): abstracting
    the head constant into a lambda binder forces kernel `isDefEq` straight to `is_def_eq_args`. -/
private meta def mkFastNatAtomEq (a b : Expr) : MetaM Expr := do
  let natTy := mkConst ``Nat
  let rflB := mkApp2 (mkConst ``Eq.refl [Level.one]) natTy b
  if a == b then return rflB
  let fnA := a.getAppFn
  let fnB := b.getAppFn
  let argsA := a.getAppArgs
  let argsB := b.getAppArgs
  if fnA == fnB && argsA.size == argsB.size && argsA.size > 0 then
    if let .const nm lvls := fnA then
      if let some ci := (← getEnv).find? nm then
        let fnTy := ci.instantiateTypeLevelParams lvls
        let bvar0 := Expr.bvar 0
        let aApp := mkAppN bvar0 (argsA.map (·.liftLooseBVars 0 1))
        let bApp := mkAppN bvar0 (argsB.map (·.liftLooseBVars 0 1))
        let eqTy := mkApp3 (mkConst ``Eq [Level.one]) natTy aApp bApp
        let lamBody := mkApp2 (mkConst ``id [Level.zero]) eqTy (mkApp2 (mkConst ``Eq.refl [Level.one]) natTy bApp)
        let cand := mkApp (Expr.lam `_F fnTy lamBody .default) fnA
        if (← withTransparency .default (isTypeCorrect cand)) then
          return cand
  return rflB

private meta def buildEnvEqPrf? (atomsL atomsR : Array Expr) : MetaM (Option Expr) := do
  let mut lastDiff : Option Nat := none
  for i in [:atomsL.size] do
    if atomsL[i]! != atomsR[i]! then lastDiff := some i
  let some kLast := lastDiff | return none
  let natTy := mkConst ``Nat
  let nilE := mkApp (mkConst ``List.nil [Level.zero]) natTy
  let consFn := mkApp (mkConst ``List.cons [Level.zero]) natTy
  let mut tailL := nilE
  for idx in [:atomsL.size - 1 - kLast] do
    let i := atomsL.size - 1 - idx
    tailL := mkApp2 consFn atomsL[i]! tailL
  let mut tailR := tailL
  let mut accPrf? : Option Expr := none
  for idx in [:kLast + 1] do
    let i := kLast - idx
    let a := atomsL[i]!
    let b := atomsR[i]!
    match accPrf? with
    | none =>
      let hHead ← mkFastNatAtomEq a b
      accPrf? := some (mkApp5 (mkConst ``list_cons_eq_head [Level.zero]) natTy a b tailL hHead)
    | some accPrf =>
      if a == b then
        accPrf? := some (mkApp5 (mkConst ``list_cons_eq_tail [Level.zero]) natTy a tailL tailR accPrf)
      else
        let hHead ← mkFastNatAtomEq a b
        accPrf? := some (mkApp7 (mkConst ``list_cons_eq_of_eq [Level.zero]) natTy a b tailL tailR hHead accPrf)
    tailL := mkApp2 consFn a tailL
    tailR := mkApp2 consFn b tailR
  return accPrf?

private meta def extractNatLt? (e : Expr) : Option (Expr × Expr) :=
  let e := e.consumeMData
  match e.getAppFn.consumeMData.constName?, e.getAppArgs with
  | some ``LT.lt, #[_, _, a, b] => some (a, b)
  | some ``Nat.lt, #[a, b] => some (a, b)
  | _, _ => none

private meta def removeOneVar (v : Nat) : List Nat → Option (List Nat)
  | [] => none
  | a :: as => if a == v then some as else (removeOneVar v as).map (a :: ·)

private meta def monoToTerm (m : List Nat) (k : Nat) : MPolyTerm :=
  let base := m.foldl (fun acc v => match acc with | none => some (.var v) | some t => some (.mul t (.var v))) none
  match base with
  | none => .const k
  | some t => if k == 1 then t else .mul (.const k) t

private meta partial def tryPolySolveGoal (g : MVarId) : MetaM Bool := do
  g.withContext do
    let target ← instantiateMVars (← g.getType)
    let some (ub, rhs) := extractNatLe? target | return false
    if ub == rhs || (← withTransparency .reducible (isDefEq ub rhs)) then
      g.assign (mkNatLeRefl rhs); return true
    if let (some nu, some nr) := (evalNatLit? ub, evalNatLit? rhs) then
      if nu ≤ nr then
        g.assign (mkApp3 (mkConst ``nat_le_of_ble) (mkRawNatLit nu) (mkRawNatLit nr) rflBoolTrue)
        return true
    if let some (_, c, inst, t, f) := isIte? ub then
      let saved ← saveState
      let mt ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``LE.le #[t, rhs])
      let mf ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``LE.le #[f, rhs])
      if (← tryPolySolveGoal mt.mvarId!) && (← tryPolySolveGoal mf.mvarId!) then
        let prf := mkApp7 (mkConst ``nat_ite_le_of_le) c inst t f rhs
          (← instantiateMVars mt) (← instantiateMVars mf)
        g.assign prf; return true
      restoreState saved
    let ((lt?, rt?), (atoms, atomsR)) ← (do
      let lt? ← reifyPoly true ub false
      let rt? ← reifyPoly true rhs true
      return (lt?, rt?)).run (#[], #[])
    let (some lt, some rt) := (lt?, rt?) | return false
    if atoms.size > 96 then return false
    let upL := lt.toUpper
    let loR := rt.toLower
    if upL.length > 160 || loR.length > 160 then return false
    let envE := quoteNatList atoms
    let hEnv? ← buildEnvEqPrf? atoms atomsR
    if mPolyLe upL loR then
      match hEnv? with
      | some hEnv =>
        g.assign (mkApp6 (mkConst ``polyTerm_le_of_check_env_eq) envE (quoteNatList atomsR) hEnv lt.quote rt.quote rflBoolTrue)
      | none =>
        g.assign (mkApp4 (mkConst ``polyTerm_le_of_check) envE lt.quote rt.quote rflBoolTrue)
      return true
    -- Greedy Farkas pass using local Nat `≤`, `<`, `=` hypotheses over existing `atoms`
    let mut hyps : Array (MPolyTerm × MPolyTerm × Expr) := #[]
    let lctx ← getLCtx
    for ldecl in lctx do
      if ldecl.isImplementationDetail then continue
      let ty ← instantiateMVars ldecl.type
      if let some (a, b) := extractNatLe? ty then
        if let (some ta, some tb) := ((← (reifyPoly false a).run (atoms, atomsR)).1, (← (reifyPoly false b).run (atoms, atomsR)).1) then
          hyps := hyps.push (ta, tb, ldecl.toExpr)
      else if let some (a, b) := extractNatLt? ty then
        if let (some ta, some tb) := ((← (reifyPoly false a).run (atoms, atomsR)).1, (← (reifyPoly false b).run (atoms, atomsR)).1) then
          hyps := hyps.push (.add ta (.const 1), tb, ldecl.toExpr)
      else if let some (a, b) := extractEq? ty then
        if (← inferType a).isConstOf ``Nat then
          if let (some ta, some tb) := ((← (reifyPoly false a).run (atoms, atomsR)).1, (← (reifyPoly false b).run (atoms, atomsR)).1) then
            hyps := hyps.push (ta, tb, mkApp3 (mkConst ``Nat.le_of_eq) a b ldecl.toExpr)
            hyps := hyps.push (tb, ta, mkApp3 (mkConst ``Nat.le_of_eq) b a (mkApp4 (mkConst ``Eq.symm [Level.one]) (mkConst ``Nat) a b ldecl.toExpr))
    if hyps.isEmpty then return false
    let z := mkRawNatLit 0
    let hAdd := (← mkAppM ``HAdd.hAdd #[z, z]).appFn!.appFn!
    let hMul := (← mkAppM ``HMul.hMul #[z, z]).appFn!.appFn!
    let hMax := (← mkAppM ``Max.max #[z, z]).appFn!.appFn!
    let mut lAcc? : Option MPolyTerm := none
    let mut rAcc? : Option MPolyTerm := none
    let mut hAcc? : Option Expr := none
    let mut curL := upL
    let mut curR := loR
    for _ in [:20] do
      if mPolyLe curL curR then break
      -- Compute deficits (cL > cR) and surpluses (cR > cL)
      let mut defs : Array (List Nat × Nat) := #[]
      let mut remR := curR
      for (m, cL) in curL do
        let (cR, remR') := mPolyExtract m remR
        remR := remR'
        if cL > cR then defs := defs.push (m, cL - cR)
      let mut surps : Array (List Nat × Nat) := #[]
      for (m, cR) in curR do
        let (cL, _) := mPolyExtract m curL
        if cR > cL then surps := surps.push (m, cR - cL)
      let mut stepOpt : Option (MPolyTerm × MPolyTerm × Expr) := none
      for (mDef, d) in defs do
        if stepOpt.isSome then break
        for (hl, hr, hPrf) in hyps do
          if stepOpt.isSome then break
          match hl, hr with
          | .const c, .var j =>
            if c > 0 then
              let mNeed := mMonoInsert j mDef
              for (mS, s) in surps do
                if mMonoCmp mS mNeed == 0 && s > 0 then
                  let k := min s ((d + c - 1) / c)
                  let mult := monoToTerm mDef k
                  let multE := mult.evalExpr hAdd hMul hMax atoms
                  let hlE := hl.evalExpr hAdd hMul hMax atoms
                  let hrE := hr.evalExpr hAdd hMul hMax atoms
                  let stepPrf := mkApp4 (mkConst ``Nat.mul_le_mul_left) hlE hrE multE hPrf
                  stepOpt := some (.mul mult hl, .mul mult hr, stepPrf)
                  break
          | .var i, _ =>
            if !hr.hasVar i then
              if let some m0 := removeOneVar i mDef then
                let mult := monoToTerm m0 d
                let multE := mult.evalExpr hAdd hMul hMax atoms
                let hlE := hl.evalExpr hAdd hMul hMax atoms
                let hrE := hr.evalExpr hAdd hMul hMax atoms
                let stepPrf := mkApp4 (mkConst ``Nat.mul_le_mul_left) hlE hrE multE hPrf
                stepOpt := some (.mul mult hl, .mul mult hr, stepPrf)
          | _, _ => pure ()
      let some (sl, sr, sh) := stepOpt | break
      curL := mPolyAdd curL sr.toUpper
      curR := mPolyAdd curR sl.toLower
      match lAcc?, rAcc?, hAcc? with
      | none, none, none => lAcc? := some sl; rAcc? := some sr; hAcc? := some sh
      | some la, some ra, some ha =>
        let laE := la.evalExpr hAdd hMul hMax atoms
        let raE := ra.evalExpr hAdd hMul hMax atoms
        let slE := sl.evalExpr hAdd hMul hMax atoms
        let srE := sr.evalExpr hAdd hMul hMax atoms
        lAcc? := some (.add la sl)
        rAcc? := some (.add ra sr)
        hAcc? := some (mkApp6 (mkConst ``Nat.add_le_add) laE raE slE srE ha sh)
      | _, _, _ => break
    if !mPolyLe curL curR then return false
    let (some lAcc, some rAcc, some hAcc) := (lAcc?, rAcc?, hAcc?) | return false
    let prf := match hEnv? with
      | some hEnv =>
        mkApp9 (mkConst ``polyTerm_le_of_check_with_le_env_eq)
          envE (quoteNatList atomsR) hEnv lt.quote rt.quote lAcc.quote rAcc.quote hAcc rflBoolTrue
      | none =>
        mkApp7 (mkConst ``polyTerm_le_of_check_with_le)
          envE lt.quote rt.quote lAcc.quote rAcc.quote hAcc rflBoolTrue
    g.assign prf
    return true

private meta def runRdslUbStep (autoUnfold : Bool) (unfoldStxs : Array Term)
    (noUnfoldStxs : Array Term) (ruleStxs : Array Term) (normForCaller : Bool := true)
    (initSt : UbState := {}) : TacticM UbState := do
  withMainContext do
    let mut unfoldDefs : NameSet := {}
    for stx in unfoldStxs do
      let n ← resolveUnfoldName stx
      unfoldDefs := unfoldDefs.insert n
    let mut noUnfoldDefs : NameSet := {}
    for stx in noUnfoldStxs do
      let n ← resolveUnfoldName stx
      noUnfoldDefs := noUnfoldDefs.insert n
    let mut rules : Array RuleEntry := #[]
    for stx in ruleStxs do
      let thmExpr ←
        match stx with
        | `($id:ident) =>
          let lctx ← getLCtx
          if let some ldecl := lctx.findFromUserName? id.getId then
            pure ldecl.toExpr
          else
            let n ← resolveGlobalConstNoOverload id
            mkConstWithFreshMVarLevels n
        | _ => do
          let e ← elabTerm stx none
          let e ← instantiateMVars e
          let res ← abstractMVars e
          pure res.expr
      let entries ← mkRuleEntries thmExpr
      if entries.isEmpty then
        throwError "rdsl_ub: rule `{stx}` is neither a `Nat` inequality `≤`, equality `=`, nor conjunction thereof"
      rules := rules ++ entries
    let z := mkRawNatLit 0
    let hAddFn := (← mkAppM ``HAdd.hAdd #[z, z]).appFn!.appFn!
    let hMulFn := (← mkAppM ``HMul.hMul #[z, z]).appFn!.appFn!
    let hMaxFn := (← mkAppM ``Max.max #[z, z]).appFn!.appFn!
    let ctx : UbCtx := {
      unfoldDefs, noUnfoldDefs, autoUnfold, foldConstLeft := true, commuteMax := !normForCaller,
      rules, varWrapperHeads := defaultVarWrappers, hAddFn, hMulFn, hMaxFn
    }
    let goal ← getMainGoal
    let target ← instantiateMVars (← goal.getType)
    let some (lhs, rhs) := extractNatLe? target
      | throwError "rdsl_ub: goal must be a `Nat` inequality `lhs ≤ rhs`, got {target}"
    let ((ub0, prf, w, _), st') ← (synthUB ctx 256 lhs).run initSt
    let ub := if normForCaller then normRawLits ub0 else ub0
    let newGoalType ← mkAppM ``LE.le #[ub, rhs]
    let newGoal ← mkFreshExprSyntheticOpaqueMVar newGoalType
    if w > 0 then
      goal.assign newGoal
    else
      goal.assign (mkApp5 (mkConst ``Nat.le_trans) lhs ub rhs prf newGoal)
    replaceMainGoal [newGoal.mvarId!]
    return st'

private meta def finishRdslGoal : TacticM Unit := do
  let g ← getMainGoal
  if (← tryPolySolveGoal g) then
    setGoals []
    return
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  let g' ← g.change (normRawLits ty)
  setGoals [g']
  try evalTactic (← `(tactic| simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub, Nat.add_zero, Nat.zero_add, Nat.mul_one, Nat.one_mul]))
  catch _ => pure ()
  let gs ← getGoals
  let mut rem : List MVarId := []
  for sg in gs do
    if !(← tryPolySolveGoal sg) then
      rem := rem ++ [sg]
  setGoals rem
  if !(← getGoals).isEmpty then
    try evalTactic (← `(tactic| omega))
    catch _ =>
      evalTactic (← `(tactic| split_ifs))
      let gs2 ← getGoals
      let mut rem2 : List MVarId := []
      for sg in gs2 do
        if !(← tryPolySolveGoal sg) then
          rem2 := rem2 ++ [sg]
      setGoals rem2
      for sg in rem2 do
        setGoals [sg]
        evalTactic (← `(tactic| omega))
      setGoals []

private meta partial def splitAndGoals (g : MVarId) : TacticM (List MVarId) := do
  let ty ← instantiateMVars (← g.getType)
  if ty.consumeMData.isAppOfArity ``And 2 then
    let gs ← g.apply (mkConst ``And.intro)
    let mut acc := []
    for g' in gs do
      acc := acc ++ (← splitAndGoals g')
    return acc
  else
    return [g]

private meta def runRdslUbAll (autoUnfold : Bool) (unfoldStxs : Array Term)
    (noUnfoldStxs : Array Term) (ruleStxs : Array Term) : TacticM Unit :=
  focus do
    let g ← getMainGoal
    let subgoals ← splitAndGoals g
    let mut remaining : List MVarId := []
    let mut st : UbState := {}
    for sg in subgoals do
      setGoals [sg]
      st ← runRdslUbStep autoUnfold unfoldStxs noUnfoldStxs ruleStxs (normForCaller := false) st
      finishRdslGoal
      remaining := remaining ++ (← getGoals)
    setGoals remaining

syntax (name := rdslUbStep) "rdsl_ub_step" (" [" term,* "]")? (" using" " [" term,* "]")? : tactic
syntax (name := rdslUb) "rdsl_ub" (" [" term,* "]")? (" using" " [" term,* "]")? : tactic
syntax (name := rdslUbStepAuto) "rdsl_ub_step!" (" keeping" " [" term,* "]")? (" using" " [" term,* "]")? : tactic
syntax (name := rdslUbAuto) "rdsl_ub!" (" keeping" " [" term,* "]")? (" using" " [" term,* "]")? : tactic

@[tactic rdslUbStep]
meta def evalRdslUbStep : Tactic := fun stx => do
  let unfoldStxs := if stx[1].isNone then #[] else stx[1][1].getSepArgs.map (⟨·⟩)
  let ruleStxs := if stx[2].isNone then #[] else stx[2][2].getSepArgs.map (⟨·⟩)
  let _ ← runRdslUbStep false unfoldStxs #[] ruleStxs

@[tactic rdslUb]
meta def evalRdslUb : Tactic := fun stx => do
  let unfoldStxs := if stx[1].isNone then #[] else stx[1][1].getSepArgs.map (⟨·⟩)
  let ruleStxs := if stx[2].isNone then #[] else stx[2][2].getSepArgs.map (⟨·⟩)
  runRdslUbAll false unfoldStxs #[] ruleStxs

@[tactic rdslUbStepAuto]
meta def evalRdslUbStepAuto : Tactic := fun stx => do
  let noUnfoldStxs := if stx[1].isNone then #[] else stx[1][2].getSepArgs.map (⟨·⟩)
  let ruleStxs := if stx[2].isNone then #[] else stx[2][2].getSepArgs.map (⟨·⟩)
  let _ ← runRdslUbStep true #[] noUnfoldStxs ruleStxs

@[tactic rdslUbAuto]
meta def evalRdslUbAuto : Tactic := fun stx => do
  let noUnfoldStxs := if stx[1].isNone then #[] else stx[1][2].getSepArgs.map (⟨·⟩)
  let ruleStxs := if stx[2].isNone then #[] else stx[2][2].getSepArgs.map (⟨·⟩)
  runRdslUbAll true #[] noUnfoldStxs ruleStxs

private theorem rdsl_ub_preserves_tail_goal (a b : Nat) (h : b ≤ 10) :
    (a + 1 ≤ a + 2 ∧ a + 2 ≤ a + 3) ∧ b + 1 ≤ 11 := by
  constructor
  rdsl_ub
  omega

private theorem rdsl_ub_preserves_cases_goals (c : Bool) (a : Nat) :
    (match c with | true => a + 1 | false => a + 2) ≤ a + 3 := by
  cases c <;> rdsl_ub

end Computational.Proofs.Tactics.RdslBoundTactic
