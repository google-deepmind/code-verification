/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.Tactics

/-!
# Unit Tests for `Computational.Proofs.Tactics`

Exercises every tactic ported in `Computational/Proofs/Tactics/`:
`update_simp`, `supp_cases`, `pmf_swap`, `pmf_hoist`, `game_trans`, `peel_binds`,
`ennreal_to_real`, `option_match_to_elim`, `fits`, `wram_omega`, and `stride_omega`.
-/

public section

set_option autoImplicit false

namespace Computational.Tests.TacticsTest

open OracleSpec OracleComp
open scoped ENNReal
open MeasureTheory (Measure)
open MainSecurity (Fits)

/-! ## 1. `update_simp` -/

example (f : Nat → Nat) (a b k v₁ v₂ : Nat) (p : Prop) [Decidable p]
    (h1 : k ≠ a) (h2 : p → k ≠ b) :
    (if p then Function.update (Function.update f a v₁) b v₂ else Function.update f a v₁) k =
      f k := by
  update_simp

example (f : Nat → Nat) (b₁ b₂ s r₁ r₂ v : Nat) (h : b₁ ≠ b₂) (hr₁ : r₁ < s) (hr₂ : r₂ < s) :
    Function.update f (b₁ * s + r₁) v (b₂ * s + r₂) = f (b₂ * s + r₂) := by
  update_simp

/-! ## 2. `supp_cases` (both Mathlib `PMF` and VCVio `ProbComp`) -/

example (p q : PMF Nat) (x : Nat)
    (h : x ∈ (p.bind fun a => q.bind fun b => PMF.pure (a + b)).support) :
    ∃ a b, a ∈ p.support ∧ b ∈ q.support ∧ x = a + b := by
  supp_cases h with ⟨a, ha, b, hb, rfl⟩
  exact ⟨a, b, ha, hb, rfl⟩

example (c : Prop) [Decidable c] (mx : ProbComp Nat) (x : Nat)
    (h : x ∈ support (do
      let a ← mx
      let b ← ($ᵗ Bool : ProbComp Bool)
      if c then pure (a + 1) else pure (if b then a + 2 else a + 3))) :
    ∃ a ∈ support mx, x = a + 1 ∨ x = a + 2 ∨ x = a + 3 := by
  supp_cases h with ⟨a, ha, b, hbr⟩
  rcases hbr with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact ⟨a, ha, Or.inl rfl⟩
  · cases b
    · exact ⟨a, ha, Or.inr (Or.inr rfl)⟩
    · exact ⟨a, ha, Or.inr (Or.inl rfl)⟩

example (p : PMF Nat) (x : Nat)
    (h : some x ∈ (p.bind fun a => PMF.pure (some (a + 1))).support) :
    ∃ a ∈ p.support, x = a + 1 := by
  supp_cases h
  exact ⟨_, ‹_›, rfl⟩

example (p : PMF Nat) (x : Nat)
    (h : some (some x) ∈ (p.bind fun a => PMF.pure (some (some (a + 1)))).support) :
    ∃ a ∈ p.support, x = a + 1 := by
  supp_cases h
  exact ⟨_, ‹_›, rfl⟩

example (p : PMF Nat) (x : Nat)
    (h : some (x + 1) ∈ (p.bind fun a => PMF.pure (some (a + 1))).support) :
    x ∈ p.support := by
  supp_cases h
  exact ‹_›

example (p : PMF Nat) (f : Nat → Nat) (x : Nat)
    (h : some (f x) ∈ (p.bind fun a => PMF.pure (some (f a))).support) :
    ∃ a ∈ p.support, f x = f a := by
  supp_cases h
  exact ⟨_, ‹_›, ‹_›⟩

example (p q : PMF Nat) (f : Nat → Nat) (x y : Nat)
    (h : (f x, y) ∈ (p.bind fun a => q.bind fun b => PMF.pure (f a, b)).support) :
    ∃ a ∈ p.support, y ∈ q.support ∧ f x = f a := by
  supp_cases h
  exact ⟨_, ‹_›, ‹_›, ‹_›⟩

/-! ## 3. `pmf_swap` and `pmf_hoist` (`PMF`, `EvalDistEq`, and `𝒟[·]`) -/

example (p q : PMF Nat) (f : Nat → Nat → PMF Bool) :
    (p.bind fun a => q.bind fun b => f a b) = (q.bind fun b => p.bind fun a => f a b) := by
  pmf_swap

example (p q : PMF Nat) (f : Nat → Nat → PMF Bool) :
    (p.bind fun a => q.bind fun b => f a b) = (q.bind fun b => p.bind fun a => f a b) := by
  pmf_hoist q

example (mx : ProbComp Nat) (my : ProbComp Bool) (f : Nat → Bool → ProbComp Bool) :
    (do let a ← mx; let b ← my; f a b) =ᵈ (do let b ← my; let a ← mx; f a b) := by
  pmf_swap

example (mx : ProbComp Nat) (my : ProbComp Bool) (f : Nat → Bool → ProbComp Bool) :
    𝒟[do let a ← mx; let b ← my; f a b] = 𝒟[do let b ← my; let a ← mx; f a b] := by
  pmf_swap

example (mx : ProbComp Nat) (my : ProbComp Bool) (f : Nat → Bool → ProbComp Bool) :
    𝒟[do let a ← mx; let b ← my; f a b] = 𝒟[do let b ← my; let a ← mx; f a b] := by
  pmf_hoist my

/-! ## 4. `game_trans` and `peel_binds` -/

example (g₀ g₁ g₂ : ProbComp Bool) {ε₁ ε₂ : ℝ≥0∞}
    (h₁ : 𝒟[g₀].boolDist 𝒟[g₁] ≤ ε₁)
    (h₂ : 𝒟[g₂].boolDist 𝒟[g₁] ≤ ε₂) :
    𝒟[g₀].boolDist 𝒟[g₂] ≤ ε₁ + ε₂ := by
  game_trans [𝒟[g₁]] using [h₁, h₂]

example (g₀ g₁ g₂ : ProbComp Bool) {ε : ℝ≥0∞}
    (hEq : g₀ =ᵈ g₁)
    (hHop : 𝒟[g₁].boolDist 𝒟[g₂] ≤ ε) :
    𝒟[g₀].boolDist 𝒟[g₂] ≤ ε := by
  game_trans [𝒟[g₁]] using [hEq, hHop]

example (mx : ProbComp Nat) (my : ProbComp Bool) (f g : Nat → Bool → ProbComp Bool) {ε : ℝ≥0∞}
    (h : ∀ a ∈ support mx, ∀ b ∈ support my, 𝒟[f a b].boolDist 𝒟[g a b] ≤ ε) :
    𝒟[do let a ← mx; let b ← my; f a b].boolDist
      𝒟[do let b ← my; let a ← mx; g a b] ≤ ε := by
  peel_binds a b
  exact h a a_mem b b_mem

example (mx : ProbComp Nat) (f g : Nat → ProbComp Bool)
    (h : ∀ a ∈ support mx, f a =ᵈ g a) :
    (mx >>= f) =ᵈ (mx >>= g) := by
  peel_binds a
  exact h a a_mem

/-! ## 5. `ennreal_to_real` -/

example (g₀ g₁ : ProbComp Bool) {ε : ℝ} (hε : 0 ≤ ε)
    (h : 𝒟[g₀] {true} ≤ 𝒟[g₁] {true} + ENNReal.ofReal ε) :
    (𝒟[g₀] {true}).toReal ≤ (𝒟[g₁] {true}).toReal + ε := by
  ennreal_to_real using h

example (p q : PMF Bool) {ε : ℝ} (hε : 0 ≤ ε)
    (h : p true ≤ q true + ENNReal.ofReal ε) :
    (p true).toReal ≤ (q true).toReal + ε := by
  ennreal_to_real using h

/-! ## 6. `option_match_to_elim` -/

example (o : Option Nat) :
    (match o with | none => 0 | some n => n + 1) = Option.elim o 0 (fun n => n + 1) := by
  option_match_to_elim
  rfl

example (o : Option Nat) :
    (o >>= fun n => some (n + 1)) = Option.elim o none (fun n => some (n + 1)) := by
  option_match_to_elim
  rfl

/-! ## 7. `fits`, `wram_omega`, and `stride_omega` -/

@[wram_arith] private def testBase (base : Nat) : Nat := base + 16
@[wram_arith] private def testEnd (base n : Nat) : Nat := testBase base + n

example (w a b : Nat) (ha : Fits w a) (hb : Fits w b) :
    Fits w ((a ^^^ b) &&& (a / 2)) := by
  fits

example (w a : Nat) (ha : Fits w a) :
    Fits w (a % 256) := by
  fits

example (w : Nat) (hw : 8 ≤ w) :
    Fits w 255 := by
  fits

example (base n i : Nat) (hi : i < n) :
    testBase base + i < testEnd base n := by
  wram_omega

example (a b s r₁ r₂ : Nat) (hab : a ≠ b) (hr₁ : r₁ < s) (hr₂ : r₂ < s) :
    a * s + r₁ ≠ b * s + r₂ := by
  stride_omega

example (q s r : Nat) (hr : r < s) :
    (q * s + r) / s = q ∧ (q * s + r) % s = r := by
  stride_omega

end Computational.Tests.TacticsTest
