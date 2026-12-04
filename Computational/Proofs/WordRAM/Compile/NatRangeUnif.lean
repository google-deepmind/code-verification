/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.NatRangeHooks  -- proof-setup: allow-public-import

/-!
# Uniform shapes for epoch-affine `NatRange` invariants

Untrusted. `Shp.unif cap B n t` is the shape with every base leaf `b` at `(B, cap b B)`, every
nat leaf at `n` and every list length at `n`. The epoch shape of a kind-split reduction is
`σA k := Shp.unif cap (B0 + k * δ) (N0 + k * δ) σ`; every `step_out` obligation then reduces to
leafwise numeric facts about `(B0 + k * δ, N0 + k * δ)` via the lemmas here.
-/

public section

set_option autoImplicit false

open Computational.Proofs.WordRAM.Compile.NatRange (Caps Shp)
open Computational.Proofs.WordRAM.Compile.NatRangeHooks (ofB)
open ReductionDsl (Sig Ty)

namespace Computational.Proofs.WordRAM.Compile.NatRangeUnif

open _root_.ReductionDsl (Sig Ty)

variable {S : Sig}

/-- Uniform shape: base leaves `(B, cap b B)`, nat leaves and list lengths `n`. -/
@[expose] def Shp.unif (cap : S.Base → Nat → Nat) (B n : Nat) : (t : Ty S) → Shp t
  | .base b => (B, cap b B)
  | .unit => ()
  | .bool => ()
  | .nat => n
  | .opt t => Shp.unif cap B n t
  | .prod t u => (Shp.unif cap B n t, Shp.unif cap B n u)
  | .sum t u => (Shp.unif cap B n t, Shp.unif cap B n u)
  | .list t => (n, Shp.unif cap B n t)
  | .tbl t => Shp.unif cap B n t

/-- Types without nat leaves (their `ofB` shapes carry no `2 ^ B` value bound). -/
@[expose] def Ty.natFree : Ty S → Bool
  | .base _ | .unit | .bool => true
  | .nat => false
  | .opt t | .list t | .tbl t => Ty.natFree t
  | .prod t u | .sum t u => Ty.natFree t && Ty.natFree u

theorem caps_unif (w : Nat) (cap : S.Base → Nat → Nat) (B n : Nat)
    (hc : ∀ b, cap b B < 2 ^ w) (hn : n < 2 ^ w) : ∀ t : Ty S, Caps w t (Shp.unif cap B n t)
  | .base b => hc b
  | .unit => trivial
  | .bool => trivial
  | .nat => hn
  | .opt t => caps_unif w cap B n hc hn t
  | .prod t u => ⟨caps_unif w cap B n hc hn t, caps_unif w cap B n hc hn u⟩
  | .sum t u => ⟨caps_unif w cap B n hc hn t, caps_unif w cap B n hc hn u⟩
  | .list t => ⟨hn, caps_unif w cap B n hc hn t⟩
  | .tbl t => caps_unif w cap B n hc hn t

/-- The largest base-sort width `bw b` over the base leaves of `t` (`0` if there are none). Used to
bound the types quantified in a uniform-cap hypothesis (`caps_unif_le`). -/
@[expose] def Ty.maxW (bw : S.Base → Nat) : Ty S → Nat
  | .base b => bw b
  | .unit | .bool | .nat => 0
  | .opt t | .list t | .tbl t => Ty.maxW bw t
  | .prod t u | .sum t u => max (Ty.maxW bw t) (Ty.maxW bw u)

/-- `caps_unif` restricted to types whose base widths are at most `K`: only the bases with
`bw b ≤ K` need a cap below `2 ^ w`. -/
theorem caps_unif_le (w : Nat) (cap : S.Base → Nat → Nat) (B n : Nat) (bw : S.Base → Nat)
    (K : Nat) (hc : ∀ b, bw b ≤ K → cap b B < 2 ^ w) (hn : n < 2 ^ w) :
    ∀ t : Ty S, Ty.maxW bw t ≤ K → Caps w t (Shp.unif cap B n t)
  | .base b, h => hc b h
  | .unit, _ => trivial
  | .bool, _ => trivial
  | .nat, _ => hn
  | .opt t, h => caps_unif_le w cap B n bw K hc hn t h
  | .prod t u, h =>
    ⟨caps_unif_le w cap B n bw K hc hn t (Nat.le_trans (Nat.le_max_left _ _) h),
      caps_unif_le w cap B n bw K hc hn u (Nat.le_trans (Nat.le_max_right _ _) h)⟩
  | .sum t u, h =>
    ⟨caps_unif_le w cap B n bw K hc hn t (Nat.le_trans (Nat.le_max_left _ _) h),
      caps_unif_le w cap B n bw K hc hn u (Nat.le_trans (Nat.le_max_right _ _) h)⟩
  | .list t, h => ⟨hn, caps_unif_le w cap B n bw K hc hn t h⟩
  | .tbl t, h => caps_unif_le w cap B n bw K hc hn t h

theorem unif_mono (cap : S.Base → Nat → Nat) (hm : ∀ b B B', B ≤ B' → cap b B ≤ cap b B')
    {B B' n n' : Nat} (hB : B ≤ B') (hn : n ≤ n') :
    ∀ t : Ty S, Computational.Proofs.WordRAM.Compile.NatRange.Shp.Le t (Shp.unif cap B n t) (Shp.unif cap B' n' t)
  | .base b => ⟨hB, hm b B B' hB⟩
  | .unit => trivial
  | .bool => trivial
  | .nat => hn
  | .opt t => unif_mono cap hm hB hn t
  | .prod t u => ⟨unif_mono cap hm hB hn t, unif_mono cap hm hB hn u⟩
  | .sum t u => ⟨unif_mono cap hm hB hn t, unif_mono cap hm hB hn u⟩
  | .list t => ⟨hn, unif_mono cap hm hB hn t⟩
  | .tbl t => unif_mono cap hm hB hn t

theorem zero_le_unif (cap : S.Base → Nat → Nat) (B n : Nat) :
    ∀ t : Ty S, Computational.Proofs.WordRAM.Compile.NatRange.Shp.Le t (Computational.Proofs.WordRAM.Compile.NatRange.Shp.zero t) (Shp.unif cap B n t)
  | .base _ => ⟨Nat.zero_le _, Nat.zero_le _⟩
  | .unit => trivial
  | .bool => trivial
  | .nat => Nat.zero_le _
  | .opt t => zero_le_unif cap B n t
  | .prod t u => ⟨zero_le_unif cap B n t, zero_le_unif cap B n u⟩
  | .sum t u => ⟨zero_le_unif cap B n t, zero_le_unif cap B n u⟩
  | .list t => ⟨Nat.zero_le _, zero_le_unif cap B n t⟩
  | .tbl t => zero_le_unif cap B n t

/-- `ofB` below a uniform shape, for nat-free types. -/
theorem ofB_le_unif (cap : S.Base → Nat → Nat) (hm : ∀ b B B', B ≤ B' → cap b B ≤ cap b B')
    {B' B n : Nat} (hB : B' ≤ B) (hn : B' ≤ n) :
    ∀ t : Ty S, Ty.natFree t = true → Computational.Proofs.WordRAM.Compile.NatRange.Shp.Le t (ofB cap B' t) (Shp.unif cap B n t)
  | .base b, _ => ⟨hB, hm b B' B hB⟩
  | .unit, _ => trivial
  | .bool, _ => trivial
  | .nat, h => by simp [Ty.natFree] at h
  | .opt t, h => ofB_le_unif cap hm hB hn t h
  | .prod t u, h => by
    simp only [Ty.natFree, Bool.and_eq_true] at h
    exact ⟨ofB_le_unif cap hm hB hn t h.1, ofB_le_unif cap hm hB hn u h.2⟩
  | .sum t u, h => by
    simp only [Ty.natFree, Bool.and_eq_true] at h
    exact ⟨ofB_le_unif cap hm hB hn t h.1, ofB_le_unif cap hm hB hn u h.2⟩
  | .list t, h => ⟨hn, ofB_le_unif cap hm hB hn t h⟩
  | .tbl t, h => ofB_le_unif cap hm hB hn t h

theorem max_le : ∀ (t : Ty S) (a b c : Shp t), Computational.Proofs.WordRAM.Compile.NatRange.Shp.Le t a c → Computational.Proofs.WordRAM.Compile.NatRange.Shp.Le t b c →
    Computational.Proofs.WordRAM.Compile.NatRange.Shp.Le t (Computational.Proofs.WordRAM.Compile.NatRange.Shp.max t a b) c
  | .base _, _, _, _, h₁, h₂ => ⟨Nat.max_le.2 ⟨h₁.1, h₂.1⟩, Nat.max_le.2 ⟨h₁.2, h₂.2⟩⟩
  | .unit, _, _, _, _, _ => trivial
  | .bool, _, _, _, _, _ => trivial
  | .nat, _, _, _, h₁, h₂ => Nat.max_le.2 ⟨h₁, h₂⟩
  | .opt t, a, b, c, h₁, h₂ => max_le t a b c h₁ h₂
  | .prod t u, _, _, _, h₁, h₂ => ⟨max_le t _ _ _ h₁.1 h₂.1, max_le u _ _ _ h₁.2 h₂.2⟩
  | .sum t u, _, _, _, h₁, h₂ => ⟨max_le t _ _ _ h₁.1 h₂.1, max_le u _ _ _ h₁.2 h₂.2⟩
  | .list t, _, _, _, h₁, h₂ => ⟨Nat.max_le.2 ⟨h₁.1, h₂.1⟩, max_le t _ _ _ h₁.2 h₂.2⟩
  | .tbl t, a, b, c, h₁, h₂ => max_le t a b c h₁ h₂

/-- Caps is downward closed. -/
theorem caps_of_le (w : Nat) : ∀ (t : Ty S) (a b : Shp t), Computational.Proofs.WordRAM.Compile.NatRange.Shp.Le t a b → Caps w t b → Caps w t a
  | .base _, _, _, h, hb => Nat.lt_of_le_of_lt h.2 hb
  | .unit, _, _, _, _ => trivial
  | .bool, _, _, _, _ => trivial
  | .nat, _, _, h, hb => Nat.lt_of_le_of_lt h hb
  | .opt t, a, b, h, hb => caps_of_le w t a b h hb
  | .prod t u, _, _, h, hb => ⟨caps_of_le w t _ _ h.1 hb.1, caps_of_le w u _ _ h.2 hb.2⟩
  | .sum t u, _, _, h, hb => ⟨caps_of_le w t _ _ h.1 hb.1, caps_of_le w u _ _ h.2 hb.2⟩
  | .list t, _, _, h, hb => ⟨Nat.lt_of_le_of_lt h.1 hb.1, caps_of_le w t _ _ h.2 hb.2⟩
  | .tbl t, a, b, h, hb => caps_of_le w t a b h hb

end Computational.Proofs.WordRAM.Compile.NatRangeUnif
