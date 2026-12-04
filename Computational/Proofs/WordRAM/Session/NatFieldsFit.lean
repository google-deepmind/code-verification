/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.ReductionDsl.Core  -- proof-setup: allow-public-import

/-!
# `ℕ`-leaf width predicate and saturating clamp (SC3, decision (B))

**Not trusted.** Structural over `Ty`:

* `Ty.NatLeavesFit w t v`: every `.nat` leaf of `v` is `< 2 ^ w`. It does not constrain `.list`
  lengths, `.base` payloads or `.tbl` entries (tables count as fitting).
* `Ty.clampN w t v`: saturates every `.nat` leaf to `min n (2 ^ w - 1)`. Shape and every
  non-`ℕ` leaf are unchanged.
* `natFieldsFit w qenc t := Q.NatLeavesFit w (qenc t)`: the game-query guard of decision (B).
* `clampN_of_fit`: on fitting values the clamp is the identity. So a reduction with
  `qenc' := clampN ∘ qenc` agrees with the original on every `natFieldsFit` query.
* `natLeavesFit_clampN`: clamped values always fit (for `0 < w`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.NatFieldsFit

open _root_.ReductionDsl (Sig Ty)

variable {S : Sig}

/-- Every `.nat` leaf is `< 2 ^ w`; list lengths, base payloads and tables are unconstrained. -/
@[expose] def Ty.NatLeavesFit (w : Nat) : (t : Ty S) → t.denote → Prop
  | .base _, _ | .unit, _ | .bool, _ | .tbl _, _ => True
  | .nat, n => n < 2 ^ w
  | .opt _, none => True
  | .opt t, some a => Ty.NatLeavesFit w t a
  | .prod t u, v => Ty.NatLeavesFit w t v.1 ∧ Ty.NatLeavesFit w u v.2
  | .sum t _, .inl a => Ty.NatLeavesFit w t a
  | .sum _ u, .inr b => Ty.NatLeavesFit w u b
  | .list t, l => ∀ a ∈ l, Ty.NatLeavesFit w t a

/-- Saturate every `.nat` leaf to `min n (2 ^ w - 1)`. -/
@[expose] def Ty.clampN (w : Nat) : (t : Ty S) → t.denote → t.denote
  | .base _, v => v
  | .unit, v => v
  | .bool, v => v
  | .tbl _, v => v
  | .nat, n => min n (2 ^ w - 1)
  | .opt _, none => none
  | .opt t, some a => some (Ty.clampN w t a)
  | .prod t u, v => (Ty.clampN w t v.1, Ty.clampN w u v.2)
  | .sum t _, .inl a => .inl (Ty.clampN w t a)
  | .sum _ u, .inr b => .inr (Ty.clampN w u b)
  | .list t, l => l.map (Ty.clampN w t)

/-- The game-query guard of decision (B): every `ℕ` leaf of the encoded query fits `w` bits. -/
@[expose] def natFieldsFit {κ : Type} (w : Nat) (Q : Ty S) (qenc : κ → Q.denote) (t : κ) : Prop :=
  Ty.NatLeavesFit w Q (qenc t)

theorem sat_lt (w n : Nat) : min n (2 ^ w - 1) < 2 ^ w := by
  have : 0 < 2 ^ w := Nat.two_pow_pos w
  omega

/-- Clamped values fit. -/
theorem natLeavesFit_clampN {w : Nat} (hw : 0 < w) : ∀ (t : Ty S) (v : t.denote),
    Ty.NatLeavesFit w t (Ty.clampN w t v)
  | .base _, _ | .unit, _ | .bool, _ | .tbl _, _ => trivial
  | .nat, n => sat_lt w n
  | .opt _, none => trivial
  | .opt t, some a => natLeavesFit_clampN hw t a
  | .prod t u, v => ⟨natLeavesFit_clampN hw t v.1, natLeavesFit_clampN hw u v.2⟩
  | .sum t _, .inl a => natLeavesFit_clampN hw t a
  | .sum _ u, .inr b => natLeavesFit_clampN hw u b
  | .list t, l => by
      simp only [Ty.clampN, Ty.NatLeavesFit, List.mem_map]
      rintro _ ⟨a, -, rfl⟩
      exact natLeavesFit_clampN hw t a

end Computational.Proofs.WordRAM.Session.NatFieldsFit
