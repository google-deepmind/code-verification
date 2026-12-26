/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Arm64.Logic.Core
import ProofLib.Arm64.Sep.Tactics

/-!
# Unit & Performance Regression Tests for `exists_left_*` Combinators & `sep_unpack_exists`

- **Layer / Role**: Positive, negative (`#guard_msgs`), and performance regression test suite
  (`ProofLib:Testing`).
- **Purpose**: Exercises the `O(1)` `exists_left_sep` / `exists_left_r` / `exists_left_mid`
  combinators across `ExecAt`, `Reaches`, `ExecAtEff`, `ReachesEff`, `ExecAtProg`, `ReachesProg`,
  and `ReachesEffHistInv`, verifies `sep_unpack_exists` across goal shapes, positions, binder
  universes, and error cases, and benchmarks a 10-binder / 20-conjunct `Reaches` goal against the
  `simp only [sepExists_sepConj_left, sepExists_sepConj_right]` baseline.
-/

set_option autoImplicit false

namespace AtomSep.Testing.SepUnpackExistsPerf

open Arm64 Arm64.Process AtomSep

/-! ## Section 1: `O(1)` `exists_left_sep` / `exists_left_r` / `exists_left_mid` Unit Tests -/

private example (onExit : ProcessOutcome → Prop) (pc : BitVec 64)
    (L R : SepProp) (Φ : Nat → SepProp)
    (h1 : ∀ n, (Φ n ∗ R) ⊢ ExecAt onExit pc)
    (h2 : ∀ n, (L ∗ Φ n) ⊢ ExecAt onExit pc)
    (h3 : ∀ n, (L ∗ Φ n ∗ R) ⊢ ExecAt onExit pc) :
    (((∃ₛ n, Φ n) ∗ R) ⊢ ExecAt onExit pc) ∧
    ((L ∗ (∃ₛ n, Φ n)) ⊢ ExecAt onExit pc) ∧
    ((L ∗ (∃ₛ n, Φ n) ∗ R) ⊢ ExecAt onExit pc) :=
  ⟨ExecAt.exists_left_sep h1, ExecAt.exists_left_r h2, ExecAt.exists_left_mid h3⟩

private example (onExit : ProcessOutcome → Prop) (pc : BitVec 64)
    (L R : SepProp) (Φ : BitVec 64 → SepProp) (post : BitVec 64 → SepProp)
    (h1 : ∀ x, Reaches onExit pc (Φ x ∗ R) post)
    (h2 : ∀ x, Reaches onExit pc (L ∗ Φ x) post)
    (h3 : ∀ x, Reaches onExit pc (L ∗ Φ x ∗ R) post) :
    Reaches onExit pc ((∃ₛ x, Φ x) ∗ R) post ∧
    Reaches onExit pc (L ∗ (∃ₛ x, Φ x)) post ∧
    Reaches onExit pc (L ∗ (∃ₛ x, Φ x) ∗ R) post :=
  ⟨Reaches.exists_left_sep h1, Reaches.exists_left_r h2, Reaches.exists_left_mid h3⟩

private example (onExit : ProcessOutcome → List Effect → Prop) (pc : BitVec 64)
    (L R : SepProp) (Φ : Nat → SepProp)
    (h1 : ∀ n, (Φ n ∗ R) ⊢ ExecAtEff onExit pc)
    (h2 : ∀ n, (L ∗ Φ n) ⊢ ExecAtEff onExit pc)
    (h3 : ∀ n, (L ∗ Φ n ∗ R) ⊢ ExecAtEff onExit pc) :
    (((∃ₛ n, Φ n) ∗ R) ⊢ ExecAtEff onExit pc) ∧
    ((L ∗ (∃ₛ n, Φ n)) ⊢ ExecAtEff onExit pc) ∧
    ((L ∗ (∃ₛ n, Φ n) ∗ R) ⊢ ExecAtEff onExit pc) :=
  ⟨ExecAtEff.exists_left_sep h1, ExecAtEff.exists_left_r h2, ExecAtEff.exists_left_mid h3⟩

private example (onExit : ProcessOutcome → List Effect → Prop) (pc : BitVec 64)
    (L R : SepProp) (Φ : BitVec 64 → SepProp) (post : BitVec 64 → SepProp)
    (h1 : ∀ x, ReachesEff onExit pc (Φ x ∗ R) post)
    (h2 : ∀ x, ReachesEff onExit pc (L ∗ Φ x) post)
    (h3 : ∀ x, ReachesEff onExit pc (L ∗ Φ x ∗ R) post) :
    ReachesEff onExit pc ((∃ₛ x, Φ x) ∗ R) post ∧
    ReachesEff onExit pc (L ∗ (∃ₛ x, Φ x)) post ∧
    ReachesEff onExit pc (L ∗ (∃ₛ x, Φ x) ∗ R) post :=
  ⟨ReachesEff.exists_left_sep h1, ReachesEff.exists_left_r h2, ReachesEff.exists_left_mid h3⟩

private example (prog : Program) (hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s')
    (onExit : ProcessOutcome → Prop) (pc : BitVec 64)
    (L R : SepProp) (Φ : Nat → SepProp) (post : BitVec 64 → SepProp)
    (h1 : ∀ n, ReachesProg prog hstep onExit pc (Φ n ∗ R) post)
    (h2 : ∀ n, ReachesProg prog hstep onExit pc (L ∗ Φ n) post)
    (h3 : ∀ n, ReachesProg prog hstep onExit pc (L ∗ Φ n ∗ R) post) :
    ReachesProg prog hstep onExit pc ((∃ₛ n, Φ n) ∗ R) post ∧
    ReachesProg prog hstep onExit pc (L ∗ (∃ₛ n, Φ n)) post ∧
    ReachesProg prog hstep onExit pc (L ∗ (∃ₛ n, Φ n) ∗ R) post :=
  ⟨ReachesProg.exists_left_sep h1, ReachesProg.exists_left_r h2, ReachesProg.exists_left_mid h3⟩

private example (stepRel : List Effect → State → State → Prop)
    (stepEffects : State → State → List Effect)
    (onExit : ProcessOutcome → List Effect → Prop)
    (Pstate : State → Prop) (Pstate' : BitVec 64 → State → Prop) (pc : BitVec 64)
    (L R : SepProp) (Φ : Nat → SepProp) (post : BitVec 64 → SepProp)
    (h1 : ∀ n, ReachesEffHistInv stepRel stepEffects onExit Pstate Pstate' pc (Φ n ∗ R) post)
    (h2 : ∀ n, ReachesEffHistInv stepRel stepEffects onExit Pstate Pstate' pc (L ∗ Φ n) post)
    (h3 : ∀ n, ReachesEffHistInv stepRel stepEffects onExit Pstate Pstate' pc (L ∗ Φ n ∗ R) post) :
    ReachesEffHistInv stepRel stepEffects onExit Pstate Pstate' pc ((∃ₛ n, Φ n) ∗ R) post ∧
    ReachesEffHistInv stepRel stepEffects onExit Pstate Pstate' pc (L ∗ (∃ₛ n, Φ n)) post ∧
    ReachesEffHistInv stepRel stepEffects onExit Pstate Pstate' pc (L ∗ (∃ₛ n, Φ n) ∗ R) post :=
  ⟨ReachesEffHistInv.exists_left_sep h1,
   ReachesEffHistInv.exists_left_r h2,
   ReachesEffHistInv.exists_left_mid h3⟩

/-! ## Section 2: `sep_unpack_exists` Functional Unit Tests -/

-- Root, left, right, and deeply nested positions in `Entails`:
private example (Q : SepProp) (Φ : Nat → SepProp)
    (h : ∀ n, Φ n ⊢ Q) :
    (∃ₛ n, Φ n) ⊢ Q := by
  sep_unpack_exists
  exact h n

private example (A Q : SepProp) (Φ : Nat → SepProp)
    (h : ∀ n, (Φ n ∗ A) ⊢ Q) :
    ((∃ₛ n, Φ n) ∗ A) ⊢ Q := by
  sep_unpack_exists k
  exact h k

private example (A Q : SepProp) (Φ : Nat → SepProp)
    (h : ∀ n, (A ∗ Φ n) ⊢ Q) :
    (A ∗ (∃ₛ n, Φ n)) ⊢ Q := by
  sep_unpack_exists k
  exact h k

-- Left-associated tree + exact tree preservation:
private example (A B C D Q : SepProp) (Φ : Nat → BitVec 64 → SepProp)
    (h : ∀ n v, (((A ∗ Φ n v) ∗ B) ∗ C ∗ D) ⊢ Q) :
    (((A ∗ (∃ₛ (n : Nat) (v : BitVec 64), Φ n v)) ∗ B) ∗ C ∗ D) ⊢ Q := by
  sep_unpack_exists
  exact h n v

-- General `Entails` with `|==>` and `ExecAt`:
private example (onExit : ProcessOutcome → Prop) (pc : BitVec 64)
    (A B C : SepProp) (Φ : Nat → BitVec 64 → SepProp)
    (h : ∀ a b, (A ∗ B ∗ Φ a b ∗ C) ⊢ ExecAt onExit pc) :
    (A ∗ B ∗ (∃ₛ (x : Nat) (y : BitVec 64), Φ x y) ∗ C) ⊢ ExecAt onExit pc := by
  sep_unpack_exists a b
  exact h a b

-- `Reaches` with polymorphic universes (`Prop`, `Nat`, `BitVec 64`) and dependent binder type:
private example (onExit : ProcessOutcome → Prop) (pc : BitVec 64)
    (A B C : SepProp) (Φ : (n : Nat) → BitVec n → (n < 64) → BitVec 64 → SepProp)
    (post : BitVec 64 → SepProp)
    (h : ∀ (n : Nat) (bv : BitVec n) (hsmall : n < 64) (w : BitVec 64),
      Reaches onExit pc (A ∗ B ∗ Φ n bv hsmall w ∗ C) post) :
    Reaches onExit pc
      (A ∗ B ∗ (∃ₛ (n : Nat) (bv : BitVec n) (hsmall : n < 64) (w : BitVec 64),
        Φ n bv hsmall w) ∗ C)
      post := by
  sep_unpack_exists
  exact h n bv hsmall w

-- `ReachesEff` with named binders and wildcard `_`:
private example (onExit : ProcessOutcome → List Effect → Prop) (pc : BitVec 64)
    (A B C : SepProp) (Φ : Nat → Nat → BitVec 64 → SepProp)
    (post : BitVec 64 → SepProp)
    (h : ∀ a b c, ReachesEff onExit pc (A ∗ B ∗ Φ a b c ∗ C) post) :
    ReachesEff onExit pc
      (A ∗ B ∗ (∃ₛ (x : Nat) (y : Nat) (z : BitVec 64), Φ x y z) ∗ C)
      post := by
  sep_unpack_exists a _ c
  exact h a _ c

-- Multiple separate `∃ₛ` conjuncts in the same `∗`-tree (bare unpacks all):
private example (onExit : ProcessOutcome → Prop) (pc : BitVec 64)
    (A B C : SepProp) (P1 : Nat → BitVec 64 → SepProp) (P2 : Prop → Nat → SepProp)
    (post : BitVec 64 → SepProp)
    (h : ∀ a b (p : Prop) c, Reaches onExit pc (A ∗ P1 a b ∗ B ∗ P2 p c ∗ C) post) :
    Reaches onExit pc
      (A ∗ (∃ₛ (a : Nat) (b : BitVec 64), P1 a b) ∗ B ∗ (∃ₛ (p : Prop) (c : Nat), P2 p c) ∗ C)
      post := by
  sep_unpack_exists
  exact h a b p c

-- Multiple separate `∃ₛ` conjuncts: named unpacks exact prefix, then unpacks the rest:
private example (onExit : ProcessOutcome → Prop) (pc : BitVec 64)
    (A B C : SepProp) (P1 : Nat → Nat → SepProp) (P2 : BitVec 64 → Nat → SepProp)
    (post : BitVec 64 → SepProp)
    (h : ∀ u v w z, Reaches onExit pc (A ∗ P1 u v ∗ B ∗ P2 w z ∗ C) post) :
    Reaches onExit pc
      (A ∗ (∃ₛ (x1 x2 : Nat), P1 x1 x2) ∗ B ∗ (∃ₛ (y1 : BitVec 64) (y2 : Nat), P2 y1 y2) ∗ C)
      post := by
  sep_unpack_exists u v w
  sep_unpack_exists z
  exact h u v w z

-- Nested `∃ₛ` separated by `∗` inside an outer `∃ₛ` body:
private example (A B C Q : SepProp) (P1 : Nat → SepProp) (P2 : Nat → BitVec 64 → SepProp)
    (h : ∀ x y, (A ∗ (P1 x ∗ P2 x y) ∗ B ∗ C) ⊢ Q) :
    (A ∗ (∃ₛ (x : Nat), P1 x ∗ (∃ₛ (y : BitVec 64), P2 x y)) ∗ B ∗ C) ⊢ Q := by
  sep_unpack_exists
  exact h x y

-- Eta-contracted `sepExists Φ` (non-lambda body):
private example (A B Q : SepProp) (Φ : Nat → SepProp)
    (h : ∀ n, (A ∗ Φ n ∗ B) ⊢ Q) :
    (A ∗ sepExists Φ ∗ B) ⊢ Q := by
  sep_unpack_exists n
  exact h n

-- `ReachesProg` with `sep_unpack_exists`:
private example (prog : Program) (hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s')
    (onExit : ProcessOutcome → Prop) (pc : BitVec 64)
    (A B C : SepProp) (Φ : Nat → BitVec 64 → SepProp) (post : BitVec 64 → SepProp)
    (h : ∀ x y, ReachesProg prog hstep onExit pc (A ∗ B ∗ Φ x y ∗ C) post) :
    ReachesProg prog hstep onExit pc
      (A ∗ B ∗ (∃ₛ (x : Nat) (y : BitVec 64), Φ x y) ∗ C) post := by
  sep_unpack_exists
  exact h x y

/-! ## Section 3: Negative `#guard_msgs` Tests -/

/--
error: sep_unpack_exists: no existential quantifier (∃ₛ) found in the LHS
-/
#guard_msgs in
private example (A B C Q : SepProp) (h : (A ∗ B ∗ C) ⊢ Q) : (A ∗ B ∗ C) ⊢ Q := by
  sep_unpack_exists
  exact h

/--
error: sep_unpack_exists: no existential quantifier (∃ₛ) remaining for binder 'y'
-/
#guard_msgs in
private example (A B Q : SepProp) (Φ : Nat → SepProp)
    (h : ∀ x, (A ∗ Φ x ∗ B) ⊢ Q) : (A ∗ (∃ₛ x, Φ x) ∗ B) ⊢ Q := by
  sep_unpack_exists x y
  exact h x

/--
error: sep_unpack_exists: unsupported goal shape (expected `Entails`, `Reaches`, `ReachesEff`, `ReachesProg`, or `ReachesEffHistInv`):
  True
-/
#guard_msgs in
private example : True := by
  sep_unpack_exists
  trivial

/-! ## Section 4: 10-Binder / 20-Conjunct `Reaches` Performance Regression Test -/

set_option maxHeartbeats 15000 in
private theorem bench_sep_unpack_exists_10binders_20conjuncts
    (onExit : ProcessOutcome → Prop) (pc : BitVec 64)
    (A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 : SepProp)
    (B0 B1 B2 B3 B4 B5 B6 B7 B8 B9 : SepProp)
    (Body : BitVec 64 → BitVec 64 → Nat → Nat → BitVec 64 →
            List (BitVec 8) → Prop → Nat → BitVec 64 → Nat → SepProp)
    (post : BitVec 64 → SepProp)
    (h : ∀ (x0 x1 : BitVec 64) (x2 x3 : Nat) (x4 : BitVec 64)
           (x5 : List (BitVec 8)) (x6 : Prop) (x7 : Nat) (x8 : BitVec 64) (x9 : Nat),
      Reaches onExit pc
        (A0 ∗ A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗
          Body x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 ∗
          B0 ∗ B1 ∗ B2 ∗ B3 ∗ B4 ∗ B5 ∗ B6 ∗ B7 ∗ B8 ∗ B9)
        post) :
    Reaches onExit pc
      (A0 ∗ A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗
        (∃ₛ (x0 x1 : BitVec 64) (x2 x3 : Nat) (x4 : BitVec 64)
            (x5 : List (BitVec 8)) (x6 : Prop) (x7 : Nat) (x8 : BitVec 64) (x9 : Nat),
          Body x0 x1 x2 x3 x4 x5 x6 x7 x8 x9) ∗
        B0 ∗ B1 ∗ B2 ∗ B3 ∗ B4 ∗ B5 ∗ B6 ∗ B7 ∗ B8 ∗ B9)
      post := by
  sep_unpack_exists
  exact h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9

private theorem bench_baseline_simp_10binders_20conjuncts
    (onExit : ProcessOutcome → Prop) (pc : BitVec 64)
    (A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 : SepProp)
    (B0 B1 B2 B3 B4 B5 B6 B7 B8 B9 : SepProp)
    (Body : BitVec 64 → BitVec 64 → Nat → Nat → BitVec 64 →
            List (BitVec 8) → Prop → Nat → BitVec 64 → Nat → SepProp)
    (post : BitVec 64 → SepProp)
    (h : ∀ (x0 x1 : BitVec 64) (x2 x3 : Nat) (x4 : BitVec 64)
           (x5 : List (BitVec 8)) (x6 : Prop) (x7 : Nat) (x8 : BitVec 64) (x9 : Nat),
      Reaches onExit pc
        (A0 ∗ A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗
          Body x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 ∗
          B0 ∗ B1 ∗ B2 ∗ B3 ∗ B4 ∗ B5 ∗ B6 ∗ B7 ∗ B8 ∗ B9)
        post) :
    Reaches onExit pc
      (A0 ∗ A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗
        (∃ₛ (x0 x1 : BitVec 64) (x2 x3 : Nat) (x4 : BitVec 64)
            (x5 : List (BitVec 8)) (x6 : Prop) (x7 : Nat) (x8 : BitVec 64) (x9 : Nat),
          Body x0 x1 x2 x3 x4 x5 x6 x7 x8 x9) ∗
        B0 ∗ B1 ∗ B2 ∗ B3 ∗ B4 ∗ B5 ∗ B6 ∗ B7 ∗ B8 ∗ B9)
      post := by
  apply Reaches.mono_pre (by simp only [sepExists_sepConj_left, sepExists_sepConj_right]; exact Entails.rfl)
  apply Reaches.exists_left; intro x0
  apply Reaches.exists_left; intro x1
  apply Reaches.exists_left; intro x2
  apply Reaches.exists_left; intro x3
  apply Reaches.exists_left; intro x4
  apply Reaches.exists_left; intro x5
  apply Reaches.exists_left; intro x6
  apply Reaches.exists_left; intro x7
  apply Reaches.exists_left; intro x8
  apply Reaches.exists_left; intro x9
  exact h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9

end AtomSep.Testing.SepUnpackExistsPerf
