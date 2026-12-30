/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Arm64.IPM

/-!
# IPM `sepAnd` Application & Nested `ipm goal exists` Tests (`ProofLib.Testing.IpmV3UpgradesTest`)

Positive and negative regression tests for:
1. `sepAnd` (`∧ₛ`) arm selection in `ipm goal apply hyp` / `peelWandToGoal?` (2-exit continuations
   in `Δp` and `Δs`, nested `∧ₛ`, leading `∀ₛ`, per-arm `□`, chained wands, and direct `∧ₛ`
   targets).
2. `ipm goal exists` instantiating `∃ₛ` inside `∗` (`sepConj`) trees (left, right, deeply nested,
   multiple witnesses, and `Prop`-sorted existentials).
3. Leading `let` / `have` binders on goal connectives (`∃ₛ`, `∗`, `∧ₛ`, `|==>`, `□`, `⌜φ⌝`,
   `∀ₛ`, `-∗`) and nested `have` binders inside `∗` factors, including deep and doubling `have`
   chains.
-/

set_option autoImplicit false

namespace AtomSep.Testing.IpmV3UpgradesTest

open Arm64 Arm64.Process AtomSep AtomSep.IPM

/-! ## 1. `sepAnd` (`∧ₛ`) support in `ipm goal apply hyp` -/

/-- 1a. Persistent 2-exit continuation: left arm. -/
theorem test_iapply_sepAnd_pers_left (onExit : ProcessOutcome → Prop)
    (pc1 pc2 : BitVec 64) (P1 P2 : BitVec 64 → SepProp) (post : BitVec 64 → SepProp)
    (v : BitVec 64) :
    (□ ((∀ₛ r : BitVec 64, P1 r -∗ WpAt onExit pc1 post) ∧ₛ
        (∀ₛ r : BitVec 64, P2 r -∗ WpAt onExit pc2 post)) ∗ P1 v) ⊢
      WpAt onExit pc1 post := by
  ipm intro [pers hCont, hp1]
  ipm goal apply hyp hCont
  ipm goal exact hp1

/-- 1b. Persistent 2-exit continuation: right arm. -/
theorem test_iapply_sepAnd_pers_right (onExit : ProcessOutcome → Prop)
    (pc1 pc2 : BitVec 64) (P1 P2 : BitVec 64 → SepProp) (post : BitVec 64 → SepProp)
    (v : BitVec 64) :
    (□ ((∀ₛ r : BitVec 64, P1 r -∗ WpAt onExit pc1 post) ∧ₛ
        (∀ₛ r : BitVec 64, P2 r -∗ WpAt onExit pc2 post)) ∗ P2 v) ⊢
      WpAt onExit pc2 post := by
  ipm intro [pers hCont, hp2]
  ipm goal apply hyp hCont
  ipm goal exact hp2

/-- 1c. Same persistent 2-exit continuation reused across both arms of a branch. -/
theorem test_iapply_sepAnd_pers_both_arms (onExit : ProcessOutcome → Prop)
    (pc1 pc2 : BitVec 64) (P1 P2 : BitVec 64 → SepProp) (post : BitVec 64 → SepProp)
    (v1 v2 : BitVec 64) :
    (□ ((∀ₛ r : BitVec 64, P1 r -∗ WpAt onExit pc1 post) ∧ₛ
        (∀ₛ r : BitVec 64, P2 r -∗ WpAt onExit pc2 post)) ∗ P1 v1 ∗ P2 v2) ⊢
      (WpAt onExit pc1 post ∧ₛ WpAt onExit pc2 post) := by
  ipm intro [pers hCont, hp1, hp2]
  ipm goal split
  · ipm goal apply hyp hCont
    ipm goal exact hp1
  · ipm goal apply hyp hCont
    ipm goal exact hp2

/-- 1d. Spatial 2-exit continuation in `Δs`: left and right arms. -/
theorem test_iapply_sepAnd_spatial_left (A1 A2 Q1 Q2 : SepProp) :
    (((A1 -∗ Q1) ∧ₛ (A2 -∗ Q2)) ∗ A1) ⊢ Q1 := by
  ipm intro [hCont, ha1]
  ipm goal apply hyp hCont
  ipm goal exact ha1

theorem test_iapply_sepAnd_spatial_right (A1 A2 Q1 Q2 : SepProp) :
    (((A1 -∗ Q1) ∧ₛ (A2 -∗ Q2)) ∗ A2) ⊢ Q2 := by
  ipm intro [hCont, ha2]
  ipm goal apply hyp hCont
  ipm goal exact ha2

/-- 1e. Nested 3-way `∧ₛ` exit tree. -/
theorem test_iapply_sepAnd_nested_3way (A1 A2 A3 Q1 Q2 Q3 : SepProp) :
    (((A1 -∗ Q1) ∧ₛ ((A2 -∗ Q2) ∧ₛ (A3 -∗ Q3))) ∗ A3) ⊢ Q3 := by
  ipm intro [hCont, ha3]
  ipm goal apply hyp hCont
  ipm goal exact ha3

/-- 1f. Leading `∀ₛ` outside `∧ₛ` with clean metavariable backtracking across arms. -/
theorem test_iapply_sepAnd_outer_forall_backtrack (P1 P2 Q1 Q2 : Nat → SepProp) :
    ((∀ₛ n : Nat, (P1 n -∗ Q1 n) ∧ₛ (P2 n -∗ Q2 n)) ∗ P2 7) ⊢ Q2 7 := by
  ipm intro [hCont, hp2]
  ipm goal apply hyp hCont
  ipm goal exact hp2

/-- 1g. Per-arm `□` wrapper inside `∧ₛ` and chained wand into `∧ₛ`. -/
theorem test_iapply_sepAnd_per_arm_box (A1 A2 Q1 Q2 : SepProp) :
    ((□ (A1 -∗ Q1) ∧ₛ □ (A2 -∗ Q2)) ∗ A2) ⊢ Q2 := by
  ipm intro [hCont, ha2]
  ipm goal apply hyp hCont
  ipm goal exact ha2

theorem test_iapply_wand_into_sepAnd (P0 A1 A2 Q1 Q2 : SepProp) :
    ((P0 -∗ ((A1 -∗ Q1) ∧ₛ (A2 -∗ Q2))) ∗ P0 ∗ A2) ⊢ Q2 := by
  ipm intro [hCont, hp0, ha2]
  ipm goal apply hyp hCont
  ipm frame

/-- 1h. Direct `∧ₛ` exact match (without wand) and wand into direct `∧ₛ`. -/
theorem test_iapply_sepAnd_exact (Q1 Q2 : SepProp) :
    (Q1 ∧ₛ Q2) ⊢ Q2 := by
  ipm intro h
  ipm goal apply hyp h

theorem test_iapply_wand_into_sepAnd_exact (P Q1 Q2 : SepProp) :
    ((P -∗ (Q1 ∧ₛ Q2)) ∗ P) ⊢ Q2 := by
  ipm intro [hw, hp]
  ipm goal apply hyp hw
  ipm goal exact hp

-- 1i. Negative test: `ipm goal apply hyp` on a `∧ₛ` hypothesis whose arms do not match errors cleanly.
/--
error: IPM apply: hypothesis `hCont` has type `(A1 -∗ Q1) ∧ₛ (A2 -∗ Q2)`, expected `Q3`
-/
#guard_msgs in
example (A1 A2 Q1 Q2 Q3 : SepProp) :
    ((A1 -∗ Q1) ∧ₛ (A2 -∗ Q2)) ⊢ Q3 := by
  ipm intro hCont
  ipm goal apply hyp hCont

/-! ## 2. `ipm goal exists` inside `∗` (`sepConj`) goals -/

/-- 2a. Existential on the left of `∗`. -/
theorem test_iexists_sepConj_left (P : Nat → SepProp) (R : SepProp) :
    (P 5 ∗ R) ⊢ ((∃ₛ n : Nat, P n) ∗ R) := by
  ipm intro [hp, hr]
  ipm goal exists 5
  ipm frame

/-- 2b. Existential on the right of `∗`. -/
theorem test_iexists_sepConj_right (P : Nat → SepProp) (R : SepProp) :
    (R ∗ P 5) ⊢ (R ∗ (∃ₛ n : Nat, P n)) := by
  ipm intro [hr, hp]
  ipm goal exists 5
  ipm frame

/-- 2c. Deeply nested `∃ₛ` inside `∗`, preserving surrounding structure. -/
theorem test_iexists_sepConj_nested (A B C : SepProp) (P : BitVec 64 → SepProp) :
    (A ∗ B ∗ P 0x10#64 ∗ C) ⊢ (A ∗ ((B ∗ (∃ₛ x : BitVec 64, P x)) ∗ C)) := by
  ipm intro [ha, hb, hp, hc]
  ipm goal exists 0x10#64
  ipm frame

/-- 2d. Multiple witnesses across nested `∃ₛ` and across separate `∗` conjuncts. -/
theorem test_iexists_sepConj_multi (A B : SepProp) (P : Nat → BitVec 64 → SepProp)
    (Q : Bool → SepProp) :
    (A ∗ P 3 9#64 ∗ B ∗ Q true) ⊢
      (A ∗ (∃ₛ n : Nat, ∃ₛ x : BitVec 64, P n x) ∗ (B ∗ (∃ₛ b : Bool, Q b))) := by
  ipm intro [ha, hp, hb, hq]
  ipm goal exists 3, 9#64, true
  ipm frame

/-- 2e. `Prop`-sorted existential inside `∗` (e.g., pure side-condition witness). -/
theorem test_iexists_sepConj_prop (n : Nat) (hn : n = 42) (P R : SepProp) :
    (R ∗ P) ⊢ (R ∗ (∃ₛ (_ : n = 42), P)) := by
  ipm intro [hr, hp]
  ipm goal exists hn
  ipm frame

-- 2f. Negative test: `ipm goal exists` on a `∗` goal without any `∃ₛ` still errors cleanly.
/-- error: IPM exists: goal is not an existential `∃ₛ`, got `P ∗ Q` -/
#guard_msgs in
example (P Q : SepProp) : (P ∗ Q) ⊢ (P ∗ Q) := by
  ipm intro [hp, hq]
  ipm goal exists 0

/-! ## 3. Leading `let` / `have` binders on goal connectives and nested `∗` factors -/

/-- 3a. `have` binder immediately preceding `∃ₛ` in the goal. -/
theorem test_head_have_exists (base : BitVec 64) (P : BitVec 64 → Nat → SepProp) :
    P (base + 0x10#64) 7 ⊢ (have addr := base + 0x10#64; ∃ₛ y : Nat, P addr y) := by
  ipm intro hp
  ipm goal exists 7
  ipm goal exact hp

/-- 3b. Chained `have` / `let` binders before multiple `∃ₛ` witnesses. -/
theorem test_head_have_let_exists_multi (base : BitVec 64)
    (P : BitVec 64 → BitVec 64 → Nat → SepProp) :
    P (base + 8#64) (base + 8#64 + 8#64) 3 ⊢
      (have a := base + 8#64; let b := a + 8#64; ∃ₛ n : Nat, have c := b; ∃ₛ (_ : n = 3), P a c n) := by
  ipm intro hp
  ipm goal exists 3, rfl
  ipm goal exact hp

/-- 3c. `let` binder wrapping `R ∗ ∃ₛ y, ...` (`peelExistsInSepConj?`). -/
theorem test_head_let_sepConj_exists (base : BitVec 64) (R : BitVec 64 → SepProp)
    (P : BitVec 64 → Nat → SepProp) :
    (R (base + 4#64) ∗ P (base + 4#64) 9) ⊢
      (let addr := base + 4#64; (R addr ∗ ∃ₛ y : Nat, P addr y)) := by
  ipm intro [hr, hp]
  ipm goal exists 9
  ipm frame

/-- 3d. Nested `have` inside `∗` (right factor, left factor, and nested `∗` inside `have`). -/
theorem test_nested_have_in_sepConj_exists_right (base : BitVec 64) (R : SepProp)
    (P : BitVec 64 → Nat → SepProp) :
    (R ∗ P (base + 0x20#64) 5) ⊢
      (R ∗ (have addr := base + 0x20#64; ∃ₛ y : Nat, P addr y)) := by
  ipm intro [hr, hp]
  ipm goal exists 5
  ipm frame

theorem test_nested_have_in_sepConj_exists_left (base : BitVec 64) (R : SepProp)
    (P : BitVec 64 → Nat → SepProp) :
    (P (base + 0x20#64) 5 ∗ R) ⊢
      ((have addr := base + 0x20#64; ∃ₛ y : Nat, P addr y) ∗ R) := by
  ipm intro [hp, hr]
  ipm goal exists 5
  ipm frame

theorem test_nested_have_sepConj_deep (base : BitVec 64) (A B : BitVec 64 → SepProp)
    (P : BitVec 64 → Nat → SepProp) :
    (A base ∗ B (base + 8#64) ∗ P (base + 8#64) 11) ⊢
      (A base ∗ (have addr := base + 8#64; (B addr ∗ (have tag := addr; ∃ₛ y : Nat, P tag y)))) := by
  ipm intro [ha, hb, hp]
  ipm goal exists 11
  ipm frame

/-- 3e. `have` binder wrapping `P ∗ Q` with `ipm goal split left [...]` and `⌜φ⌝ ∗ Q` with `ipm goal split`. -/
theorem test_head_have_split_partition (base : BitVec 64) (P Q : BitVec 64 → SepProp) :
    (P (base + 8#64) ∗ Q (base + 8#64)) ⊢
      (have addr := base + 8#64; (P addr ∗ Q addr)) := by
  ipm intro [hp, hq]
  ipm goal split left [hp]
  · ipm goal exact hp
  · ipm goal exact hq

theorem test_head_have_split_auto_pure (n : Nat) (hn : n = 5) (P : Nat → SepProp) :
    P 5 ⊢ (have k := n; (⌜k = 5⌝ ∗ P k)) := by
  ipm intro hp
  ipm goal split
  · exact hn
  · subst hn; ipm goal exact hp

/-- 3f. `have` binder wrapping `|==> P` and `□ P` with `ipm update intro`. -/
theorem test_head_have_mod_bupd (base : BitVec 64) (P : BitVec 64 → SepProp) :
    P (base + 4#64) ⊢ (have addr := base + 4#64; |==> P addr) := by
  ipm intro hp
  ipm update intro
  ipm goal exact hp

theorem test_head_have_mod_pers (base : BitVec 64) (P : BitVec 64 → SepProp) :
    □ P (base + 4#64) ⊢ (have addr := base + 4#64; □ P addr) := by
  ipm intro [pers hp]
  ipm update intro
  ipm goal exact hp

/-- 3g. `have` binder wrapping `⌜φ⌝` with `ipm goal pure`, and `∀ₛ`/`-∗` with `ipm intro`. -/
theorem test_head_have_pure (n : Nat) (hn : n + 1 = 2) :
    emp ⊢ (have m := n + 1; ⌜m = 2⌝) := by
  ipm enter
  ipm goal pure
  exact hn

theorem test_head_have_intro (base : BitVec 64) (P : BitVec 64 → Nat → SepProp) :
    emp ⊢ (have addr := base + 8#64; ∀ₛ n : Nat, (have k := n; ⌜k = n⌝) -∗ P addr n -∗ P addr n) := by
  ipm enter
  ipm intro n
  ipm intro pure _
  ipm intro hp
  ipm goal exact hp

/-- 3h. `have` binder wrapping `Q1 ∧ₛ Q2` with `ipm goal split`, and nested `have` inside `∗` with
    `ipm goal split` / `ipm goal pure`. -/
theorem test_head_have_split_sepAnd (base : BitVec 64) (P Q : BitVec 64 → SepProp) :
    (P (base + 4#64) ∧ₛ Q (base + 4#64)) ⊢ (have addr := base + 4#64; (P addr ∧ₛ Q addr)) := by
  ipm intro hpq
  ipm goal split
  · ipm goal apply hyp hpq
  · ipm goal apply hyp hpq

theorem test_nested_have_pure_in_sepConj (n : Nat) (hn : n = 7) (P : Nat → SepProp) :
    P 7 ⊢ ((have k := n; ⌜k = 7⌝) ∗ P 7) := by
  ipm intro hp
  ipm goal split
  · exact hn
  · ipm goal exact hp

-- 3i. Deep (>32) `have` chain and large duplicated `have` chain (exercises `stripGoalHeadLets`
--     iteration and local-`let` lift fallback without AST blowup).
theorem test_head_have_deep_chain (base : BitVec 64) (P : BitVec 64 → Nat → SepProp) :
    P (base + 0x10#64) 7 ⊢
      (have a0 := base; have a1 := a0; have a2 := a1; have a3 := a2; have a4 := a3;
       have a5 := a4; have a6 := a5; have a7 := a6; have a8 := a7; have a9 := a8;
       have a10 := a9; have a11 := a10; have a12 := a11; have a13 := a12; have a14 := a13;
       have a15 := a14; have a16 := a15; have a17 := a16; have a18 := a17; have a19 := a18;
       have a20 := a19; have a21 := a20; have a22 := a21; have a23 := a22; have a24 := a23;
       have a25 := a24; have a26 := a25; have a27 := a26; have a28 := a27; have a29 := a28;
       have a30 := a29; have a31 := a30; have a32 := a31; have a33 := a32; have a34 := a33;
       have a35 := a34 + 0x10#64;
       ∃ₛ y : Nat, P a35 y) := by
  ipm intro hp
  ipm goal exists 7
  ipm goal exact hp

theorem test_head_have_doubling_chain_no_blowup (x : BitVec 64) (P : BitVec 64 → Nat → SepProp) :
    (have t1 := x + x; have t2 := t1 + t1; have t3 := t2 + t2; have t4 := t3 + t3;
     have t5 := t4 + t4; have t6 := t5 + t5; have t7 := t6 + t6; have t8 := t7 + t7;
     have t9 := t8 + t8; have t10 := t9 + t9; have t11 := t10 + t10; have t12 := t11 + t11;
     have t13 := t12 + t12; have t14 := t13 + t13; have t15 := t14 + t14;
     P t15 7) ⊢
      (have t1 := x + x; have t2 := t1 + t1; have t3 := t2 + t2; have t4 := t3 + t3;
       have t5 := t4 + t4; have t6 := t5 + t5; have t7 := t6 + t6; have t8 := t7 + t7;
       have t9 := t8 + t8; have t10 := t9 + t9; have t11 := t10 + t10; have t12 := t11 + t11;
       have t13 := t12 + t12; have t14 := t13 + t13; have t15 := t14 + t14;
       ∃ₛ y : Nat, P t15 y) := by
  ipm intro hp
  ipm goal exists 7
  ipm goal exact hp

-- 3j. Framing (`ipm frame [hp]`, bypassing `sepFrameCore` fallback) on top-level `have`,
--     `∗`-nested `have`, and hypotheses carrying a leading `have`.
theorem test_frame_only_head_have (base : BitVec 64) (P : BitVec 64 → SepProp) :
    P (base + 4#64) ⊢ (have addr := base + 4#64; P addr) := by
  ipm intro hp
  ipm frame [hp]

theorem test_frame_only_nested_have_in_sepConj (base : BitVec 64) (R : SepProp)
    (P : BitVec 64 → SepProp) :
    (R ∗ P (base + 4#64)) ⊢ (R ∗ (have addr := base + 4#64; P addr)) := by
  ipm intro [hr, hp]
  ipm frame [hp]
  ipm goal exact hr

theorem test_frame_only_hyp_with_head_have (base : BitVec 64) (R : SepProp)
    (P : BitVec 64 → SepProp) :
    ((have addr := base + 4#64; P addr) ∗ R) ⊢ (P (base + 4#64) ∗ R) := by
  ipm intro [hp, hr]
  ipm frame [hp]
  ipm goal exact hr

-- 3k. `have` wrapping a non-reducible user spatial `def` unfolds in one `reduceIpmHead?` pass.
private def userPairDef (P Q : BitVec 64 → SepProp) (a : BitVec 64) : SepProp :=
  P a ∗ Q a

theorem test_head_have_user_def_destruct (base : BitVec 64) (P Q : BitVec 64 → SepProp) :
    (have addr := base + 8#64; userPairDef P Q addr) ⊢ (Q (base + 8#64) ∗ P (base + 8#64)) := by
  ipm intro [hp, hq]
  ipm frame

-- 3l. Negative test: `have` wrapping a non-existential `∗` goal still reports a clean error.
/-- error: IPM exists: goal is not an existential `∃ₛ`, got `P (base + 4#64) ∗ Q (base + 4#64)` -/
#guard_msgs in
example (base : BitVec 64) (P Q : BitVec 64 → SepProp) :
    (P (base + 4#64) ∗ Q (base + 4#64)) ⊢ (have addr := base + 4#64; (P addr ∗ Q addr)) := by
  ipm intro [hp, hq]
  ipm goal exists 0

end AtomSep.Testing.IpmV3UpgradesTest
