/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Arm64.IPM
meta import Lean
meta import ProofLib.Arm64.IPM

/-!
# IPM Batch Conjunction Destructuring Performance & Regression Tests

Covers:
1. 40-leaf flat `ipm enter as [h0, ..., h39]` end-to-end proof and heartbeat / proof-DAG scaling.
2. 40-leaf conjunction with `.wild` (`_`) drops and all-`.wild` drop.
3. Arbitrarily nested conjunctions `[[h0, h1], [_, h2], ...]`, including user-defined wrapper
   unfolding via `reduceIpmHead?`.
4. Mixed leaves (`pure`, `pers`, `mod`, `⟨x, h⟩`, `(ha | hb)`).
5. `□ (A ∗ B)` conjunction destructuring (top-level and nested inside `∗`).
6. Pure `⌜φ ∧ ψ⌝` conjunction destructuring (top-level and nested inside `∗`).
7. `ipm have [a, b, c] from hyp h` in a non-empty spatial context.
8. Negative `#guard_msgs` diagnostic check for conjunct count mismatches.
-/

set_option autoImplicit false

namespace AtomSep.Testing.IpmDestructConjPerf

open Lean Meta Elab Tactic
open Arm64 AtomSep AtomSep.IPM AtomSep.IPM.Engine AtomSep.IPM.CoreOps

/-! ## 1. Functional End-to-End Regression Proofs -/

/-- 40-leaf flat `ipm enter as [h0, ..., h39]` enters cleanly and binds all 40 spatial leaves. -/
theorem test_flat40_idents (P : Nat → SepProp) :
    (P 0 ∗ P 1 ∗ P 2 ∗ P 3 ∗ P 4 ∗ P 5 ∗ P 6 ∗ P 7 ∗ P 8 ∗ P 9 ∗
     P 10 ∗ P 11 ∗ P 12 ∗ P 13 ∗ P 14 ∗ P 15 ∗ P 16 ∗ P 17 ∗ P 18 ∗ P 19 ∗
     P 20 ∗ P 21 ∗ P 22 ∗ P 23 ∗ P 24 ∗ P 25 ∗ P 26 ∗ P 27 ∗ P 28 ∗ P 29 ∗
     P 30 ∗ P 31 ∗ P 32 ∗ P 33 ∗ P 34 ∗ P 35 ∗ P 36 ∗ P 37 ∗ P 38 ∗ P 39) ⊢
    (P 39 ∗ P 20 ∗ P 0) := by
  ipm enter as [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9,
                h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
                h20, h21, h22, h23, h24, h25, h26, h27, h28, h29,
                h30, h31, h32, h33, h34, h35, h36, h37, h38, h39]
  ipm frame [h39, h20, h0]

/-- 40-leaf flat conjunction with `.wild` (`_`) drops retains exact named leaves. -/
theorem test_flat40_wilds (P : Nat → SepProp) :
    (P 0 ∗ P 1 ∗ P 2 ∗ P 3 ∗ P 4 ∗ P 5 ∗ P 6 ∗ P 7 ∗ P 8 ∗ P 9 ∗
     P 10 ∗ P 11 ∗ P 12 ∗ P 13 ∗ P 14 ∗ P 15 ∗ P 16 ∗ P 17 ∗ P 18 ∗ P 19 ∗
     P 20 ∗ P 21 ∗ P 22 ∗ P 23 ∗ P 24 ∗ P 25 ∗ P 26 ∗ P 27 ∗ P 28 ∗ P 29 ∗
     P 30 ∗ P 31 ∗ P 32 ∗ P 33 ∗ P 34 ∗ P 35 ∗ P 36 ∗ P 37 ∗ P 38 ∗ P 39) ⊢
    (P 0 ∗ P 19 ∗ P 38) := by
  ipm enter as [h0, _, h2, _, h4, _, h6, _, h8, _,
                h10, _, h12, _, h14, _, h16, _, h18, h19,
                _, h21, _, h23, _, h25, _, h27, _, h29,
                _, h31, _, h33, _, h35, _, h37, h38, _]
  ipm frame [h0, h19, h38]

private def wrappedPair (A B : SepProp) : SepProp := A ∗ B

/-- Nested conjunctions with wildcards and a user-defined `wrappedPair` unfolded via `reduceIpmHead?`. -/
theorem test_nested_and_unfold (A B C D E F : SepProp) :
    ((wrappedPair A B ∗ (C ∗ D)) ∗ (E ∗ F)) ⊢ (A ∗ D ∗ F) := by
  ipm enter as [[[ha, _], [_, hd]], [_, hf]]
  ipm frame [ha, hd, hf]

/-- Mixed leaves inside a conjunction: `pure`, `pers`, `mod`, `⟨x, h⟩`, and `(ha | hb)`. -/
theorem test_mixed_leaves (A B C : SepProp) (P : Nat → SepProp) (φ : Prop) :
    (⌜φ⌝ ∗ □ A ∗ (|==> B) ∗ (∃ₛ n : Nat, P n) ∗ (C ∨ₛ A)) ⊢
      (|==> (⌜φ⌝ ∗ A ∗ B ∗ (∃ₛ m : Nat, P m) ∗ (C ∨ₛ A))) := by
  ipm enter as [pure hphi, pers ha, mod hb, ⟨n, hn⟩, (hc | ha2)]
  · ipm update intro
    ipm goal split
    · ipm goal pure; exact hphi
    · ipm frame [ha, hb]
      ipm goal split left [hn]
      · ipm goal exists n; ipm goal exact hn
      · ipm goal left; ipm goal exact hc
  · ipm update intro
    ipm goal split
    · ipm goal pure; exact hphi
    · ipm frame [ha, hb]
      ipm goal split left [hn]
      · ipm goal exists n; ipm goal exact hn
      · ipm goal right; ipm goal exact ha2

/-- `□ (A ∗ B)` conjunction destructuring both at top level and nested inside `∗`. -/
theorem test_box_sepConj_top (A B : SepProp) :
    (□ (A ∗ B)) ⊢ (A ∗ B ∗ A) := by
  ipm enter as [pers ha, pers hb]
  ipm frame [ha, hb, ha]

theorem test_box_sepConj_nested (A B C : SepProp) :
    (C ∗ □ (A ∗ B)) ⊢ (A ∗ C ∗ B) := by
  ipm enter as [hc, [pers ha, hb]]
  ipm frame [ha, hc]
  ipm have ha_copy from hyp hb
  ipm goal apply by AtomSep.pers_elim B
  ipm goal exact ha_copy

/-- Pure `⌜φ ∧ ψ⌝` conjunction destructuring at top level and nested inside `∗`. -/
theorem test_pure_and_top (φ ψ : Prop) :
    (⌜φ ∧ ψ⌝ : SepProp) ⊢ ⌜ψ ∧ φ⌝ := by
  ipm enter as [hphi, hpsi]
  ipm goal pure
  exact ⟨hpsi, hphi⟩

theorem test_pure_and_nested (A : SepProp) (φ ψ : Prop) :
    (A ∗ ⌜φ ∧ ψ⌝) ⊢ (⌜ψ ∧ φ⌝ ∗ A) := by
  ipm enter as [ha, [hphi, hpsi]]
  ipm goal split
  · ipm goal pure; exact ⟨hpsi, hphi⟩
  · ipm goal exact ha

/-- `ipm have [a, b, c] from hyp h` in a non-empty spatial context, including reusing `h`. -/
theorem test_have_conj_from_hyp (A B C D E : SepProp) :
    (D ∗ (A ∗ B ∗ C) ∗ E) ⊢ (C ∗ D ∗ A ∗ E ∗ B) := by
  ipm enter as [hd, h, he]
  ipm have [h, hb, hc] from hyp h
  ipm frame [hc, hd, h, he, hb]

-- Diagnostic check: too many conjunct patterns still reports the expected `P ∗ Q` error.
/--
error: IPM: expected `P ∗ Q` for conjunction pattern, got `B`
-/
#guard_msgs in
theorem test_conj_mismatch_error (A B : SepProp) : (A ∗ B) ⊢ A := by
  ipm enter as [ha, hb, hc]

/-! ## 2. Heartbeat, Wall-Time, & Proof-Term Size Benchmarks -/

meta section

private def exprDagSize (e : Expr) : Nat :=
  let rec go (e : Expr) (seen : Std.HashSet Expr) : Std.HashSet Expr :=
    if seen.contains e then seen
    else
      let seen := seen.insert e
      match e with
      | .app f a => go a (go f seen)
      | .lam _ t b _ => go b (go t seen)
      | .forallE _ t b _ => go b (go t seen)
      | .letE _ t v b _ => go b (go v (go t seen))
      | .mdata _ b => go b seen
      | .proj _ _ s => go s seen
      | _ => seen
  (go e {}).size

private def countConstOccs (e : Expr) (target : Name) : Nat :=
  let rec go (e : Expr) : Nat :=
    match e with
    | .const nm _ => if nm == target then 1 else 0
    | .app f a => go f + go a
    | .lam _ t b _ => go t + go b
    | .forallE _ t b _ => go t + go b
    | .letE _ t v b _ => go t + go v + go b
    | .mdata _ b => go b
    | .proj _ _ s => go s
    | _ => 0
  go e

private def mkRightSepConj (atoms : Array Expr) : Expr :=
  if atoms.isEmpty then mkConst ``AtomSep.emp
  else
    let rec go (i : Nat) : Expr :=
      if i + 1 ≥ atoms.size then atoms[i]!
      else mkApp2 (mkConst ``AtomSep.sepConj) atoms[i]! (go (i + 1))
    go 0

private def runDestructBench : MetaM Unit := do
  let natTy := mkConst ``Nat
  let sepPropTy := mkConst ``AtomSep.SepProp
  withLocalDeclD `P (← mkArrow natTy sepPropTy) fun pFn =>
  withLocalDeclD `Q sepPropTy fun qAtom => do
    let buildCase (n : Nat) (mkPat : Nat → CoreOps.IPat) : Expr × CoreOps.IPat :=
      Id.run do
        let mut atoms : Array Expr := #[]
        let mut pats : List CoreOps.IPat := []
        for i in [0:n] do
          atoms := atoms.push (mkApp pFn (mkNatLit i))
          pats := pats ++ [mkPat i]
        return (mkRightSepConj atoms, .conj pats)

    let runOne (label : String) (pre : Expr) (pat : CoreOps.IPat)
        (maxKhb maxDag expectedEnv expectedMonoMax : Nat) : MetaM Unit := do
      let goalTy := mkApp2 (mkConst ``AtomSep.Entails) pre qAtom
      let m ← mkFreshExprMVar goalTy .syntheticOpaque `hbench
      let hb0 ← IO.getNumHeartbeats
      let gs ← Term.TermElabM.run'
        ((startCore m.mvarId! (some pat)).run
          { elaborator := `benchDestruct } |>.run' { goals := [m.mvarId!] })
      let khb := ((← IO.getNumHeartbeats) - hb0) / 1000
      if gs.length != 1 then
        throwError "{label}: expected 1 subgoal, got {gs.length}"
      let prf ← instantiateMVars m
      Meta.check prf
      let dag := exprDagSize prf
      let sepConjCount := countConstOccs prf ``EnvsEntails.elim_spatial_sepConj
      let entailsCount := countConstOccs prf ``EnvsEntails.elim_spatial_entails
      let envCount := countConstOccs prf ``EnvsEntails.elim_spatial_env
      let monoCount :=
        countConstOccs prf ``IpmLogic.sepConj_mono +
        countConstOccs prf ``IpmLogic.sepConj_mono_left +
        countConstOccs prf ``IpmLogic.sepConj_mono_right
      if sepConjCount != 0 then
        throwError "{label}: expected 0 `elim_spatial_sepConj` occurrences, got {sepConjCount}"
      if entailsCount != 0 then
        throwError "{label}: expected 0 `elim_spatial_entails` occurrences, got {entailsCount}"
      if envCount != expectedEnv then
        throwError "{label}: expected {expectedEnv} `elim_spatial_env` occurrences, got {envCount}"
      if monoCount > expectedMonoMax then
        throwError "{label}: expected ≤ {expectedMonoMax} `sepConj_mono*` occurrences, got {monoCount}"
      if khb > maxKhb then
        throwError "{label}: heartbeat regression ({khb} khb > {maxKhb} khb)"
      if dag > maxDag then
        throwError "{label}: proof DAG regression ({dag} nodes > {maxDag} nodes)"

    let (pre40, pat40Idents) := buildCase 40 (fun i => .ident (Name.mkSimple s!"h{i}"))
    let (_, pat40Wilds) := buildCase 40 (fun i =>
      if i % 4 == 1 then .wild else .ident (Name.mkSimple s!"h{i}"))
    let (_, pat40AllWilds) := buildCase 40 (fun _ => .wild)
    let (pre100, pat100Idents) := buildCase 100 (fun i => .ident (Name.mkSimple s!"k{i}"))

    runOne "flat40_idents" pre40 pat40Idents 30 800 1 0
    runOne "flat40_wilds" pre40 pat40Wilds 30 1100 1 40
    runOne "flat40_all_wilds" pre40 pat40AllWilds 30 600 0 0
    runOne "flat100_idents" pre100 pat100Idents 60 1800 1 0

end

run_meta runDestructBench

/-- Regression test: `ipm enter as [hA, hB, hU, hQ]` followed by `ipm have ... consuming hA`
    and `ipm exit` must preserve the left-associated spatial spine `((((B ∗ U) ∗ Q) ∗ Alo) ∗ Ahi)`. -/
theorem test_ipm_enter_exit_left_assoc_shape (A B U Q Alo Ahi : SepProp)
    (hsplit : A ⊢ Alo ∗ Ahi) :
    (A ∗ B ∗ U ∗ Q) ⊢ (Alo ∗ Ahi ∗ B ∗ U ∗ Q) := by
  ipm enter as [hA, hB, hU, hQ]
  ipm have [hAlo, hAhi] consuming hA by hsplit
  ipm exit
  ipm enter as [_hE, [[[hB, hU], hQ], hAlo], hAhi]
  ipm frame!

/-- Regression test: deferred existential leaves inside a conjunction must preserve exact
    left-to-right spatial order across `ipm exit` / `ipm enter`. -/
theorem test_ipm_enter_exit_exists_order (A C D : SepProp) (Φ : Nat → SepProp) (P : Nat → Prop) :
    ((∃ₛ x : Nat, ⌜P x⌝ ∗ Φ x) ∗ (A ∗ (C ∗ D))) ⊢ (∃ₛ x : Nat, Φ x ∗ A ∗ C ∗ D) := by
  ipm enter as [⟨x, [pure _hx, hPhi]⟩, [hA, [hC, hD]]]
  ipm exit
  ipm enter as [_hE, [[[hPhi, hA], hC], hD]]
  ipm goal exists x
  ipm frame!

theorem test_ipm_enter_exit_mid_exists_order (Src F : SepProp) (Φ : Nat → SepProp) :
    (Src ∗ (∃ₛ x : Nat, Φ x) ∗ F) ⊢ (∃ₛ x : Nat, Src ∗ Φ x ∗ F) := by
  ipm enter as [hSrc, ⟨x, hPhi⟩, hF]
  ipm exit
  ipm enter as [_hE, [[hSrc, hPhi], hF]]
  ipm goal exists x
  ipm frame!

end AtomSep.Testing.IpmDestructConjPerf
