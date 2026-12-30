/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Process.Types
public import ProofLib.Arm64.Logic.Core
import Lean
import ProofLib.Arm64.IPM
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Core.V5.MidProg.IpmBridge
public meta import Lean
meta import ProofLib.Arm64.IPM
meta import ProofLib.Arm64.Sep.Tactics
meta import ProofLib.Core.V5.MidProg.IpmBridge

/-!
# Regression Tests for IPM Positional/Auto-Name Stability & `pull_pure` Metavariable Pinning

Verifies two ProofLib compatibility invariants across internal proof-term optimizations:
1. Internal `Env.flattenBalanced` tree balancing (`≥ 8` spatial leaves) is completely decoupled from
   user-visible `ipm enter` positional ordering and auto-generated `H`, `H1`, ..., `H<n>` names
   across `7`, `8`, `10`, and `16`-leaf contexts — both through `ipm exit` (`stopCore`) and through
   V5 clean exit (`v5ExitIpmClean` with empty or persistent `Δp`).
2. Reflective `SepIdxTree` proof terms emitted by `sep_perm` preserve exact syntactic `lhs = rhs`
   and `lhs ⊢ rhs` types (never leaking unreduced `SepIdxTree.eval` types or unsolved metavariables
   through `Term.exprToSyntax`, `Entails.of_eq`, `AtomSep.Reaches.mono_pre`, or `Reaches.pure_left`).
-/

set_option autoImplicit false

namespace AtomSep.Testing.IpmCompatRegression

open Lean Meta Elab Tactic
open Arm64 Arm64.Process AtomSep AtomSep.IPM AtomSep.IPM.Engine AtomSep.IPM.CoreOps
open ProofLib.Core.V5

/-! ## 1. Structural & Tactic Checks: `ipm enter` Ordering and `H<n>` Auto-Naming (7/8/10/16 Leaves) -/

private meta def buildRightAssocChain (pFVar : Expr) (n : Nat) : Expr :=
  match n with
  | 0 => mkConst ``AtomSep.emp
  | _ => Id.run do
    let mut cur := mkApp pFVar (mkNatLit (n - 1))
    let mut i := n - 1
    while i > 0 do
      i := i - 1
      cur := mkApp2 (mkConst ``AtomSep.sepConj) (mkApp pFVar (mkNatLit i)) cur
    return cur

private meta partial def peelLeftAssoc (cur : Expr) : Array Expr :=
  let c := cur.cleanupAnnotations
  if c.isAppOfArity ``AtomSep.sepConj 2 then
    let l := c.getArg! 0
    let r := c.getArg! 1
    if r.cleanupAnnotations.isAppOfArity ``AtomSep.sepConj 2 then
      #[]
    else
      let leftAcc := peelLeftAssoc l
      if leftAcc.isEmpty && l.cleanupAnnotations.isAppOfArity ``AtomSep.sepConj 2 then #[]
      else leftAcc.push r
  else
    #[c]

private meta def assertLeftAssocSpine (label : String) (e : Expr) (pFVar : Expr) (n : Nat) :
    MetaM Unit := do
  let leaves := peelLeftAssoc e
  if leaves.size != n then
    throwError "{label}: expected left-associated spine of {n} leaves, got {leaves.size} in:\n  {e}"
  for i in [0:n] do
    let expected := mkApp pFVar (mkNatLit i)
    if leaves[i]! != expected then
      throwError "{label}: leaf {i} mismatch: expected {expected}, got {leaves[i]!}"

private meta def expectedLeftAutoNames (base : String) (n : Nat) : Array String := Id.run do
  let mut out : Array String := Array.mkEmpty n
  if n == 0 then return out
  out := out.push base
  for i in [1:n] do
    out := out.push s!"{base}{n - i}"
  return out

private meta def checkCompatForLeafCount (n : Nat) : TacticM Unit := do
  let pTy ← mkArrow (mkConst ``Nat) (mkConst ``SepProp)
  withLocalDeclD `p pTy fun pFVar =>
  withLocalDeclD `Q (mkConst ``SepProp) fun qFVar =>
  withLocalDeclD `ro (mkApp (mkConst ``BitVec) (mkNatLit 64)) fun roFVar =>
  withLocalDeclD `roBs (mkApp (mkConst ``List [Level.zero]) (mkApp (mkConst ``BitVec) (mkNatLit 8))) fun bsFVar => do
    let pre := buildRightAssocChain pFVar n
    let pat : IPat := .conj ((List.range n).map fun i => .ident (Name.mkSimple s!"h{i}"))

    -- (A) `ipm enter as [h0, ..., h_{n-1}]` -> `ipm exit` -> bare `ipm enter`:
    --     internal balancing activates at `n ≥ 8`, yet exit shape & re-entry names stay uniform.
    let g0 ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ``AtomSep.Entails) pre qFVar)
    let [gEntered] ← startCore g0.mvarId! (some pat)
      | throwError "n={n}: startCore with explicit names did not return 1 goal"
    let some (_, _, Δs1, _) ← gEntered.withContext do
        parseEnvsEntailsCtx? (← instantiateMVars (← gEntered.getType))
      | throwError "n={n}: expected EnvsEntails after enter"
    let leaves1 ← gEntered.withContext (envLeaves Δs1)
    if leaves1.size != n then
      throwError "n={n}: expected {n} spatial leaves, got {leaves1.size}"
    for i in [0:n] do
      let (nm, prop) := leaves1[i]!
      if nm != s!"h{i}" || prop != mkApp pFVar (mkNatLit i) then
        throwError "n={n}: enter leaf {i} mismatch: got ({nm}, {prop})"
    let expectedLeft : Bool := decide (n < 8)
    let gotLeft := isLeftSpineEnv Δs1
    if gotLeft != expectedLeft then
      throwError "n={n}: expected isLeftSpineEnv = {expectedLeft}, got {gotLeft}"

    let [gExited] ← stopCore gEntered
      | throwError "n={n}: stopCore did not return 1 goal"
    let exitTy ← gExited.withContext do instantiateMVars (← gExited.getType)
    let exitLhs := exitTy.cleanupAnnotations.getArg! 0
    if !exitLhs.cleanupAnnotations.isAppOfArity ``AtomSep.sepConj 2 then
      throwError "n={n}: expected □ emp ∗ Δs after stopCore, got {exitLhs}"
    assertLeftAssocSpine s!"n={n} stopCore" (exitLhs.cleanupAnnotations.getArg! 1) pFVar n

    let [gReEntered] ← startCore gExited none
      | throwError "n={n}: bare startCore after stopCore did not return 1 goal"
    let some (_, _, Δs2, _) ← gReEntered.withContext do
        parseEnvsEntailsCtx? (← instantiateMVars (← gReEntered.getType))
      | throwError "n={n}: expected EnvsEntails after re-enter"
    let leaves2 ← gReEntered.withContext (envLeaves Δs2)
    let expStopNames := expectedLeftAutoNames "H1" n
    if leaves2.size != n then
      throwError "n={n}: expected {n} leaves after stopCore+enter, got {leaves2.size}"
    for i in [0:n] do
      let (nm, prop) := leaves2[i]!
      if nm != expStopNames[i]! || prop != mkApp pFVar (mkNatLit i) then
        throwError "n={n}: stopCore+enter leaf {i} mismatch: expected ({expStopNames[i]!}, p {i}), got ({nm}, {prop})"

    -- (B) `v5ExitIpmClean` with empty `Δp` -> bare `ipm enter`:
    --     must emit canonical left-associated spine and yield exact `H, H{n-1}, ..., H1` names.
    let gV5 ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ``AtomSep.Entails) pre qFVar)
    let [gV5Entered] ← startCore gV5.mvarId! (some pat)
      | throwError "n={n}: v5 startCore failed"
    let gV5Exited ← v5ExitIpmClean gV5Entered
    let v5ExitTy ← gV5Exited.withContext do instantiateMVars (← gV5Exited.getType)
    assertLeftAssocSpine s!"n={n} v5ExitIpmClean(empty)" (v5ExitTy.cleanupAnnotations.getArg! 0) pFVar n
    let [gV5Re] ← startCore gV5Exited none
      | throwError "n={n}: bare startCore after v5ExitIpmClean(empty) failed"
    let some (_, _, ΔsV5, _) ← gV5Re.withContext do
        parseEnvsEntailsCtx? (← instantiateMVars (← gV5Re.getType))
      | throwError "n={n}: expected EnvsEntails after v5 re-enter"
    let leavesV5 ← gV5Re.withContext (envLeaves ΔsV5)
    let expV5Names := expectedLeftAutoNames "H" n
    if leavesV5.size != n then
      throwError "n={n}: expected {n} leaves after v5ExitIpmClean+enter, got {leavesV5.size}"
    for i in [0:n] do
      let (nm, prop) := leavesV5[i]!
      if nm != expV5Names[i]! || prop != mkApp pFVar (mkNatLit i) then
        throwError "n={n}: v5ExitIpmClean+enter leaf {i} mismatch: expected ({expV5Names[i]!}, p {i}), got ({nm}, {prop})"

    -- (C) `v5ExitIpmClean` with a single persistent `ptsTo ro .discarded roBs` leaf in `Δp`:
    let roAtom := mkApp3 (mkConst ``AtomSep.ptsTo) roFVar (mkConst ``AtomSep.Dfrac.discarded) bsFVar
    let prePers := mkApp2 (mkConst ``AtomSep.sepConj) roAtom pre
    let patPers : IPat := .conj [.pers `hro, pat]
    let gP ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ``AtomSep.Entails) prePers qFVar)
    let [gPEntered] ← startCore gP.mvarId! (some patPers)
      | throwError "n={n}: pers startCore failed"
    let gPExited ← v5ExitIpmClean gPEntered
    let pExitTy ← gPExited.withContext do instantiateMVars (← gPExited.getType)
    let pExitLhs := pExitTy.cleanupAnnotations.getArg! 0
    if !pExitLhs.cleanupAnnotations.isAppOfArity ``AtomSep.sepConj 2 then
      throwError "n={n}: expected ro ∗ Δs after v5ExitIpmClean(pers), got {pExitLhs}"
    assertLeftAssocSpine s!"n={n} v5ExitIpmClean(pers)" (pExitLhs.cleanupAnnotations.getArg! 1) pFVar n
    let [gPRe] ← startCore gPExited none
      | throwError "n={n}: bare startCore after v5ExitIpmClean(pers) failed"
    let some (_, ΔpRe, ΔsPRe, _) ← gPRe.withContext do
        parseEnvsEntailsCtx? (← instantiateMVars (← gPRe.getType))
      | throwError "n={n}: expected EnvsEntails after pers re-enter"
    let pLeaves ← gPRe.withContext (envLeaves ΔpRe)
    if pLeaves.size != 1 || pLeaves[0]!.1 != "H" then
      throwError "n={n}: expected single persistent leaf H, got {pLeaves.map Prod.fst}"
    let sLeaves ← gPRe.withContext (envLeaves ΔsPRe)
    if sLeaves.size != n then
      throwError "n={n}: expected {n} spatial leaves after pers re-enter, got {sLeaves.size}"
    for i in [0:n] do
      let (nm, prop) := sLeaves[i]!
      if nm != expStopNames[i]! || prop != mkApp pFVar (mkNatLit i) then
        throwError "n={n}: v5ExitIpmClean(pers)+enter leaf {i} mismatch: expected ({expStopNames[i]!}, p {i}), got ({nm}, {prop})"

private meta def runAllLeafCountCompatChecks : MetaM Unit :=
  Term.TermElabM.run' <|
    (do
      for n in [7, 8, 10, 16] do
        checkCompatForLeafCount n).run { elaborator := `IpmCompatRegression } |>.run' { goals := [] }

run_meta runAllLeafCountCompatChecks

/-- 7-leaf (`< 8`, unbalanced) vs 8-leaf (`≥ 8`, balanced) end-to-end `v5_ipm_do` round-trip:
    exact auto-generated `H<n>` names (`H`, `H6`/`H7`, ..., `H1`) remain uniform across the
    balancing threshold when a spatial leaf is updated inside `v5_ipm_do`. -/
public theorem test_v5_ipm_do_auto_names_7 (p : Nat → SepProp) (q1 q5 : SepProp)
    (h1 : p 1 ⊢ q1) (h5 : p 5 ⊢ q5) :
    (p 0 ∗ p 1 ∗ p 2 ∗ p 3 ∗ p 4 ∗ p 5 ∗ p 6) ⊢
      (p 0 ∗ q1 ∗ p 2 ∗ p 3 ∗ p 4 ∗ q5 ∗ p 6) := by
  ipm enter as [h0, h1p, h2, h3, h4, h5p, h6]
  v5_ipm_do (refine Entails.trans (by sep_perm : _ ⊢ (p 1 ∗ p 5) ∗ _) ?_;
             refine Entails.trans (sepConj_mono_left _ (sepConj_mono h1 h5)) ?_;
             refine Entails.trans (by sep_perm : _ ⊢ ((((((p 0 ∗ q1) ∗ p 2) ∗ p 3) ∗ p 4) ∗ q5) ∗ p 6)) ?_)
  -- `p 1` (slot 1) -> `H6`, `p 5` (slot 5) -> `H2`
  ipm have hq1 consuming H6 by (Entails.refl q1)
  ipm have hq5 consuming H2 by (Entails.refl q5)
  ipm frame

public theorem test_v5_ipm_do_auto_names_8 (p : Nat → SepProp) (q1 q5 : SepProp)
    (h1 : p 1 ⊢ q1) (h5 : p 5 ⊢ q5) :
    (p 0 ∗ p 1 ∗ p 2 ∗ p 3 ∗ p 4 ∗ p 5 ∗ p 6 ∗ p 7) ⊢
      (p 0 ∗ q1 ∗ p 2 ∗ p 3 ∗ p 4 ∗ q5 ∗ p 6 ∗ p 7) := by
  ipm enter as [h0, h1p, h2, h3, h4, h5p, h6, h7]
  -- After entering 8 leaves, Δs is balanced internally; `v5_ipm_do` must exit left-associated.
  v5_ipm_do (refine Entails.trans (by sep_perm : _ ⊢ (p 1 ∗ p 5) ∗ _) ?_;
             refine Entails.trans (sepConj_mono_left _ (sepConj_mono h1 h5)) ?_;
             refine Entails.trans (by sep_perm : _ ⊢ (((((((p 0 ∗ q1) ∗ p 2) ∗ p 3) ∗ p 4) ∗ q5) ∗ p 6) ∗ p 7)) ?_)
  -- `p 1` (slot 1) -> `H7`, `p 5` (slot 5) -> `H3`
  ipm have hq1 consuming H7 by (Entails.refl q1)
  ipm have hq5 consuming H3 by (Entails.refl q5)
  ipm frame

public theorem test_ipm_enter_exit_positional_16 (p : Nat → SepProp) :
    (p 0 ∗ p 1 ∗ p 2 ∗ p 3 ∗ p 4 ∗ p 5 ∗ p 6 ∗ p 7 ∗
     p 8 ∗ p 9 ∗ p 10 ∗ p 11 ∗ p 12 ∗ p 13 ∗ p 14 ∗ p 15) ⊢
      (p 15 ∗ p 14 ∗ p 13 ∗ p 12 ∗ p 11 ∗ p 10 ∗ p 9 ∗ p 8 ∗
       p 7 ∗ p 6 ∗ p 5 ∗ p 4 ∗ p 3 ∗ p 2 ∗ p 1 ∗ p 0) := by
  ipm enter as [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
  ipm exit
  ipm enter as [_, [[[[[[[[[[[[[[[a0, a1], a2], a3], a4], a5], a6], a7],
    a8], a9], a10], a11], a12], a13], a14], a15]]
  ipm frame

/-! ## 2. `pull_pure` / `AtomSep.Reaches.mono_pre` Metavariable Pinning Under `SepIdxTree` `sep_perm` -/

private meta partial def splitSepAtomsLocal (e : Expr) : Array Expr :=
  let c := e.consumeMData
  if c.isAppOfArity ``AtomSep.sepConj 2 then
    splitSepAtomsLocal (c.getArg! 0) ++ splitSepAtomsLocal (c.getArg! 1)
  else
    #[e]

private meta def joinSepListLocal : List Expr → Expr
  | [] => mkConst ``AtomSep.emp
  | [x] => x
  | x :: xs => mkApp2 (mkConst ``AtomSep.sepConj) x (joinSepListLocal xs)

/-- Downstream macro idiom: solve `eqGoal : pre = newPre` with `sep_perm`, embed it via
    `Term.exprToSyntax`, and pass `Entails.of_eq` directly to `Reaches.mono_pre ... (Reaches.pure_left ?_)`.
    Requires `sep_perm` to expose exact syntactic `pre = newPre` (never unreduced `SepIdxTree.eval`). -/
local elab "pull_pure_compat " pat:rcasesPat : tactic => withMainContext do
  let tgt := (← instantiateMVars (← getMainTarget)).consumeMData
  unless tgt.isAppOfArity ``AtomSep.Reaches 4 do
    throwError "pull_pure_compat: expected Reaches goal"
  let pre := tgt.getArg! 2
  let atoms := splitSepAtomsLocal pre
  let some idx := atoms.findIdx? (fun a => a.consumeMData.isAppOfArity ``AtomSep.pure 1)
    | throwError "pull_pure_compat: no pure atom found"
  let pureAtom := atoms[idx]!
  let rest := (atoms.toList.take idx) ++ (atoms.toList.drop (idx + 1))
  let newPre := mkApp2 (mkConst ``AtomSep.sepConj) pureAtom (joinSepListLocal rest)
  let eqGoal ← mkFreshExprMVar (← mkEq pre newPre)
  let (gs, _) ← runTactic eqGoal.mvarId! (← `(tactic| sep_perm))
  unless gs.isEmpty do throwError "pull_pure_compat: sep_perm failed"
  evalTactic (← `(tactic|
    refine _root_.AtomSep.Reaches.mono_pre
      (_root_.AtomSep.Entails.of_eq $(← Term.exprToSyntax eqGoal))
      (_root_.AtomSep.Reaches.pure_left ?_)))
  evalTactic (← `(tactic| rintro $pat))

/-- Verify `pull_pure_compat` leaves zero unsolved metavariables on multi-atom `Reaches` goals. -/
public theorem test_pull_pure_macro_mvar_pinning
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {post : BitVec 64 → SepProp}
    (a b c d e : SepProp) (φ ψ : Prop)
    (hcont : φ → ψ → Reaches onExit pc (a ∗ b ∗ c ∗ d ∗ e) post) :
    Reaches onExit pc (a ∗ b ∗ ⌜φ⌝ ∗ c ∗ d ∗ ⌜ψ⌝ ∗ e) post := by
  pull_pure_compat hφ
  pull_pure_compat hψ
  exact Reaches.mono_pre (by sep_perm) (hcont hφ hψ)

/-- Verify direct `Reaches.mono_pre (Entails.of_eq (by sep_perm)) (Reaches.pure_left ...)` pins both
    `?φ` and trailing frame `?R` inside `sep_perm` with zero `(P' := ...)` annotations. -/
public theorem test_mono_pre_eq_sep_perm_pins_pure_and_frame
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {post : BitVec 64 → SepProp}
    (a b c d : SepProp) (φ : Prop)
    (hcont : φ → Reaches onExit pc (a ∗ b ∗ c ∗ d) post) :
    Reaches onExit pc (a ∗ b ∗ ⌜φ⌝ ∗ c ∗ d) post := by
  refine Reaches.mono_pre (Entails.of_eq (by sep_perm)) (Reaches.pure_left fun hφ => ?_)
  exact Reaches.mono_pre (by sep_perm) (hcont hφ)

/-- Verify direct `Reaches.mono_pre (by sep_perm) (Reaches.pure_left ...)` (`Entails` form) pins
    both `?φ` and trailing frame `?R` inside `sep_perm` with zero `(P' := ...)` annotations. -/
public theorem test_mono_pre_entails_sep_perm_pins_pure_and_frame
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {post : BitVec 64 → SepProp}
    (a b c d : SepProp) (φ : Prop)
    (hcont : φ → Reaches onExit pc (a ∗ b ∗ c ∗ d) post) :
    Reaches onExit pc (a ∗ b ∗ ⌜φ⌝ ∗ c ∗ d) post := by
  refine Reaches.mono_pre (by sep_perm) (Reaches.pure_left fun hφ => ?_)
  exact Reaches.mono_pre (by sep_perm) (hcont hφ)

/-- Structural `MetaM` check: `proveSepPermEqOps` and `proveSepPermEntailsOps` emit proof terms
    whose inferred type is syntactically `lhs = rhs` / `lhs ⊢ rhs` (not `SepIdxTree.eval ...`). -/
private meta def checkSepPermSyntacticTypes : MetaM Unit := do
  withLocalDeclD `a (mkConst ``SepProp) fun a =>
  withLocalDeclD `b (mkConst ``SepProp) fun b =>
  withLocalDeclD `c (mkConst ``SepProp) fun c => do
    let lhs := mkApp2 (mkConst ``AtomSep.sepConj) a (mkApp2 (mkConst ``AtomSep.sepConj) b c)
    let rhs := mkApp2 (mkConst ``AtomSep.sepConj) c (mkApp2 (mkConst ``AtomSep.sepConj) a b)
    let expectedEq ← mkEq lhs rhs
    let some ops ← detectSepOpsForGoal? expectedEq
      | throwError "checkSepPermSyntacticTypes: SepProp SepOps not registered"
    let some prfEq ← SepTacImpl.proveSepPermEqOps lhs rhs ops
      | throwError "proveSepPermEqOps returned none"
    let tyEq ← inferType prfEq
    if tyEq != expectedEq then
      throwError "proveSepPermEqOps type is not syntactic lhs = rhs:\n  got:      {tyEq}\n  expected: {expectedEq}"
    let some prfEnt ← SepTacImpl.proveSepPermEntailsOps lhs rhs ops
      | throwError "proveSepPermEntailsOps returned none"
    let tyEnt ← inferType prfEnt
    let expectedEnt := mkApp2 (mkConst ``AtomSep.Entails) lhs rhs
    if tyEnt != expectedEnt then
      throwError "proveSepPermEntailsOps type is not syntactic lhs ⊢ rhs:\n  got:      {tyEnt}\n  expected: {expectedEnt}"

run_meta checkSepPermSyntacticTypes

/-! ## 3. Clean Axiom Audit -/

/-- info: 'AtomSep.Testing.IpmCompatRegression.test_v5_ipm_do_auto_names_7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms test_v5_ipm_do_auto_names_7

/-- info: 'AtomSep.Testing.IpmCompatRegression.test_v5_ipm_do_auto_names_8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms test_v5_ipm_do_auto_names_8

/-- info: 'AtomSep.Testing.IpmCompatRegression.test_ipm_enter_exit_positional_16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms test_ipm_enter_exit_positional_16

/-- info: 'AtomSep.Testing.IpmCompatRegression.test_pull_pure_macro_mvar_pinning' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms test_pull_pure_macro_mvar_pinning

/-- info: 'AtomSep.Testing.IpmCompatRegression.test_mono_pre_eq_sep_perm_pins_pure_and_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms test_mono_pre_eq_sep_perm_pins_pure_and_frame

/-- info: 'AtomSep.Testing.IpmCompatRegression.test_mono_pre_entails_sep_perm_pins_pure_and_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms test_mono_pre_entails_sep_perm_pins_pure_and_frame

end AtomSep.Testing.IpmCompatRegression
