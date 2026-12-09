/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Tactics.SuppCasesDefs
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import VCVio.OracleComp.Constructions.SampleableType.Basic
public import VCVio.OracleComp.Support
public meta import Lean.Elab.Tactic.RCases
public meta import Lean.Elab.Tactic.Simp

/-!
# Inverting a Support Membership (`supp_cases`)

Adapted from `cslib-frontier` (`CslibFrontier.Tactic.SuppCases`) for both Mathlib `PMF` and
VCVio / PolyFun `OracleComp` / `ProbComp` (`MonadAttach.support`).

Given a hypothesis `h : x ∈ p.support` (for `p : PMF α`) or `h : x ∈ support m` (for an
`ExactMonadAttach` monad such as `OracleComp spec` / `ProbComp`), `supp_cases h` rewrites `h` with
the `supp_norm` simp set into existentials over intermediate values and equations for returned
values, then destructures it (completely, or via an explicit `rcases` pattern `with pat`).

## Main definitions

* `supp_cases h`, `supp_cases h [extra] with pat`: normalize and invert support membership.
* `supp_norm`: simp set covering `PMF` and VCVio `OracleComp` / `ProbComp` supports across
  `bind`, `map`, `pure`, `ite`, `dite`, queries, and `$ᵗ` uniform draws.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Tactics.SuppCases

open OracleComp OracleSpec

/-- A value is in the support of a conditional `PMF` iff it is in the support of the selected
branch. -/
theorem pmf_mem_support_ite_iff {α : Type*} (c : Prop) [Decidable c] (p q : PMF α) (x : α) :
    x ∈ (if c then p else q).support ↔ c ∧ x ∈ p.support ∨ ¬c ∧ x ∈ q.support := by
  by_cases hc : c <;> simp [hc]

/-- Support membership in a dependent conditional `PMF` retains the branch condition proof. -/
theorem pmf_mem_support_dite_iff {α : Type*} (c : Prop) [Decidable c]
    (p : c → PMF α) (q : ¬c → PMF α) (x : α) :
    x ∈ (if h : c then p h else q h).support ↔
      (∃ h, x ∈ (p h).support) ∨ ∃ h, x ∈ (q h).support := by
  rw [apply_dite (fun r : PMF α => x ∈ r.support), dite_prop_iff_or]

/-- Monad `Bind.bind` on `PMF` equals `PMF.bind`. -/
theorem pmf_monad_bind_eq_bind.{u} {α β : Type u} (p : PMF α) (f : α → PMF β) :
    (p >>= f) = p.bind f := rfl

/-- Monad `Pure.pure` on `PMF` equals `PMF.pure`. -/
theorem pmf_monad_pure_eq_pure {α : Type*} (a : α) :
    (pure a : PMF α) = PMF.pure a := rfl

/-- A value is in `MonadAttach.support` of a conditional computation iff it is in the selected
branch's support. -/
theorem monad_mem_support_ite_iff {m : Type _ → Type _} [MonadAttach m] {α : Type _}
    (c : Prop) [Decidable c] (p q : m α) (x : α) :
    x ∈ MonadAttach.support (if c then p else q) ↔
      c ∧ x ∈ MonadAttach.support p ∨ ¬c ∧ x ∈ MonadAttach.support q := by
  by_cases hc : c <;> simp [hc]

/-- Support membership in a dependent conditional computation retains the branch proof. -/
theorem monad_mem_support_dite_iff {m : Type _ → Type _} [MonadAttach m] {α : Type _}
    (c : Prop) [Decidable c] (p : c → m α) (q : ¬c → m α) (x : α) :
    x ∈ MonadAttach.support (if h : c then p h else q h) ↔
      (∃ h, x ∈ MonadAttach.support (p h)) ∨ ∃ h, x ∈ MonadAttach.support (q h) := by
  rw [apply_dite (fun r : m α => x ∈ MonadAttach.support r), dite_prop_iff_or]

/-- Support membership in a mapped `ExactMonadAttach` computation in existential form. -/
theorem monad_mem_support_map_iff {m : Type _ → Type _} [Monad m] [LawfulMonad m]
    [MonadAttach m] [ExactMonadAttach m] {α β : Type _} (f : α → β) (mx : m α) (y : β) :
    y ∈ MonadAttach.support (f <$> mx) ↔ ∃ a, a ∈ MonadAttach.support mx ∧ f a = y := by
  rw [support_map, Set.mem_image]

/-- Support membership in a `StateT.run` bind unfolds cleanly for stateful oracle steps. -/
theorem stateT_run_bind.{u, v} {σ : Type u} {m : Type u → Type v} [Monad m] {α β : Type u}
    (mx : StateT σ m α) (f : α → StateT σ m β) (s : σ) :
    (mx >>= f).run s = (mx.run s >>= fun p => (f p.1).run p.2) := rfl

/-- Support membership in `StateT.run` of `pure`. -/
theorem stateT_run_pure.{u, v} {σ : Type u} {m : Type u → Type v} [Monad m] {α : Type u}
    (a : α) (s : σ) :
    (pure a : StateT σ m α).run s = pure (a, s) := rfl

/-- Support membership in `StateT.run'` of a `StateT` computation. -/
theorem stateT_run'_eq_map.{u, v} {σ : Type u} {m : Type u → Type v} [Monad m] [LawfulMonad m]
    {α : Type u} (mx : StateT σ m α) (s : σ) :
    mx.run' s = Prod.fst <$> mx.run s := by
  simp only [StateT.run', StateT.run, map_eq_bind_pure_comp, Function.comp_def]

attribute [supp_norm]
  -- Mathlib `PMF`
  pmf_monad_bind_eq_bind pmf_monad_pure_eq_pure PMF.monad_map_eq_map
  PMF.mem_support_bind_iff PMF.mem_support_map_iff PMF.mem_support_pure_iff
  pmf_mem_support_ite_iff pmf_mem_support_dite_iff
  -- VCVio / PolyFun `OracleComp` / `ProbComp` (`MonadAttach.support`)
  mem_support_bind_iff monad_mem_support_map_iff mem_support_pure_iff
  monad_mem_support_ite_iff monad_mem_support_dite_iff
  OracleComp.support_query OracleComp.mem_support_liftM_iff
  support_uniformSample
  stateT_run_bind stateT_run_pure stateT_run'_eq_map
  -- Result shape & boolean simplification
  Set.mem_singleton_iff Set.mem_univ true_and and_true exists_eq_left Prod.mk.injEq
  ite_true ite_false dite_true dite_false not_true_eq_false not_false_eq_true
  false_and false_or or_false

open Lean Meta Elab Tactic Parser.Tactic

private meta def isSupport (e : Expr) : Bool :=
  let f := e.cleanupAnnotations.headBeta.getAppFn
  f.isConstOf ``PMF.support || f.isConstOf ``MonadAttach.support

private meta def isSupportMembership (e : Expr) : Bool :=
  match_expr e.cleanupAnnotations with
  | Membership.mem _ _ _ s _ => isSupport s
  | _ => false

private meta partial def destruct (g : MVarId) : List Name → MetaM (List MVarId)
  | [] => return [g]
  | n :: todo => g.withContext do
    let some d := (← getLCtx).findFromUserName? n | destruct g todo
    let type := (← instantiateMVars d.type).cleanupAnnotations
    let fresh (base : Name) : MetaM Name := mkFreshUserName base
    match_expr type with
    | False =>
      g.assign (← mkFalseElim (← g.getType) d.toExpr)
      return []
    | True => destruct (← g.clear d.fvarId) todo
    | Exists _ body =>
      let w ← fresh (if let .lam bn .. := body then bn else `w)
      let h ← fresh `h
      let #[s] ← g.cases d.fvarId #[{ varNames := [w, h] }] | throwError "supp_cases: \
        unexpected cases result"
      destruct s.mvarId (h :: todo)
    | And _ _ =>
      let l ← fresh `h
      let r ← fresh `h
      let #[s] ← g.cases d.fvarId #[{ varNames := [l, r] }] | throwError "supp_cases: \
        unexpected cases result"
      destruct s.mvarId (l :: r :: todo)
    | Or _ _ =>
      let l ← fresh `h
      let r ← fresh `h
      let #[sl, sr] ← g.cases d.fvarId #[{ varNames := [l] }, { varNames := [r] }]
        | throwError "supp_cases: unexpected cases result"
      return (← destruct sl.mvarId (l :: todo)) ++ (← destruct sr.mvarId (r :: todo))
    | Eq _ lhs rhs =>
      if lhs.isFVar || rhs.isFVar then
        if let some g' ← observing? (subst g d.fvarId) then
          return ← destruct g' todo
      else if let some gs ← observing? (g.cases d.fvarId) then
        return ← gs.toList.flatMapM fun s => do
          let extra ← s.mvarId.withContext do
            let lctx ← getLCtx
            return s.fields.toList.filterMap fun f =>
              if f.isFVar then (lctx.find? f.fvarId!).map (·.userName) else none
          destruct s.mvarId (extra ++ todo)
      else if let some res ← observing? (Lean.Meta.injection g d.fvarId) then
        match res with
        | .solved => return []
        | .subgoal g' eqIds _ =>
          let extra ← g'.withContext do
            let lctx ← getLCtx
            return eqIds.toList.filterMap fun fvarId =>
              (lctx.find? fvarId).map (·.userName)
          return ← destruct g' (extra ++ todo)
      destruct g todo
    | _ => destruct g todo

/-- `supp_cases h` inverts a hypothesis `h : x ∈ p.support` (`PMF`) or `h : x ∈ support m`
(`OracleComp` / `ProbComp` / `ExactMonadAttach`) built from `bind`, `map`, `pure`, `if`/`dite`,
`StateT.run`, queries, and `$ᵗ` uniform draws.

* `supp_cases h`: rewrites `h` with `supp_norm` and completely destructures existentials,
  conjunctions, disjunctions, and local-variable equalities.
* `supp_cases h with pat`: rewrites `h` with `supp_norm` and applies `rcases h with pat`.
* `supp_cases h [foo_def, hc]`: includes extra simp lemmas when rewriting `h`. -/
syntax (name := suppCases) "supp_cases " ident
  (" [" (simpStar <|> simpErase <|> simpLemma),* "]")? (" with " rcasesPatLo)? : tactic

private meta def runSuppCases (h : Ident) (runSimp : TacticM Unit)
    (pat? : Option (TSyntax ``rcasesPatLo)) : TacticM Unit := focus <| withMainContext do
  let some d := (← getLCtx).findFromUserName? h.getId
    | throwError "supp_cases: unknown hypothesis `{h.getId}`"
  let type ← instantiateMVars d.type
  unless isSupportMembership type do
    throwError "supp_cases: `{h.getId}` does not state a membership in the support of a \
      `PMF` or `MonadAttach` computation:{indentExpr type}"
  try
    runSimp
  catch ex =>
    throwError "supp_cases: the simp set `supp_norm` does not apply to `{h.getId}`. If the \
      computation is a definition or a local `let`, unfold it with \
      `supp_cases {h.getId} [foo]`.{indentExpr type}\n{ex.toMessageData}"
  if (← getUnsolvedGoals).isEmpty then return
  match pat? with
  | some pat => evalTactic (← `(tactic| rcases $h:ident with $pat))
  | none => liftMetaTactic fun g => destruct g [h.getId]

@[inherit_doc suppCases]
elab_rules : tactic
  | `(tactic| supp_cases $h:ident) =>
    let normSet := mkIdent `supp_norm
    runSuppCases h (do evalTactic (← `(tactic| simp only [$normSet:ident] at $h:ident))) none
  | `(tactic| supp_cases $h:ident [$args,*]) =>
    let normSet := mkIdent `supp_norm
    runSuppCases h (do evalTactic (← `(tactic| simp only [$normSet:ident, $args,*] at $h:ident))) none
  | `(tactic| supp_cases $h:ident with $pat) =>
    let normSet := mkIdent `supp_norm
    runSuppCases h (do evalTactic (← `(tactic| simp only [$normSet:ident] at $h:ident))) (some pat)
  | `(tactic| supp_cases $h:ident [$args,*] with $pat) =>
    let normSet := mkIdent `supp_norm
    runSuppCases h (do evalTactic (← `(tactic| simp only [$normSet:ident, $args,*] at $h:ident))) (some pat)

end Computational.Proofs.Tactics.SuppCases
