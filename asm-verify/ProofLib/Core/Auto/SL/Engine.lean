/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.IPM.Dsl
public import ProofLib.Core.Auto.SL.Rules
public import ProofLib.Core.Auto.SL.Hints
public import ProofLib.Core.Auto.SL.MemAbduct
public import ProofLib.Core.Auto.Solvers.AutoPure
public meta import Lean
public meta import ProofLib.Core.IPM.Engine
public meta import ProofLib.Core.IPM.CoreOps
public meta import ProofLib.Core.Auto.SL.Hints
public meta import ProofLib.Core.Auto.SL.MemAbduct
public meta import ProofLib.Core.Auto.Solvers.AutoPure

/-!
# Diaframe-Style Goal-Directed Bi-Abduction Engine (`ProofLib.Core.Auto.SL.Engine`)

- **Layer / Role**: Untrusted ISA-agnostic separation-logic automation (`ProofLibCoreAuto`, zero
  extra axioms).
- **Purpose**: Runs a prioritized, multi-pass bi-abduction loop directly on
  `EnvsEntails Δp Δs (|==>? Q)` (stopping cleanly at any `SlCont K` boundary marker, keeping
  partial spatial progress inside IPM with zero all-or-nothing rollback):
  - **Pass 0**: structural normalization (`|==>`, `∗` assoc, `emp`, `∃ₛ` → fresh MVars, decidable
    `ite`/`dite`, `⌜φ⌝` → split `And`, pin bare `?m = e` equalities immediately, defer the rest).
  - **Pass 1**: rigid exact / reducible-`isDefEq` match against `Δp` and `Δs`.
  - **Pass 2**: rigid memory bi-abduction (`MemAbduct`: affine match, carve, reclaim, coalesce)
    and same-head argument-congruence matching (via `auto_pure_fast`).
  - **Pass 3**: MVar-bearing spatial matching (address-keyed memory first, then unique-candidate
    unification, then optional first-match).
  - **Pass 4**: non-consuming persistent extraction (`@[sl_pers]`).
  - **Pass 5**: speculative magic-wand restoration from `Δs` (`∀ₛ xs, A₁ -∗ ... -∗ B`).
  - **Pass 6**: RHS backward packing (`@[sl_merge]` and `@[sl_unfold]` / `@[sl_unfold_rhs]`).
  - **Pass 7**: speculative on-demand LHS opening (`@[sl_split]` and `@[sl_unfold]` /
    `@[sl_unfold_lhs]`, prioritizing leaves sharing an `FVar` with the unmatched target, and
    committing only when the target is satisfied).
  - **Pass 8**: deferred pure-obligation discharge (`auto_pure`), `∨ₛ` / `∃ₛ b : Bool` bounded
    backtracking, and optional trailing `∀ₛ` / `-∗` introduction.
- **Tactics**: `sl_unpack`, `sl_frame`, `sl_auto`, `sl_auto!`, `sl_apply`, `sl_have`, `sl_pack`.
-/

set_option autoImplicit false

public meta section

namespace ProofLib.Core.Auto.SL

open Lean Meta Elab Tactic
open AtomSep AtomSep.IPM AtomSep.IPM.Engine AtomSep.IPM.CoreOps

/-- Configuration for `slAbductCore`. -/
structure SlConfig where
  /-- Enter `|==>` automatically via `ElimBupd` when the goal supports it. -/
  allowBupd : Bool := true
  /-- Peel RHS `∃ₛ` into fresh metavariables. -/
  peelExists : Bool := true
  /-- Allow `auto_pure` with external SAT/SMT on final deferred pure goals. -/
  useSmt : Bool := false
  /-- Use `AutoPureConfig.fast` instead of `AutoPureConfig.deferred` on final deferred pure goals
      (for speculative callers such as store-via-abduction). -/
  fastPure : Bool := false
  /-- Maximum depth of RHS `@[sl_unfold]` / `@[sl_merge]` expansion. -/
  maxRhsDepth : Nat := 4
  /-- Maximum depth of speculative LHS `@[sl_unfold]` / `@[sl_split]` opening. -/
  maxLhsDepth : Nat := 3
  /-- Allow speculative `∨ₛ` and `if ?b then ... else ...` (`?b : Bool`) backtracking. -/
  allowBacktrack : Bool := true
  /-- Automatically introduce trailing `∀ₛ` and `-∗` when no `SlCont` is present. -/
  introWands : Bool := true
  /-- Allow non-unique MVar-bearing spatial match as a last resort. -/
  allowFirstMVarMatch : Bool := false
  /-- Maximum outer loop iterations. -/
  maxSteps : Nat := 128
  /-- Inline extra predicate names to unfold on demand. -/
  extraUnfolds : Array Name := #[]
  /-- Inline extra entailment lemmas (`P ⊢ Q` or `P ⊢ |==> Q`). -/
  extraLemmas : Array Expr := #[]
  deriving Inhabited

/-- Result of running `slAbductCore` on a single `EnvsEntails` goal. -/
structure SlResult where
  /-- Remaining `EnvsEntails` goal (if not closed; e.g. `SlCont K` or unframed residual). -/
  ipmGoal? : Option MVarId := none
  /-- Unresolved pure `Prop` obligations (with `And` split and MVars instantiated). -/
  pureGoals : List MVarId := []
  /-- Unassigned non-`Prop` existential witness MVars (if any remain). -/
  witnessGoals : List MVarId := []

/-! ## 1. Context Unpacking (`sl_unpack`) -/

/-- Unfold a predicate definition once and reduce any exposed `let`s, reducible heads, and
    constructor-applied `match` expressions (e.g. `WidgetVal p .none ↦ ptsToUninit p 16`). -/
def unfoldPred? (e : Expr) : MetaM (Option Expr) := do
  let some e1 ← unfoldDefinition? e | return none
  let mut cur := stripHeadLets (← whnfR e1)
  for _ in [:6] do
    match ← reduceMatcher? cur with
    | .reduced r => cur := stripHeadLets (← whnfR r)
    | _ => break
  return some cur

/-- Check if `φ` is a syntactically reflexive equality `a = a`. -/
private def isTrivialReflEq (φ : Expr) : Bool :=
  match φ.consumeMData.eq? with
  | some (_, l, r) => l.consumeMData == r.consumeMData
  | none => false

/-- Deterministically unpack `Δs` in `g : EnvsEntails Δp Δs Q`:
    drops `emp`, flattens `∗`, moves `⌜φ⌝` and `∃ₛ` into `LCtx` (closing immediately on `False`),
    moves `□ P` into `Δp`, and eliminates `|==> P` when `Q` absorbs `|==>`.
    Returns `none` if the goal closed, or `some g'`. -/
partial def unpackIpmCtxCore (g0 : MVarId) (allowBupdElim : Bool := true)
    (fuel : Nat := 160) : MetaM (Option MVarId) := do
  if ← g0.isAssigned then return none
  if fuel == 0 then return some g0
  let g ← canonIpmGoal g0
  g.withContext do
    let some (ctx, Δp, Δs, Q0) ← parseEnvsEntailsCtx? (← g.getType)
      | return some g
    let Q ← instantiateMVars Q0
    let leaves ← envLeaves Δs
    for (nm, rawP) in leaves do
      let p0 ← instantiateMVars rawP
      let p := stripHeadLets p0
      -- 0. Self-naming wrapper `"h" ∷ P`: honor embedded tag and peel `named` (`rfl` erasure).
      if let some (tag?, body0) := isNamed? p then
        let some (_, rem, hpull) ← pullEnvNameCtx? ctx Δs nm | continue
        let body := stripHeadLets body0
        let rawTag := tag?.getD nm
        match parseNamedTag rawTag none with
        | .drop =>
          let prf := ctx.mkApp ``EnvsEntails.elim_spatial_clear #[Δp, Δs, rem, rawP, Q, hpull]
          if let some (some g') ← applyExactOrOne? g prf false then
            return ← unpackIpmCtxCore g' allowBupdElim (fuel - 1)
        | .pure nmStr =>
          if let some φ := ctx.isPure? body then
            let prf := ctx.mkApp ``EnvsEntails.elim_spatial_pure #[Δp, Δs, rem, φ, Q, hpull]
            if let some (some g') ← applyExactOrOne? g prf false then
              let φC := (← instantiateMVars φ).consumeMData
              let hName := if nmStr.isEmpty || nmStr == "_" then `h else Name.mkSimple nmStr
              let (fv, g1) ← g'.intro hName
              if φC.isConstOf ``False then
                let g1Ty ← g1.getType
                g1.assign (mkApp2 (mkConst ``False.elim [Level.zero]) g1Ty (mkFVar fv))
                return none
              return ← unpackIpmCtxCore g1 allowBupdElim (fuel - 1)
          else
            throwError "sl_unpack: `%{nmStr}` expects `⌜φ⌝`, got `{body}`"
        | .pers nmStr =>
          let target ← freshName Δp rem (if nmStr.isEmpty || nmStr == "_" then nm else nmStr)
          if let some inner := ctx.isPers? body then
            let prf := ctx.mkApp ``EnvsEntails.elim_spatial_box
              #[mkStrLit target, Δp, Δs, rem, inner, Q, hpull]
            if let some (some g') ← applyExactOrOne? g prf false then
              return ← unpackIpmCtxCore g' allowBupdElim (fuel - 1)
          else if let some inst ← trySynthPersistentCtx? ctx body then
            let prf := ctx.mkApp ``EnvsEntails.elim_spatial_persistentG
              #[mkStrLit target, Δp, Δs, rem, body, Q, inst, hpull]
            if let some (some g') ← applyExactOrOne? g prf false then
              return ← unpackIpmCtxCore g' allowBupdElim (fuel - 1)
          else
            throwError "sl_unpack: `#{nmStr}` expects `□ _` or `SepPersistent`, got `{body}`"
        | .spatial nmStr =>
          let target ← freshName Δp rem (if nmStr.isEmpty || nmStr == "_" then nm else nmStr)
          let prf := ctx.mkApp ``EnvsEntails.elim_spatial_entails
            #[mkStrLit target, Δp, Δs, rem, rawP, body, Q, hpull, ctx.mkEntailsRefl body]
          if let some (some g') ← applyExactOrOne? g prf false then
            return ← unpackIpmCtxCore g' allowBupdElim (fuel - 1)
        | .auto nmStr =>
          if let some φ := ctx.isPure? body then
            let prf := ctx.mkApp ``EnvsEntails.elim_spatial_pure #[Δp, Δs, rem, φ, Q, hpull]
            if let some (some g') ← applyExactOrOne? g prf false then
              let φC := (← instantiateMVars φ).consumeMData
              let hName := if nmStr.isEmpty || nmStr == "_" then `h else Name.mkSimple nmStr
              let (fv, g1) ← g'.intro hName
              if φC.isConstOf ``False then
                let g1Ty ← g1.getType
                g1.assign (mkApp2 (mkConst ``False.elim [Level.zero]) g1Ty (mkFVar fv))
                return none
              return ← unpackIpmCtxCore g1 allowBupdElim (fuel - 1)
          else if let some inner := ctx.isPers? body then
            let target ← freshName Δp rem (if nmStr.isEmpty || nmStr == "_" then nm else nmStr)
            let prf := ctx.mkApp ``EnvsEntails.elim_spatial_box
              #[mkStrLit target, Δp, Δs, rem, inner, Q, hpull]
            if let some (some g') ← applyExactOrOne? g prf false then
              return ← unpackIpmCtxCore g' allowBupdElim (fuel - 1)
          else if let some inst ← trySynthPersistentCtx? ctx body then
            let target ← freshName Δp rem (if nmStr.isEmpty || nmStr == "_" then nm else nmStr)
            let prf := ctx.mkApp ``EnvsEntails.elim_spatial_persistentG
              #[mkStrLit target, Δp, Δs, rem, body, Q, inst, hpull]
            if let some (some g') ← applyExactOrOne? g prf false then
              return ← unpackIpmCtxCore g' allowBupdElim (fuel - 1)
          else
            let target ← freshName Δp rem (if nmStr.isEmpty || nmStr == "_" then nm else nmStr)
            let prf := ctx.mkApp ``EnvsEntails.elim_spatial_entails
              #[mkStrLit target, Δp, Δs, rem, rawP, body, Q, hpull, ctx.mkEntailsRefl body]
            if let some (some g') ← applyExactOrOne? g prf false then
              return ← unpackIpmCtxCore g' allowBupdElim (fuel - 1)
      -- 1. `emp`
      if ctx.isEmp p then
        let some (_, rem, hpull) ← pullEnvNameCtx? ctx Δs nm | continue
        let prf := ctx.mkApp ``EnvsEntails.elim_spatial_emp #[Δp, Δs, rem, Q, hpull]
        if let some (some g') ← applyExactOrOne? g prf false then
          return ← unpackIpmCtxCore g' allowBupdElim (fuel - 1)
      -- 2. `P1 ∗ P2`
      if let some (p1, p2) := ctx.isSepConj? p then
        let some (_, rem, hpull) ← pullEnvNameCtx? ctx Δs nm | continue
        let n1 ← freshName Δp rem nm
        let rem1 := ctx.mkEnvNode rem (ctx.mkEnvLeaf (mkStrLit n1) p1)
        let n2 ← freshName Δp rem1 nm
        let prf := ctx.mkApp ``EnvsEntails.elim_spatial_sepConj
          #[mkStrLit n1, mkStrLit n2, Δp, Δs, rem, p1, p2, Q, hpull]
        if let some (some g') ← applyExactOrOne? g prf false then
          return ← unpackIpmCtxCore g' allowBupdElim (fuel - 1)
      -- 3. `⌜φ⌝`
      if let some φ := ctx.isPure? p then
        let some (_, rem, hpull) ← pullEnvNameCtx? ctx Δs nm | continue
        let prf := ctx.mkApp ``EnvsEntails.elim_spatial_pure #[Δp, Δs, rem, φ, Q, hpull]
        if let some (some g') ← applyExactOrOne? g prf false then
          let φC := (← instantiateMVars φ).consumeMData
          let hName := if nm.startsWith "H" || nm == "hpost" then `h else Name.mkSimple nm
          let (fv, g1) ← g'.intro hName
          if φC.isConstOf ``False then
            let g1Ty ← g1.getType
            g1.assign (mkApp2 (mkConst ``False.elim [Level.zero]) g1Ty (mkFVar fv))
            return none
          let g2 ← if φC.isConstOf ``True || isTrivialReflEq φC then g1.tryClear fv else pure g1
          return ← unpackIpmCtxCore g2 allowBupdElim (fuel - 1)
      -- 4. `∃ₛ x, Φ x`
      if let some (u, α, Φ) := ctx.isSepExists? p then
        let some (_, rem, hpull) ← pullEnvNameCtx? ctx Δs nm | continue
        let (ex, hexElim, hexL) := ctx.mkSepExistsElimArgs u α
        let prf := ctx.mkApp ``EnvsEntails.elim_spatial_existsG
          #[α, ex, hexElim, hexL, mkStrLit nm, Δp, Δs, rem, Φ, Q, hpull] [u]
        if let some (some g') ← applyExactOrOne? g prf false then
          let bName := match Φ.consumeMData with
            | .lam bn _ _ _ => if bn.isAnonymous || bn.hasMacroScopes then `x else bn
            | _ => `x
          let (_, g1) ← g'.intro bName
          return ← unpackIpmCtxCore g1 allowBupdElim (fuel - 1)
      -- 5. `□ P`
      if let some inner := ctx.isPers? p then
        let some (_, rem, hpull) ← pullEnvNameCtx? ctx Δs nm | continue
        let pNm ← freshName Δp rem nm
        let prf := ctx.mkApp ``EnvsEntails.elim_spatial_box
          #[mkStrLit pNm, Δp, Δs, rem, inner, Q, hpull]
        if let some (some g') ← applyExactOrOne? g prf false then
          return ← unpackIpmCtxCore g' allowBupdElim (fuel - 1)
      -- 6. `|==> P`
      if allowBupdElim then
        if let some inner := ctx.isBupd? p then
          let some (_, rem, hpull) ← pullEnvNameCtx? ctx Δs nm | continue
          if let some qIn ← isBupdR? ctx Q then
            let he := ctx.mkEntailsRefl p
            let prf := ctx.mkApp ``replace_spatial_bupd
              #[mkStrLit nm, Δp, Δs, rem, p, inner, qIn, hpull, he]
            if let some (some g') ← applyExactOrOne? g prf false then
              return ← unpackIpmCtxCore g' allowBupdElim (fuel - 1)
          else if let some eb ← trySynthElimBupdFull? ctx Q then
            let st ← saveState
            try
              let prf ← mkAppOptM ``EnvsEntails.elim_spatial_bupd
                #[some ctx.propTy, some ctx.inst, some (mkStrLit nm), some Δp, some Δs, some rem,
                  some inner, some Q, some eb, some hpull]
              if let some (some g') ← applyExactOrOne? g prf false then
                return ← unpackIpmCtxCore g' allowBupdElim (fuel - 1)
              restoreState st
            catch _ => restoreState st
      -- 6b. Trivially decided `ite` / `dite` leaf in `Δs` (assumption / negation / ground `decide +kernel`).
      let isIte := p.isAppOfArity ``ite 5
      let isDIte := p.isAppOfArity ``dite 5
      if isIte || isDIte then
        let cond := (← instantiateMVars (p.getArg! 1)).consumeMData
        if !cond.hasExprMVar then
          let dec? : Option (Bool × Expr) ← do
            let mT ← mkFreshExprSyntheticOpaqueMVar cond
            if ← tryFastAssumption mT.mvarId! then
              pure (some (true, ← instantiateMVars mT))
            else
              let nc := mkApp (mkConst ``Not) cond
              let mF ← mkFreshExprSyntheticOpaqueMVar nc
              if ← tryFastAssumption mF.mvarId! then
                pure (some (false, ← instantiateMVars mF))
              else if !cond.hasFVar then
                if ← tryCloseWithTactic mT.mvarId! 2000 (evalTactic (← `(tactic| decide +kernel))) then
                  pure (some (true, ← instantiateMVars mT))
                else if ← tryCloseWithTactic mF.mvarId! 2000 (evalTactic (← `(tactic| decide +kernel))) then
                  pure (some (false, ← instantiateMVars mF))
                else pure none
              else pure none
          if let some (isT, hc) := dec? then
            let some (_, rem, hpull) ← pullEnvNameCtx? ctx Δs nm | continue
            let p' :=
              if isIte then (if isT then p.getArg! 3 else p.getArg! 4)
              else (if isT then Expr.beta (p.getArg! 3) #[hc] else Expr.beta (p.getArg! 4) #[hc])
            let eqLem :=
              if isIte then (if isT then ``_root_.ite_eq_left else ``_root_.ite_eq_right)
              else (if isT then ``_root_.dite_eq_left else ``_root_.dite_eq_right)
            let eqPf ← mkAppOptM eqLem
              #[some cond, some (p.getArg! 2), some hc, some (p.getArg! 0), some (p.getArg! 3), some (p.getArg! 4)]
            let prf := ctx.mkApp ``EnvsEntails.elim_spatial_entails
              #[mkStrLit nm, Δp, Δs, rem, rawP, p', Q, hpull, ctx.mkEntailsOfEq rawP p' eqPf]
            if let some (some g') ← applyExactOrOne? g prf false then
              return ← unpackIpmCtxCore g' allowBupdElim (fuel - 1)
      -- 6c. Constructor-applied `match` / `casesOn` leaf in `Δs` (e.g. `Option.casesOn (some x)`,
      -- `Except.casesOn (.ok r)` exposed after unfolding a `∗`-conjunction).
      if let some pHead := p.consumeMData.getAppFn.constName? then
        if (← isMatcher pHead) || pHead.isStr && pHead.getString! == "casesOn" then
          let red? : Option Expr ← do
            match ← reduceMatcher? p with
            | .reduced r => pure (some (stripHeadLets r))
            | _ =>
              if pHead.isStr && pHead.getString! == "casesOn" then
                let r := stripHeadLets (← whnfR p)
                let rHead := r.consumeMData.getAppFn.constName?
                if r != p && rHead != some pHead &&
                   !(rHead.any fun n => n.isStr && n.getString! == "rec") then
                  pure (some r)
                else pure none
              else pure none
          if let some p' := red? then
            let some (_, rem, hpull) ← pullEnvNameCtx? ctx Δs nm | continue
            let prf := ctx.mkApp ``EnvsEntails.elim_spatial_entails
              #[mkStrLit nm, Δp, Δs, rem, rawP, p', Q, hpull, ctx.mkEntailsRefl p']
            if let some (some g') ← applyExactOrOne? g prf false then
              return ← unpackIpmCtxCore g' allowBupdElim (fuel - 1)
      -- 7. Strip `let` if `p != p0` and `p` exposed a connective (already handled above).
      if p != p0 then
        if ctx.isEmp p || (ctx.isSepConj? p).isSome || (ctx.isPure? p).isSome ||
           (ctx.isSepExists? p).isSome then
          let some (_, rem, hpull) ← pullEnvNameCtx? ctx Δs nm | continue
          let prf := ctx.mkApp ``EnvsEntails.elim_spatial_entails
            #[mkStrLit nm, Δp, Δs, rem, rawP, p, Q, hpull, ctx.mkEntailsRefl p]
          if let some (some g') ← applyExactOrOne? g prf false then
            return ← unpackIpmCtxCore g' allowBupdElim (fuel - 1)
    return some g

/-! ## 2. Goal Conjunct Indexing & Pulling -/

/-- Collect leaves of a `∗`-tree in left-to-right order (never descending into `SlCont`). -/
partial def collectGoalConjuncts (ctx : IpmCtx) (q : Expr) : Array Expr :=
  let qC := stripHeadLets q
  if (isSlCont? qC).isSome then #[qC]
  else match ctx.isSepConj? qC with
    | some (a, b) => collectGoalConjuncts ctx a ++ collectGoalConjuncts ctx b
    | none => #[qC]

/-- Pull the `idx`-th leaf of a `∗`-tree `q` to the front, preserving the relative order of all
    other leaves. Returns `(target, rest?, hEq)` where `hEq : q = target` (if `rest? = none`) or
    `hEq : q = target ∗ rest`. -/
private partial def pullConjAtAux (ctx : IpmCtx) (q : Expr) (idx : Nat) :
    MetaM (Option (Expr × Option Expr × Expr)) := do
  let qC := stripHeadLets q
  if (isSlCont? qC).isSome then
    if idx == 0 then return some (qC, none, ← mkEqRefl qC) else return none
  match ctx.isSepConj? qC with
  | none =>
    if idx == 0 then return some (qC, none, ← mkEqRefl qC) else return none
  | some (a, b) =>
    let nL := (collectGoalConjuncts ctx a).size
    if idx < nL then
      let some (t, rL?, hL) ← pullConjAtAux ctx a idx | return none
      match rL? with
      | none =>
        return some (t, some b, ctx.mkApp ``pull_conj_here_l #[a, b])
      | some rL =>
        let r := ctx.mkSepConj rL b
        return some (t, some r, ctx.mkApp ``pull_conj_in_l #[a, b, t, rL, hL])
    else
      let some (t, rR?, hR) ← pullConjAtAux ctx b (idx - nL) | return none
      match rR? with
      | none =>
        return some (t, some a, ctx.mkApp ``pull_conj_here_r #[a, b])
      | some rR =>
        let r := ctx.mkSepConj a rR
        return some (t, some r, ctx.mkApp ``pull_conj_in_r #[a, b, t, rR, hR])

/-- Parse `g : EnvsEntails Δp Δs Q` and return `(ctx, Δp, Δs, inBupd, qInner)`. -/
def parseSlGoal? (g : MVarId) : MetaM (Option (IpmCtx × Expr × Expr × Bool × Expr)) :=
  g.withContext do
    let some (ctx, Δp, Δs, Q0) ← parseEnvsEntailsCtx? (← instantiateMVars (← g.getType))
      | return none
    let Q := stripHeadLets (← instantiateMVars Q0)
    match ← isBupdR? ctx Q with
    | some qIn => return some (ctx, Δp, Δs, true, stripHeadLets qIn)
    | none => return some (ctx, Δp, Δs, false, Q)

/-- Rewrite `g`'s goal so the `idx`-th conjunct `target` is at the head (`target` or
    `target ∗ rest`). Returns `(g', target, rest?)`. -/
private def focusConjAt? (ctx : IpmCtx) (g : MVarId) (Δp Δs qIn : Expr) (inBupd : Bool)
    (idx : Nat) : MetaM (Option (MVarId × Expr × Option Expr)) := g.withContext do
  let some (t, rest?, hEq) ← pullConjAtAux ctx qIn idx | return none
  let qNew := match rest? with
    | none => t
    | some r => ctx.mkSepConj t r
  if qNew == qIn then return some (g, t, rest?)
  let lem := if inBupd then ``bupd_conseq_goal_eq else ``EnvsEntails.conseq_goal_eq
  let prf := ctx.mkApp lem #[Δp, Δs, qIn, qNew, hEq]
  let some (some g') ← applyExactOrOne? g prf false | return none
  return some (g', t, rest?)

/-- Replace the head target `t` (with optional `rest?`) by `t'` given `he : t' ⊢ t` (or
    `t' ⊢ |==> t` when `heBupd = true`). -/
private def replaceHeadTarget? (ctx : IpmCtx) (g : MVarId) (Δp Δs t t' : Expr)
    (rest? : Option Expr) (inBupd heBupd : Bool) (he : Expr) : MetaM (Option MVarId) := do
  if heBupd && !inBupd then return none
  let prf := match rest?, inBupd, heBupd with
    | none, false, false => ctx.mkApp ``EnvsEntails.conseq_goal #[Δp, Δs, t, t', he]
    | none, true, false => ctx.mkApp ``bupd_conseq_goal #[Δp, Δs, t, t', he]
    | none, true, true => ctx.mkApp ``bupd_conseq_goal_bupd #[Δp, Δs, t, t', he]
    | some q2, false, false => ctx.mkApp ``conseq_left #[Δp, Δs, t, t', q2, he]
    | some q2, true, false => ctx.mkApp ``bupd_conseq_left #[Δp, Δs, t, t', q2, he]
    | some q2, true, true => ctx.mkApp ``bupd_conseq_left_bupd #[Δp, Δs, t, t', q2, he]
    | _, false, true => unreachable!
  match ← applyExactOrOne? g prf false with
  | some (some g') => return some g'
  | _ => return none

/-! ## 3. Same-Head Argument Congruence & Persistent/Exact Matching -/

/-- Build a proof of `a = b` when `a` and `b` share the same head function and arity, matching
    each argument by reducible `isDefEq` or (for non-dependent, MVar-free arguments)
    `autoPureProve?`. -/
partial def tryCongrEq? (a b : Expr) (cfg : AutoPureConfig := .fast) (allowMVar : Bool := false) :
    MetaM (Option Expr) := do
  let a0 := (← instantiateMVars a).consumeMData
  let b0 := (← instantiateMVars b).consumeMData
  if a0 == b0 then return some (← mkEqRefl a0)
  if !allowMVar && (a0.hasExprMVar || b0.hasExprMVar) then return none
  let fa0 := a0.getAppFn.consumeMData
  let fb0 := b0.getAppFn.consumeMData
  -- Align raw `Expr.proj` (`u.5 x y`) against named projection functions (`Iface.field ... u x y`),
  -- and unfold reducible `abbrev` heads (e.g. a local `wpBlk` `abbrev` vs `wpBlockTerm`).
  let (a, b, fa, fb) ←
    if fa0 == fb0 then pure (a0, b0, fa0, fb0)
    else
      let aW := (← whnfR a0).consumeMData
      let bW := (← whnfR b0).consumeMData
      pure (aW, bW, aW.getAppFn.consumeMData, bW.getAppFn.consumeMData)
  if fa != fb then
    if !(fa.isProj && fb.isProj && (← try withTransparency .reducible (isDefEq fa fb) catch _ => pure false)) then
      return none
  let aa := a.getAppArgs
  let ab := b.getAppArgs
  if aa.size != ab.size || aa.isEmpty then return none
  let st ← saveState
  try
    let mut curFn := fa
    let mut curEq ← mkEqRefl fa
    let mut fnTy ← inferType fa
    let mut anyNonDefEq := false
    for i in [:aa.size] do
      let ai ← instantiateMVars aa[i]!
      let bi ← instantiateMVars ab[i]!
      fnTy ← whnf fnTy
      let .forallE _ _ body _ := fnTy | do restoreState st; return none
      let isDep := body.hasLooseBVar 0
      let stArg ← saveState
      let defEq ← try withTransparency .reducible (isDefEq ai bi) catch _ => pure false
      if defEq then
        curEq ← if !anyNonDefEq then mkEqRefl (mkApp curFn ai) else mkCongrFun curEq ai
        curFn := mkApp curFn ai
        fnTy := body.instantiate1 ai
      else
        restoreState stArg
        if isDep || ai.hasExprMVar || bi.hasExprMVar then
          restoreState st; return none
        let aiTy ← inferType ai
        let biTy ← inferType bi
        if !(← withTransparency .reducible (isDefEq aiTy biTy)) then
          restoreState st; return none
        -- Type-directed fast equality dispatch (avoids running `bv_nat`/`v5_bv_solve` on
        -- unrelated `BitVec 64` pointers or non-arithmetic `List`/struct arguments).
        let aiTyW := (← whnfR aiTy).consumeMData
        let hArg? : Option Expr ← do
          if aiTyW.isAppOfArity ``BitVec 1 && evalFastNat? (aiTyW.getArg! 0) == some 64 then
            proveBv64Eq? ai bi true 12000
          else if aiTyW.isConstOf ``Nat then
            proveNatProp? (← mkEq ai bi) 12000
          else if aiTyW.isAppOfArity ``List 1 &&
              (aiTyW.getArg! 0).consumeMData.isAppOfArity ``BitVec 1 &&
              evalFastNat? ((aiTyW.getArg! 0).consumeMData.getArg! 0) == some 8 then
            proveByteListEq? ai bi cfg.useSmt 15000
          else if aiTyW.isConstOf ``Int || aiTyW.isConstOf ``Bool ||
              aiTyW.isAppOfArity ``BitVec 1 || aiTyW.isAppOfArity ``Fin 1 ||
              aiTyW.isConstOf ``ByteArray || aiTyW.isConstOf ``UInt8 ||
              aiTyW.isConstOf ``UInt16 || aiTyW.isConstOf ``UInt32 || aiTyW.isConstOf ``UInt64 then
            autoPureProve? (← mkEq ai bi) cfg
          else
            let eqTy ← mkEq ai bi
            let mv ← mkFreshExprSyntheticOpaqueMVar eqTy
            if ← tryFastAssumption mv.mvarId! then
              pure (some (← instantiateMVars mv))
            else if (ai.consumeMData.isAppOfArity ``List.cons 3 && bi.consumeMData.isAppOfArity ``List.cons 3) ||
                (ai.consumeMData.isAppOfArity ``ProofLib.V4.Val.int 2 && bi.consumeMData.isAppOfArity ``ProofLib.V4.Val.int 2) then
              tryCongrEq? ai bi cfg allowMVar
            else
              pure none
        let some hArg := hArg? | do restoreState st; return none
        curEq ← if !anyNonDefEq then mkCongrArg curFn hArg else mkCongr curEq hArg
        anyNonDefEq := true
        curFn := mkApp curFn ai
        fnTy := body.instantiate1 ai
    if ← isDefEq (← inferType curEq) (← mkEq a0 b0) then
      return some curEq
    restoreState st
    return none
  catch _ =>
    restoreState st
    return none

/-- Try exact/reducible match (or `□ q1` against `Δp`) for a head `target`.
    When `requireUnique = true`, succeeds only if exactly one leaf in `Δp`/`Δs` matches. -/
private def tryExactAtom? (ctx : IpmCtx) (g : MVarId) (Δp Δs target : Expr)
    (rest? : Option Expr) (inBupd requireUnique : Bool) : MetaM (Option (Option MVarId)) :=
  g.withContext do
    -- Boxed target `□ q1`: match `q1` in `Δp`.
    if let some q1 := ctx.isPers? target then
      let pLeaves ← envLeaves Δp
      for (nm, leaf) in pLeaves do
        let st ← saveState
        if ← (try withTransparency .reducible (isDefEq leaf q1) catch _ => pure false) then
          if let some (_, rem, hpull) ← pullEnvNameCtx? ctx Δp nm then
            let r? ← match rest?, inBupd with
              | none, false =>
                applyExactOrOne? g (ctx.mkApp ``EnvsEntails.elim_pers_exact_box
                  #[Δp, rem, Δs, leaf, target, hpull, ctx.mkEntailsRefl (ctx.mkPers leaf)]) true
              | none, true =>
                applyExactOrOne? g (ctx.mkApp ``frame_pers_box_bupd_exact
                  #[Δp, rem, Δs, leaf, target, hpull, ctx.mkEntailsRefl (ctx.mkPers leaf)]) true
              | some q2, false =>
                applyExactOrOne? g (ctx.mkApp ``EnvsEntails.frame_pers_box_left
                  #[Δp, rem, Δs, leaf, q1, q2, hpull, ctx.mkEntailsRefl leaf]) false
              | some q2, true =>
                applyExactOrOne? g (ctx.mkApp ``frame_pers_box_bupd_left
                  #[Δp, rem, Δs, leaf, q1, q2, hpull, ctx.mkEntailsRefl leaf]) false
            if let some r := r? then return some r
        restoreState st
    let pLeaves ← envLeaves Δp
    let sLeaves ← envLeaves Δs
    let env ← getEnv
    let tgtHead := projAwareHeadName? env target
    let mut hits : Array (Bool × String × Expr) := #[]
    let checkLeaf (_isP : Bool) (_nm : String) (leaf : Expr) : MetaM Bool := do
      let lfHead := projAwareHeadName? env leaf
      if !target.hasExprMVar && tgtHead.isSome && lfHead.isSome && tgtHead != lfHead then
        return false
      if leaf == target then return true
      let st ← saveState
      let ok ← try withTransparency .reducible (isDefEq leaf target) catch _ => pure false
      restoreState st
      return ok
    for (nm, leaf) in pLeaves do
      if ← checkLeaf true nm leaf then
        hits := hits.push (true, nm, leaf)
        if !requireUnique then break
        if hits.size > 1 then return none
    if hits.isEmpty || requireUnique then
      for (nm, leaf) in sLeaves do
        if ← checkLeaf false nm leaf then
          hits := hits.push (false, nm, leaf)
          if !requireUnique then break
          if hits.size > 1 then return none
    if hits.isEmpty then return none
    if requireUnique && hits.size != 1 then return none
    let (isP, nm, leaf) := hits[0]!
    let st ← saveState
    if leaf != target then
      if !(← try withTransparency .reducible (isDefEq leaf target) catch _ => pure false) then
        restoreState st; return none
    let he := ctx.mkEntailsRefl leaf
    if isP then
      let some (_, rem, hpull) ← pullEnvNameCtx? ctx Δp nm | do restoreState st; return none
      if let some r ← applyPersFrame? ctx g Δp rem Δs leaf target rest? inBupd hpull he then
        return some r
    else
      let some (_, rem, hpull) ← pullEnvNameCtx? ctx Δs nm | do restoreState st; return none
      -- Keep persistent leaves in `Δs` (e.g. `ptsTo .discarded`, `RODataAtomLoaded`).
      if let some (.ptsTo a dq bs _) ← matchMemAtom? ctx leaf then
        if ← isDfracDiscarded dq then
          let hpers := ctx.mkApp ``ptsTo_discarded_persistent #[a, bs]
          if let some r ← applySpatialPersFrame? ctx g Δp Δs rem leaf target rest? inBupd hpull hpers he then
            return some r
      if let some r ← applySpatialFrame? ctx g Δp Δs rem leaf target rest? inBupd false hpull he none then
        return some r
    restoreState st
    return none

/-- Try same-head argument-congruence match for a non-memory `target` against `Δp` and `Δs`. -/
private def tryCongrAtom? (ctx : IpmCtx) (g : MVarId) (Δp Δs target : Expr)
    (rest? : Option Expr) (inBupd : Bool) : MetaM (Option (Option MVarId)) := g.withContext do
  if target.hasExprMVar then return none
  if (← matchMemAtom? ctx target).isSome then return none
  let tgtFn := target.consumeMData.getAppFn.consumeMData
  if !tgtFn.isConst && !tgtFn.isFVar && !tgtFn.isProj then return none
  let env ← getEnv
  let tgtKey := projAwareHeadName? env target
  let pLeaves ← envLeaves Δp
  let sLeaves ← envLeaves Δs
  let tryLeaf (isP : Bool) (nm : String) (leaf : Expr) : MetaM (Option (Option MVarId)) := do
    let lfFn := leaf.consumeMData.getAppFn.consumeMData
    let lfKey := projAwareHeadName? env leaf
    if tgtKey.isSome && lfKey.isSome then
      if tgtKey != lfKey then return none
    else if lfFn != tgtFn && !lfFn.isProj && !tgtFn.isProj then return none
    let some hEq ← tryCongrEq? leaf target .fast false | return none
    let he := ctx.mkEntailsOfEq leaf target hEq
    if isP then
      let some (_, rem, hpull) ← pullEnvNameCtx? ctx Δp nm | return none
      applyPersFrame? ctx g Δp rem Δs leaf target rest? inBupd hpull he
    else
      let some (_, rem, hpull) ← pullEnvNameCtx? ctx Δs nm | return none
      applySpatialFrame? ctx g Δp Δs rem leaf target rest? inBupd false hpull he none
  for (nm, leaf) in pLeaves do
    if let some r ← tryLeaf true nm leaf then return some r
  for (nm, leaf) in sLeaves do
    if let some r ← tryLeaf false nm leaf then return some r
  return none

/-! ## 4. Hint Lemma Instantiation (`@[sl_pers]`, `@[sl_merge]`, `@[sl_split]`) & Wands -/

/-- Parse an instantiated lemma conclusion `ty` as `P ⊢ Q` or `P ⊢ |==> Q`. -/
def parseEntailsOrBupd? (ctx : IpmCtx) (ty : Expr) :
    MetaM (Option (Expr × Expr × Bool)) := do
  let tyC := (← instantiateMVars ty).consumeMData
  if let some (lhs, rhs) := ctx.isEntails? tyC then
    match ctx.isBupd? rhs with
    | some rIn => return some (lhs, rIn, true)
    | none => return some (lhs, rhs, false)
  let tyW ← whnfR tyC
  if let some (lhs, rhs) := ctx.isEntails? tyW then
    match ctx.isBupd? rhs with
    | some rIn => return some (lhs, rIn, true)
    | none => return some (lhs, rhs, false)
  return none

/-- Collect unassigned `Prop` MVars from `mvars`, trying `synthInstance` on `instImplicit` ones. -/
private def resolveInstAndCollectProps (mvars : Array Expr) (bis : Array BinderInfo) :
    MetaM (Option (List MVarId × List MVarId)) := do
  let mut props : List MVarId := []
  let mut data : List MVarId := []
  for i in [:mvars.size] do
    let mv := mvars[i]!.mvarId!
    if ← mv.isAssigned then continue
    let bi := bis[i]!
    let ty ← instantiateMVars (← mv.getType)
    if bi.isInstImplicit then
      match ← synthInstance? ty with
      | some inst => mv.assign inst
      | none => return none
    else if ← isProp ty then
      props := props ++ [mv]
    else
      data := data ++ [mv]
  return some (props, data)

/-- Try non-consuming `@[sl_pers]` extraction from `Δp` (or persistent `Δs` leaves) to satisfy
    `target` (also supporting `ptsTo` sub-slice carving when the hint yields a larger `ptsTo`). -/
private def tryPersHint? (ctx : IpmCtx) (g : MVarId) (Δp Δs target : Expr)
    (rest? : Option Expr) (inBupd : Bool) (stHints : SlHintState) :
    MetaM (Option (Option MVarId × List MVarId)) := g.withContext do
  let pLeaves ← envLeaves Δp
  for (nm, leaf) in pLeaves do
    let some lHead := leaf.consumeMData.getAppFn.constName? | continue
    let hints := getHintsFor stHints .pers lHead
    for h in hints do
      let st ← saveState
      try
        let hConst ← mkConstWithFreshMVarLevels h.declName
        let (mvars, bis, body) ← forallMetaTelescopeReducing (← inferType hConst)
        let some (lhs, rhs, isB) ← parseEntailsOrBupd? ctx body | do restoreState st; continue
        if isB then restoreState st; continue
        if !(← withTransparency .reducible (isDefEq lhs leaf)) then restoreState st; continue
        let rhs ← instantiateMVars rhs
        let he0 := mkAppN hConst mvars
        -- Direct match with `target` (or copy `rhs` into `Δp` and let `tryMemAbduct?` carve!).
        let directOk ← try withTransparency .reducible (isDefEq rhs target) catch _ => pure false
        if directOk then
          let some (props, data) ← resolveInstAndCollectProps mvars bis | do restoreState st; continue
          if !data.isEmpty then restoreState st; continue
          let mut remProps : List MVarId := []
          for pm in props do
            if !(← tryAutoPure pm .fast) then remProps := remProps ++ [pm]
          if !remProps.isEmpty then restoreState st; continue
          let some (_, rem, hpull) ← pullEnvNameCtx? ctx Δp nm | do restoreState st; continue
          if let some r ← applyPersFrame? ctx g Δp rem Δs leaf target rest? inBupd hpull he0 then
            return some (r, [])
        else if (← matchMemAtom? ctx target).isSome && (← matchMemAtom? ctx rhs).isSome then
          let some (props, data) ← resolveInstAndCollectProps mvars bis | do restoreState st; continue
          if !data.isEmpty then restoreState st; continue
          let mut okP := true
          for pm in props do
            if !(← tryAutoPure pm .fast) then okP := false; break
          if !okP then restoreState st; continue
          let some (_, rem, hpull) ← pullEnvNameCtx? ctx Δp nm | do restoreState st; continue
          let tmpNm ← freshName Δp Δs "hro"
          let qFull := match rest? with | none => target | some r => ctx.mkSepConj target r
          let qGoal := if inBupd then ctx.mkBupd qFull else qFull
          let copyPrf := ctx.mkApp ``EnvsEntails.copy_pers_entails
            #[mkStrLit tmpNm, Δp, rem, Δs, leaf, rhs, qGoal, hpull, he0]
          if let some (some g1) ← applyExactOrOne? g copyPrf false then
            let g1 ← normIpmGoal g1
            if let some (_, nΔp, nΔs, _, _) ← parseSlGoal? g1 then
              if let some r ← tryMemAbduct? ctx g1 nΔp nΔs target rest? inBupd false then
                return some (r, [])
        restoreState st
      catch _ => restoreState st
  return none

/-- Peel leading `∀ₛ` and `-∗` from a spatial wand `e`, returning
    `some (prem, concl, hw : e ⊢ prem -∗ concl, mvars)` when at least one `-∗` is present. -/
private partial def peelWand? (ctx : IpmCtx) (e : Expr) :
    MetaM (Option (Expr × Expr × Expr × Array Expr)) := do
  let eC := stripHeadLets (← instantiateMVars e)
  if let some (u, α, Φ) := ctx.isSepForall? eC then
    let xMv ← mkFreshExprMVar (some α)
    let inst := Expr.beta Φ #[xMv]
    let hElim := ctx.mkSepForallElim u α Φ xMv
    let some (prem, concl, hw, mvs) ← peelWand? ctx inst | return none
    let hw' := ctx.mkEntailsTrans eC inst (ctx.mkSepImp prem concl) hElim hw
    return some (prem, concl, hw', #[xMv] ++ mvs)
  if let some (a, b) := ctx.isSepImp? eC then
    match ← peelWand? ctx b with
    | some (prem2, concl, hw2, mvs) =>
      let prem := ctx.mkSepConj a prem2
      let hw := ctx.mkApp ``wand_chain #[eC, a, b, prem2, concl, ctx.mkEntailsRefl eC, hw2]
      return some (prem, concl, hw, mvs)
    | none =>
      return some (a, b, ctx.mkEntailsRefl eC, #[])
  return none

/-- Collect `FVarId`s in `e` into an `FVarIdSet`. -/
private def fvarsOf (e : Expr) : FVarIdSet :=
  (collectFVars {} e).fvarSet

private def sharesFVar (a b : Expr) : Bool :=
  let sa := fvarsOf a
  let sb := fvarsOf b
  sa.any sb.contains

/-- Check whether `g` is already reduced to just `SlCont K` (or `|==> SlCont K`). -/
def isOnlySlCont? (g : MVarId) : MetaM (Option (IpmCtx × Expr × Expr × Bool × Expr)) := do
  let some (ctx, Δp, Δs, inBupd, qIn) ← parseSlGoal? g | return none
  let some k := isSlCont? qIn | return none
  return some (ctx, Δp, Δs, inBupd, k)

/-- Strip a trailing `SlCont K` (and optional outer `|==>`) from `g : EnvsEntails Δp Δs (|==>? SlCont K)`. -/
def stripSlCont? (g : MVarId) : MetaM (Option MVarId) := do
  let some (ctx, Δp, Δs, inBupd, k) ← isOnlySlCont? g | return none
  let lem := if inBupd then ``slCont_bupd_intro else ``slCont_intro
  let prf := ctx.mkApp lem #[Δp, Δs, k]
  match ← applyExactOrOne? g prf false with
  | some (some g') => return some g'
  | _ => return none

/-! ## 5. Main Prioritized Diaframe Bi-Abduction Loop -/

/-- Check if `q` is a structural node handled by Pass 0. -/
private def isStructuralConj (ctx : IpmCtx) (q : Expr) (cfg : SlConfig) : Bool :=
  let qC := stripHeadLets q
  if (isSlCont? qC).isSome then false
  else
    ctx.isEmp qC ||
    (ctx.isPure? qC).isSome ||
    (ctx.isBupd? qC).isSome ||
    (cfg.peelExists && (ctx.isSepExists? qC).isSome)

/-- Try to step a single structural node at `idx` (Pass 0). -/
private def tryPass0 (ctx : IpmCtx) (g : MVarId) (Δp Δs qIn : Expr) (inBupd : Bool)
    (cfg : SlConfig) (deferred : Array MVarId) (witnesses : Array MVarId) :
    MetaM (Option (Option MVarId × Array MVarId × Array MVarId)) := g.withContext do
  let conjs := collectGoalConjuncts ctx qIn
  -- First, handle `emp`, `|==>`, `∃ₛ`, `⌜φ⌝`.
  for i in [:conjs.size] do
    let c := conjs[i]!
    if !isStructuralConj ctx c cfg then continue
    let stF ← saveState
    let some (gf, t, rest?) ← focusConjAt? ctx g Δp Δs qIn inBupd i | do restoreState stF; continue
    -- `emp`
    if ctx.isEmp t then
      let r? ← match rest?, inBupd with
        | none, false => applyExactOrOne? gf (ctx.mkApp ``EnvsEntails.emp_intro #[Δp, Δs]) true
        | none, true => applyExactOrOne? gf (ctx.mkApp ``bupd_emp_intro #[Δp, Δs]) true
        | some q2, false => applyExactOrOne? gf (ctx.mkApp ``EnvsEntails.goal_emp_left #[Δp, Δs, q2]) false
        | some q2, true => applyExactOrOne? gf (ctx.mkApp ``bupd_goal_emp_left #[Δp, Δs, q2]) false
      if let some r := r? then return some (r, deferred, witnesses)
    -- `|==> inner`: only strip eagerly when `inBupd = true` (lossless). When `inBupd = false`,
    -- preserve `|==> inner` so Passes 1–6 can match an existing `h : |==> inner` in `Δs` or a
    -- view-shift `@[sl_merge]` lemma (e.g. `(|==> allocaRes ...) ∗ ...`), and handle remaining
    -- `|==> inner` conjuncts in Pass 7a below.
    if let some inner := ctx.isBupd? t then
      if inBupd then
        let r? ← match rest? with
          | none => applyExactOrOne? gf (ctx.mkApp ``bupd_bupd_goal #[Δp, Δs, inner]) false
          | some q2 => applyExactOrOne? gf (ctx.mkApp ``bupd_left_of_bupd #[Δp, Δs, inner, q2]) false
        if let some r := r? then return some (r, deferred, witnesses)
    -- `∃ₛ x, Φ x`
    if cfg.peelExists then
      if let some (u, α, Φ) := ctx.isSepExists? t then
        let xMv ← mkFreshExprMVar (some α)
        let (ex, hex) := ctx.mkSepExistsIntroArgs u α
        let prf := match rest?, inBupd with
          | none, false => ctx.mkApp ``EnvsEntails.exists_introG #[α, ex, hex, Δp, Δs, Φ, xMv] [u]
          | none, true => ctx.mkApp ``bupd_exists_introG #[α, ex, hex, Δp, Δs, Φ, xMv] [u]
          | some q2, false => ctx.mkApp ``exists_sepConj_introG #[α, ex, hex, Δp, Δs, Φ, q2, xMv] [u]
          | some q2, true => ctx.mkApp ``bupd_exists_sepConj_introG #[α, ex, hex, Δp, Δs, Φ, q2, xMv] [u]
        if let some (some g') ← applyExactOrOne? gf prf false then
          let isP ← isProp α
          if isP then
            return some (some g', deferred.push xMv.mvarId!, witnesses)
          else
            return some (some g', deferred, witnesses.push xMv.mvarId!)
    -- `⌜φ⌝`: split `⌜φ₁ ∧ φ₂⌝` into `⌜φ₁⌝ ∗ ⌜φ₂⌝`, and immediately close trivial or rigid
    -- `?m = e` pins. Keep other `⌜φ⌝` inside `EnvsEntails` until spatial matching and LHS struct
    -- opening finish (Pass 7c) so their `LCtx` sees every `⌜ψ⌝` / `∃ₛ` extracted from opened LHS
    -- predicates!
    if let some φ := ctx.isPure? t then
      let φC := (← instantiateMVars φ).consumeMData
      if φC.isAppOfArity ``And 2 then
        let φ1 := φC.getArg! 0
        let φ2 := φC.getArg! 1
        let t' := ctx.mkSepConj (ctx.mkPure φ1) (ctx.mkPure φ2)
        let he := ctx.mkApp ``pure_and_entails #[φ1, φ2]
        if let some g' ← replaceHeadTarget? ctx gf Δp Δs t t' rest? inBupd false he then
          return some (some g', deferred, witnesses)
      else
        let φMv ← mkFreshExprSyntheticOpaqueMVar φC `pure_side
        let closedNow ← do
          if ← tryPinRigidEqMVar φMv.mvarId! then pure true
          else tryFastAssumption φMv.mvarId!
        if closedNow then
          let r? ← match rest?, inBupd with
            | none, false =>
              applyExactOrOne? gf (ctx.mkApp ``EnvsEntails.pure_intro #[Δp, Δs, φ, φMv]) true
            | none, true =>
              applyExactOrOne? gf (ctx.mkApp ``bupd_pure_intro #[Δp, Δs, φ, φMv]) true
            | some q2, false =>
              applyExactOrOne? gf (ctx.mkApp ``EnvsEntails.pure_sepConj_intro #[Δp, Δs, φ, q2, φMv]) false
            | some q2, true =>
              applyExactOrOne? gf (ctx.mkApp ``bupd_pure_sepConj_intro #[Δp, Δs, φ, q2, φMv]) false
          if let some r := r? then
            return some (r, deferred, witnesses)
    restoreState stF
  -- Second, reduce decidable `ite` / `dite` conjuncts (MVar-free condition).
  for i in [:conjs.size] do
    let c := conjs[i]!.consumeMData
    if c.isAppOfArity ``ite 5 then
      let cond := c.getArg! 1
      if !cond.hasExprMVar then
        if let some (isT, hc) ← decideProp? cond .fast then
          let stF ← saveState
          let some (gf, t, rest?) ← focusConjAt? ctx g Δp Δs qIn inBupd i | do restoreState stF; continue
          let t' := if isT then c.getArg! 3 else c.getArg! 4
          let eqPf ← if isT then
            mkAppOptM ``_root_.ite_eq_left #[some cond, some (c.getArg! 2), some hc, some (c.getArg! 0), some (c.getArg! 3), some (c.getArg! 4)]
          else
            mkAppOptM ``_root_.ite_eq_right #[some cond, some (c.getArg! 2), some hc, some (c.getArg! 0), some (c.getArg! 3), some (c.getArg! 4)]
          let he := ctx.mkEntailsOfEq t' t (← mkEqSymm eqPf)
          if let some g' ← replaceHeadTarget? ctx gf Δp Δs t t' rest? inBupd false he then
            return some (some g', deferred, witnesses)
          restoreState stF
    else if c.isAppOfArity ``dite 5 then
      let cond := c.getArg! 1
      if !cond.hasExprMVar then
        if let some (isT, hc) ← decideProp? cond .fast then
          let stF ← saveState
          let some (gf, t, rest?) ← focusConjAt? ctx g Δp Δs qIn inBupd i | do restoreState stF; continue
          let t' := if isT then Expr.beta (c.getArg! 3) #[hc] else Expr.beta (c.getArg! 4) #[hc]
          let eqPf ← if isT then
            mkAppOptM ``_root_.dite_eq_left #[some cond, some (c.getArg! 2), some hc, some (c.getArg! 0), some (c.getArg! 3), some (c.getArg! 4)]
          else
            mkAppOptM ``_root_.dite_eq_right #[some cond, some (c.getArg! 2), some hc, some (c.getArg! 0), some (c.getArg! 3), some (c.getArg! 4)]
          let he := ctx.mkEntailsOfEq t' t (← mkEqSymm eqPf)
          if let some g' ← replaceHeadTarget? ctx gf Δp Δs t t' rest? inBupd false he then
            return some (some g', deferred, witnesses)
          restoreState stF
    else if let some cHead := c.getAppFn.constName? then
      if (← isMatcher cHead) || (cHead.isStr && cHead.getString! == "casesOn") then
        let red? : Option Expr ← do
          match ← reduceMatcher? c with
          | .reduced r => pure (some (stripHeadLets r))
          | _ =>
            if cHead.isStr && cHead.getString! == "casesOn" then
              let r := stripHeadLets (← whnfR c)
              let rHead := r.consumeMData.getAppFn.constName?
              if r != c && rHead != some cHead &&
                 !(rHead.any fun n => n.isStr && n.getString! == "rec") then
                pure (some r)
              else pure none
            else pure none
        if let some t' := red? then
          let stF ← saveState
          let some (gf, t, rest?) ← focusConjAt? ctx g Δp Δs qIn inBupd i | do restoreState stF; continue
          let he := ctx.mkEntailsRefl t'
          if let some g' ← replaceHeadTarget? ctx gf Δp Δs t t' rest? inBupd false he then
            return some (some g', deferred, witnesses)
          restoreState stF
  return none

/-- Re-scan deferred pure goals to pin any newly-rigid `?m = e` equalities (returns `(rem, pinnedAny)`). -/
private def sweepRigidPins (deferred : Array MVarId) : MetaM (Array MVarId × Bool) := do
  let mut out : Array MVarId := #[]
  let mut pinned := false
  for mv in deferred do
    if ← mv.isAssigned then continue
    if ← tryPinRigidEqMVar mv then
      pinned := true
    else if ← tryFastAssumption mv then
      pure ()
    else
      out := out.push mv
  return (out, pinned)

/-- Count non-pure, non-`SlCont` conjuncts in `qIn`. -/
private def countSpatialConjs (ctx : IpmCtx) (qIn : Expr) : Nat :=
  (collectGoalConjuncts ctx qIn).foldl (init := 0) fun acc c =>
    let cC := stripHeadLets c
    if (isSlCont? cC).isSome || (ctx.isPure? cC).isSome then acc else acc + 1

/-- Peel all remaining `⌜φ⌝` conjuncts from `g` into `deferred` using `g`'s current (post-opening)
    `LCtx`. Returns `(g'?, deferred')`. -/
private partial def peelRemainingPures (g0 : MVarId) (deferred : Array MVarId) :
    MetaM (Option MVarId × Array MVarId) := do
  let g ← canonIpmGoal g0
  let some (ctx, Δp, Δs, inBupd, qIn) ← parseSlGoal? g | return (some g, deferred)
  let conjs := collectGoalConjuncts ctx qIn
  for i in [:conjs.size] do
    let c := stripHeadLets (← instantiateMVars conjs[i]!)
    if (ctx.isPure? c).isNone then continue
    let st ← saveState
    let res? ← g.withContext do
      let some (gf, t, rest?) ← focusConjAt? ctx g Δp Δs qIn inBupd i | return none
      let some φ := ctx.isPure? t | return none
      let φMv ← mkFreshExprSyntheticOpaqueMVar φ `pure_side
      let r? ← match rest?, inBupd with
        | none, false => applyExactOrOne? gf (ctx.mkApp ``EnvsEntails.pure_intro #[Δp, Δs, φ, φMv]) true
        | none, true => applyExactOrOne? gf (ctx.mkApp ``bupd_pure_intro #[Δp, Δs, φ, φMv]) true
        | some q2, false => applyExactOrOne? gf (ctx.mkApp ``EnvsEntails.pure_sepConj_intro #[Δp, Δs, φ, q2, φMv]) false
        | some q2, true => applyExactOrOne? gf (ctx.mkApp ``bupd_pure_sepConj_intro #[Δp, Δs, φ, q2, φMv]) false
      let some r := r? | return none
      let subs ← splitAndGoal φMv.mvarId!
      let mut def' := deferred
      for s in subs do
        if ← s.isAssigned then continue
        if ← tryPinRigidEqMVar s then continue
        if ← tryFastAssumption s then continue
        def' := def'.push s
      return some (r, def')
    match res? with
    | some (none, def') => return (none, def')
    | some (some g', def') => return ← peelRemainingPures g' def'
    | none => restoreState st
  return (some g, deferred)

/-- Return `true` if any newly-deferred pure goal in `defs[fromIdx:]` is quickly refutable. -/
private def anyRefutablePure (defs : Array MVarId) (fromIdx : Nat) : MetaM Bool := do
  for i in [fromIdx:defs.size] do
    let pm := defs[i]!
    if ← pm.isAssigned then continue
    let ref ← pm.withContext do
      let ty ← instantiateMVars (← pm.getType)
      if ty.hasExprMVar then return false
      return (← autoPureProve? (mkApp (mkConst ``Not) ty) .branchPrune).isSome
    if ref then return true
  return false

/-- Helper: run `fn` on the first non-`SlCont`, non-`⌜φ⌝` conjunct satisfying `pred`. -/
private def forFirstConj? {α : Type} (ctx : IpmCtx) (g : MVarId) (Δp Δs qIn : Expr) (inBupd : Bool)
    (pred : Expr → MetaM Bool)
    (fn : MVarId → Expr → Option Expr → MetaM (Option α)) : MetaM (Option α) := do
  let conjs := collectGoalConjuncts ctx qIn
  for i in [:conjs.size] do
    let c ← instantiateMVars conjs[i]!
    if (isSlCont? c).isSome || (ctx.isPure? (stripHeadLets c)).isSome then continue
    if !(← pred c) then continue
    let st ← saveState
    let some (gf, t, rest?) ← focusConjAt? ctx g Δp Δs qIn inBupd i | do restoreState st; continue
    if let some res ← fn gf t rest? then
      return some res
    restoreState st
  return none

/-- Open a single spatial leaf `nm` in `g` using either an `@[sl_split]`/extra lemma or
    `@[sl_unfold]`, then unpack `Δs`. Returns `(g'?, newPureGoals)`. -/
private def tryOpenLeafWithLemma? (ctx : IpmCtx) (g : MVarId) (Δp Δs Q : Expr) (inBupd : Bool)
    (nm : String) (leaf lemExpr : Expr) : MetaM (Option (Option MVarId × List MVarId)) :=
  g.withContext do
    let st ← saveState
    try
      let (mvars, bis, body) ← forallMetaTelescopeReducing (← inferType lemExpr)
      let some (lhs, rhs, isB) ← parseEntailsOrBupd? ctx body | do restoreState st; return none
      if isB && !inBupd then restoreState st; return none
      if !(← withTransparency .reducible (isDefEq lhs leaf)) then restoreState st; return none
      let some (props, data) ← resolveInstAndCollectProps mvars bis | do restoreState st; return none
      if !data.isEmpty then restoreState st; return none
      -- Require all pure side conditions of a speculative split lemma to close immediately.
      for pm in props do
        if !(← tryAutoPure pm .fast) then restoreState st; return none
      let rhs ← instantiateMVars rhs
      let he := mkAppN lemExpr mvars
      let some (_, rem, hpull) ← pullEnvNameCtx? ctx Δs nm | do restoreState st; return none
      let prf := if isB then
        let qIn := (ctx.isBupd? Q).getD Q
        ctx.mkApp ``replace_spatial_bupd #[mkStrLit nm, Δp, Δs, rem, leaf, rhs, qIn, hpull, he]
      else
        ctx.mkApp ``EnvsEntails.elim_spatial_entails #[mkStrLit nm, Δp, Δs, rem, leaf, rhs, Q, hpull, he]
      let some (some g1) ← applyExactOrOne? g prf false | do restoreState st; return none
      let g2? ← unpackIpmCtxCore g1 true
      return some (g2?, [])
    catch _ =>
      restoreState st
      return none

/-- Core recursive Diaframe bi-abduction loop. -/
partial def slAbductLoop (g0 : MVarId) (cfg : SlConfig) (stHints : SlHintState)
    (deferred : Array MVarId) (witnesses : Array MVarId)
    (rhsDepth lhsDepth steps : Nat) :
    MetaM (Option MVarId × Array MVarId × Array MVarId) := do
  if ← g0.isAssigned then return (none, deferred, witnesses)
  if steps == 0 then return (some g0, deferred, witnesses)
  let g ← canonIpmGoal g0
  let some (ctx, Δp, Δs, inBupd, qIn) ← parseSlGoal? g
    | return (some g, deferred, witnesses)
  -- Stop cleanly when only `SlCont K` remains!
  if (isSlCont? qIn).isSome then
    return (some g, deferred, witnesses)
  -- Strip any `named` wrappers across the goal's `∗` tree (`rfl` erasure, `O(1)` no-op if absent).
  if containsNamed qIn then
    let qClean := stripSepTreeNamed ctx qIn
    if qClean != qIn then
      let qGoal := if inBupd then ctx.mkBupd qClean else qClean
      let g' ← g.withContext do g.replaceTargetDefEq (ctx.mkEnvsEntails Δp Δs qGoal)
      return ← slAbductLoop g' cfg stHints deferred witnesses rhsDepth lhsDepth (steps - 1)
  -- Pass 0: structural normalization (`emp`, `|==>`, `∃ₛ`, `⌜φ⌝`, decidable `ite`/`dite`).
  if let some (g'?, def', wit') ← tryPass0 ctx g Δp Δs qIn inBupd cfg deferred witnesses then
    match g'? with
    | none => return (none, def', wit')
    | some g' => return ← slAbductLoop g' cfg stHints def' wit' rhsDepth lhsDepth (steps - 1)
  -- Pass 0b: sweep newly-rigid `?m = e` pins from deferred pure goals.
  let (deferred, pinned) ← sweepRigidPins deferred
  if pinned then
    return ← slAbductLoop g cfg stHints deferred witnesses rhsDepth lhsDepth (steps - 1)
  -- Pass 1: rigid exact / reducible match (MVar-free atoms).
  if let some r ← forFirstConj? ctx g Δp Δs qIn inBupd
      (fun c => pure (!c.hasExprMVar))
      (fun gf t rest? => tryExactAtom? ctx gf Δp Δs t rest? inBupd false) then
    match r with
    | none => return (none, deferred, witnesses)
    | some g' => return ← slAbductLoop g' cfg stHints deferred witnesses rhsDepth lhsDepth (steps - 1)
  -- Pass 2a: memory bi-abduction with MVar-free address AND MVar-free contents.
  if let some r ← forFirstConj? ctx g Δp Δs qIn inBupd
      (fun c => do return !c.hasExprMVar && (← matchMemAtom? ctx c).isSome)
      (fun gf t rest? => tryMemAbduct? ctx gf Δp Δs t rest? inBupd cfg.useSmt) then
    match r with
    | none => return (none, deferred, witnesses)
    | some g' => return ← slAbductLoop g' cfg stHints deferred witnesses rhsDepth lhsDepth (steps - 1)
  -- Pass 2b: rigid same-head argument-congruence match (non-memory).
  if let some r ← forFirstConj? ctx g Δp Δs qIn inBupd
      (fun c => do return !c.hasExprMVar && (← matchMemAtom? ctx c).isNone)
      (fun gf t rest? => tryCongrAtom? ctx gf Δp Δs t rest? inBupd) then
    match r with
    | none => return (none, deferred, witnesses)
    | some g' => return ← slAbductLoop g' cfg stHints deferred witnesses rhsDepth lhsDepth (steps - 1)
  -- Pass 3a: address-keyed MVar-bearing memory atoms (e.g. `ptsTo (p + 16#64) .full ?buf`).
  if let some r ← forFirstConj? ctx g Δp Δs qIn inBupd
      (fun c => do
        if !c.hasExprMVar then return false
        match ← matchMemAtom? ctx c with
        | some (.ptsTo a _ _ _) => return !(← instantiateMVars a).hasExprMVar
        | some (.uninit a _) => return !(← instantiateMVars a).hasExprMVar
        | none => return false)
      (fun gf t rest? => tryMemAbduct? ctx gf Δp Δs t rest? inBupd cfg.useSmt) then
    match r with
    | none => return (none, deferred, witnesses)
    | some g' => return ← slAbductLoop g' cfg stHints deferred witnesses rhsDepth lhsDepth (steps - 1)
  -- Pass 3b: unique-candidate MVar-bearing spatial match.
  if let some r ← forFirstConj? ctx g Δp Δs qIn inBupd
      (fun c => pure (c.hasExprMVar && !c.consumeMData.isMVar))
      (fun gf t rest? => tryExactAtom? ctx gf Δp Δs t rest? inBupd true) then
    match r with
    | none => return (none, deferred, witnesses)
    | some g' => return ← slAbductLoop g' cfg stHints deferred witnesses rhsDepth lhsDepth (steps - 1)
  -- Pass 4: persistent extraction hints (`@[sl_pers]`).
  if let some (r, newP) ← forFirstConj? ctx g Δp Δs qIn inBupd
      (fun _ => pure true)
      (fun gf t rest? => tryPersHint? ctx gf Δp Δs t rest? inBupd stHints) then
    let def' := deferred ++ newP.toArray
    match r with
    | none => return (none, def', witnesses)
    | some g' => return ← slAbductLoop g' cfg stHints def' witnesses rhsDepth lhsDepth (steps - 1)
  -- Pass 5: speculative magic-wand restoration from `Δs`.
  let sLeaves ← g.withContext (envLeaves Δs)
  let wandRes? ← forFirstConj? ctx g Δp Δs qIn inBupd
    (fun c => pure (!c.consumeMData.isMVar))
    (fun gf t rest? => gf.withContext do
      let tHead := t.consumeMData.getAppFn.constName?
      for (nm, leaf) in sLeaves do
        if (ctx.isSepImp? leaf).isNone && (ctx.isSepForall? leaf).isNone then continue
        let stW ← saveState
        let some (prem, concl, hw, mvs) ← peelWand? ctx leaf | do restoreState stW; continue
        let cHead := concl.consumeMData.getAppFn.constName?
        if concl.consumeMData.isMVar || (tHead.isSome && cHead.isSome && tHead != cHead) then
          restoreState stW; continue
        let hwFinal? : Option Expr ← do
          if ← (try withTransparency .reducible (isDefEq concl t) catch _ => pure false) then
            pure (some hw)
          else if let some hEq ← tryCongrEq? concl t .fast false then
            pure (some (ctx.mkEntailsTrans leaf (ctx.mkSepImp prem concl) (ctx.mkSepImp prem t)
              hw (ctx.mkSepImpMono prem prem concl t (ctx.mkEntailsRefl prem) (ctx.mkEntailsOfEq concl t hEq))))
          else pure none
        let some hwFinal := hwFinal? | do restoreState stW; continue
        let some (_, rem, hpull) ← pullEnvNameCtx? ctx Δs nm | do restoreState stW; continue
        let prf := match rest?, inBupd with
          | none, false => ctx.mkApp ``frame_spatial_wand_exact #[Δp, Δs, rem, leaf, prem, t, hpull, hwFinal]
          | none, true => ctx.mkApp ``frame_spatial_wand_bupd_exact #[Δp, Δs, rem, leaf, prem, t, hpull, hwFinal]
          | some q2, false => ctx.mkApp ``frame_spatial_wand_left #[Δp, Δs, rem, leaf, prem, t, q2, hpull, hwFinal]
          | some q2, true => ctx.mkApp ``frame_spatial_wand_bupd_left #[Δp, Δs, rem, leaf, prem, t, q2, hpull, hwFinal]
        let some (some g1) ← applyExactOrOne? gf prf false | do restoreState stW; continue
        -- Verify `prem` can be framed (at least no more unmatched conjuncts than before!).
        let subCfg := { cfg with allowBacktrack := false, introWands := false }
        let (g2?, def2, wit2) ← slAbductLoop g1 subCfg stHints deferred (witnesses ++ mvs.map (·.mvarId!))
          rhsDepth lhsDepth (min steps 32)
        let ok ← match g2? with
          | none => pure true
          | some g2 =>
            if (← isOnlySlCont? g2).isSome then pure true
            else
              let some (_, _, _, _, q2In) ← parseSlGoal? g2 | pure false
              pure (countSpatialConjs ctx q2In < countSpatialConjs ctx qIn)
        if ok then return some (g2?, def2, wit2)
        restoreState stW
      return none)
  if let some (g'?, def', wit') := wandRes? then
    match g'? with
    | none => return (none, def', wit')
    | some g' => return ← slAbductLoop g' cfg stHints def' wit' rhsDepth lhsDepth (steps - 1)
  -- Pass 6: RHS backward packing (`@[sl_merge]`, extra lemmas, and `@[sl_unfold]`/`@[sl_unfold_rhs]`).
  if rhsDepth > 0 then
    -- 6a: `@[sl_merge]` + `cfg.extraLemmas`.
    let mergeRes? ← forFirstConj? ctx g Δp Δs qIn inBupd
      (fun c => pure (!c.consumeMData.isMVar))
      (fun gf t rest? => gf.withContext do
        let tHead := t.consumeMData.getAppFn.constName?.getD .anonymous
        let mut cands : Array Expr := cfg.extraLemmas
        for h in getHintsFor stHints .merge tHead do
          cands := cands.push (← mkConstWithFreshMVarLevels h.declName)
        if !inBupd then
          if let some tIn := ctx.isBupd? t then
            let tInHead := tIn.consumeMData.getAppFn.constName?.getD .anonymous
            if tInHead != tHead then
              for h in getHintsFor stHints .merge tInHead do
                cands := cands.push (← mkConstWithFreshMVarLevels h.declName)
        for lemE in cands do
          let stM ← saveState
          try
            let (mvars, bis, body) ← forallMetaTelescopeReducing (← inferType lemE)
            let some (lhs, rhs, isB) ← parseEntailsOrBupd? ctx body | do restoreState stM; continue
            let (matchTgt, useBupdRule) ←
              if isB && !inBupd then
                match ctx.isBupd? t with
                | some tIn => pure (tIn, false)
                | none => restoreState stM; continue
              else pure (t, isB)
            if !(← withTransparency .reducible (isDefEq rhs matchTgt)) then restoreState stM; continue
            let some (props, data) ← resolveInstAndCollectProps mvars bis | do restoreState stM; continue
            let lhs ← instantiateMVars lhs
            let he := mkAppN lemE mvars
            let some g1 ← replaceHeadTarget? ctx gf Δp Δs t lhs rest? inBupd useBupdRule he
              | do restoreState stM; continue
            let subCfg := { cfg with allowBacktrack := false, introWands := false }
            let (g2?, def2, wit2) ← slAbductLoop g1 subCfg stHints (deferred ++ props.toArray)
              (witnesses ++ data.toArray) (rhsDepth - 1) lhsDepth (min steps 48)
            let ok ← match g2? with
              | none => pure true
              | some g2 =>
                if (← isOnlySlCont? g2).isSome then pure true
                else
                  let some (_, _, _, _, q2In) ← parseSlGoal? g2 | pure false
                  pure (countSpatialConjs ctx q2In < countSpatialConjs ctx qIn)
            if ok then return some (g2?, def2, wit2)
            restoreState stM
          catch _ => restoreState stM
        return none)
    if let some (g'?, def', wit') := mergeRes? then
      match g'? with
      | none => return (none, def', wit')
      | some g' => return ← slAbductLoop g' cfg stHints def' wit' (rhsDepth - 1) lhsDepth (steps - 1)
    -- 6b: `@[sl_unfold]` / `@[sl_unfold_rhs]` / `cfg.extraUnfolds`.
    let unfoldRes? ← forFirstConj? ctx g Δp Δs qIn inBupd
      (fun c => do
        match c.consumeMData.getAppFn.constName? with
        | some nm => return canUnfoldConst stHints cfg.extraUnfolds nm false
        | none => return false)
      (fun gf t rest? => gf.withContext do
        let some t' ← unfoldPred? t | return none
        let t' := stripHeadLets t'
        let he := ctx.mkEntailsRefl t'
        let some g1 ← replaceHeadTarget? ctx gf Δp Δs t t' rest? inBupd false he | return none
        return some g1)
    if let some g1 := unfoldRes? then
      return ← slAbductLoop g1 cfg stHints deferred witnesses (rhsDepth - 1) lhsDepth (steps - 1)
  -- Pass 7: speculative on-demand LHS opening (`@[sl_split]` and `@[sl_unfold]`/`@[sl_unfold_lhs]`).
  if lhsDepth > 0 then
    let qFull := if inBupd then ctx.mkBupd qIn else qIn
    let openRes? ← forFirstConj? ctx g Δp Δs qIn inBupd
      (fun c => pure (!c.consumeMData.isMVar))
      (fun gf t _rest? => gf.withContext do
        -- Order candidate leaves: those sharing an `FVar` with `t` first!
        let mut shared : Array (String × Expr) := #[]
        let mut other : Array (String × Expr) := #[]
        for (nm, leaf) in sLeaves do
          let some lHead := leaf.consumeMData.getAppFn.constName? | continue
          let hasSplit := !(getHintsFor stHints .split lHead).isEmpty || !cfg.extraLemmas.isEmpty
          let hasUnf := canUnfoldConst stHints cfg.extraUnfolds lHead true
          if !hasSplit && !hasUnf then continue
          if sharesFVar leaf t then shared := shared.push (nm, leaf)
          else other := other.push (nm, leaf)
        let beforeN := countSpatialConjs ctx qIn
        let verifyProgress (innerDepth : Nat) (gOpen? : Option MVarId) (newP : List MVarId) :
            MetaM (Option (Option MVarId × Array MVarId × Array MVarId)) := do
          match gOpen? with
          | none => return some (none, deferred ++ newP.toArray, witnesses)
          | some gOpen =>
            let subCfg := { cfg with allowBacktrack := false, introWands := false }
            let (g2?, def2, wit2) ← slAbductLoop gOpen subCfg stHints (deferred ++ newP.toArray)
              witnesses rhsDepth innerDepth (min steps 48)
            match g2? with
            | none => return some (none, def2, wit2)
            | some g2 =>
              if (← isOnlySlCont? g2).isSome then return some (some g2, def2, wit2)
              let some (_, _, _, _, q2In) ← parseSlGoal? g2 | return none
              let afterConjs := collectGoalConjuncts ctx q2In
              if countSpatialConjs ctx q2In < beforeN && !afterConjs.any (· == t) then
                return some (some g2, def2, wit2)
              return none
        -- Iterative deepening: prefer a single-leaf open (depth 0) before nested multi-leaf opens
        -- so unrelated sibling structs sharing a base pointer stay packed.
        let depths := if lhsDepth > 1 then #[0, lhsDepth - 1] else #[0]
        for innerDepth in depths do
          for (nm, leaf) in shared ++ other do
            let lHead := leaf.consumeMData.getAppFn.constName?.getD .anonymous
            -- Try `@[sl_split]` + extra lemmas first.
            let mut lems : Array Expr := cfg.extraLemmas
            for h in getHintsFor stHints .split lHead do
              lems := lems.push (← mkConstWithFreshMVarLevels h.declName)
            for lemE in lems do
              let stO ← saveState
              let some (_, cΔp, cΔs, cQ) ← parseEnvsEntailsCtx? (← gf.getType) | do restoreState stO; continue
              if let some (gOpen?, newP) ← tryOpenLeafWithLemma? ctx gf cΔp cΔs cQ inBupd nm leaf lemE then
                if let some ok ← verifyProgress innerDepth gOpen? newP then return some ok
              restoreState stO
            -- Try `@[sl_unfold]` / `@[sl_unfold_lhs]`.
            if canUnfoldConst stHints cfg.extraUnfolds lHead true then
              let stO ← saveState
              if let some leaf' ← unfoldPred? leaf then
                let some (_, cΔp, cΔs, cQ) ← parseEnvsEntailsCtx? (← gf.getType) | do restoreState stO; continue
                if let some (_, rem, hpull) ← pullEnvNameCtx? ctx cΔs nm then
                  let prf := ctx.mkApp ``EnvsEntails.elim_spatial_entails
                    #[mkStrLit nm, cΔp, cΔs, rem, leaf, leaf', cQ, hpull, ctx.mkEntailsRefl leaf']
                  if let some (some g1) ← applyExactOrOne? gf prf false then
                    let gOpen?? ← try pure (some (← unpackIpmCtxCore g1 true)) catch _ => pure none
                    if let some gOpen? := gOpen?? then
                      if let some ok ← verifyProgress innerDepth gOpen? [] then return some ok
              restoreState stO
        let _ := qFull
        return none)
    if let some (g'?, def', wit') := openRes? then
      match g'? with
      | none => return (none, def', wit')
      | some g' => return ← slAbductLoop g' cfg stHints def' wit' rhsDepth lhsDepth (steps - 1)
  -- Pass 7a: discharge a remaining `|==> inner` conjunct inside a plain (`inBupd = false`) goal
  -- `(|==> inner) ∗ q2` (e.g. `V4CallSpec.withTailAlloca` on a raw `V4Arch`). First try isolating
  -- the exact whole leaves consumed by `|==> inner` via `splitEnvCtxBy` (so `ptsTo .full → |==>
  -- ptsToUninit` works without requiring an outer `|==>`), then fall back to `bupd_left_plain`.
  if !inBupd then
    let bupdRes? ← forFirstConj? ctx g Δp Δs qIn false
      (fun c => pure (ctx.isBupd? c).isSome)
      (fun gf t rest? => gf.withContext do
        let some inner := ctx.isBupd? t | return none
        let some q2 := rest? | return none
        -- Attempt 1: whole-leaf `splitEnvCtxBy` with `inBupd = true` on `inner`.
        if !inner.hasExprMVar then
          let stS ← saveState
          try
            let origLeaves ← envLeaves Δs
            let slEmp := mkApp2 (mkConst ``SlCont) ctx.propTy ctx.mkEmp
            let probeTy := ctx.mkEnvsEntails Δp Δs (ctx.mkBupd (ctx.mkSepConj inner slEmp))
            let probeMv ← mkFreshExprSyntheticOpaqueMVar probeTy `bupd_probe
            let subCfg := { cfg with allowBupd := true, introWands := false }
            let (pRem?, _, _) ← slAbductLoop probeMv.mvarId! subCfg stHints #[] #[]
              rhsDepth lhsDepth (min steps 48)
            let consumed? : Option (Std.HashSet String) ← match pRem? with
              | some pr =>
                if let some (_, _, dsRem, _, _) ← isOnlySlCont? pr then
                  let remLeaves ← pr.withContext (envLeaves dsRem)
                  let allOrig := remLeaves.all fun (rn, rp) =>
                    origLeaves.any fun (onm, op) => onm == rn && op == rp
                  if allOrig then
                    let remSet : Std.HashSet String := remLeaves.foldl (fun s (n, _) => s.insert n) {}
                    let consSet : Std.HashSet String := origLeaves.foldl (fun s (n, _) =>
                      if remSet.contains n then s else s.insert n) {}
                    pure (some consSet)
                  else pure none
                else pure none
              | none => pure none
            restoreState stS
            if let some consSet := consumed? then
              let stA ← saveState
              let (ds1, ds2, hsplit) ← splitEnvCtxBy ctx Δs consSet.contains
              let g1Ty := ctx.mkEnvsEntails Δp ds1 t
              let g1Mv ← mkFreshExprSyntheticOpaqueMVar g1Ty `bupd_sub
              let (g1Rem?, def1, wit1) ← slAbductLoop g1Mv.mvarId! subCfg stHints deferred witnesses
                rhsDepth lhsDepth (min steps 48)
              if g1Rem?.isNone then
                let prf := ctx.mkApp ``EnvsEntails.sepConj_intro
                  #[Δp, Δs, ds1, ds2, t, q2, hsplit, ← instantiateMVars g1Mv]
                if let some (some g2) ← applyExactOrOne? gf prf false then
                  return some (some g2, def1, wit1)
              restoreState stA
          catch _ => restoreState stS
        -- Attempt 2: strip `|==>` via `bupd_left_plain` when `inner` needs no view shift.
        if let some (some g') ← applyExactOrOne? gf (ctx.mkApp ``bupd_left_plain #[Δp, Δs, inner, q2]) false then
          return some (some g', deferred, witnesses)
        return none)
    if let some (g'?, def', wit') := bupdRes? then
      match g'? with
      | none => return (none, def', wit')
      | some g' => return ← slAbductLoop g' cfg stHints def' wit' rhsDepth lhsDepth (steps - 1)
  -- Pass 7b: optional first-match for MVar-bearing spatial atoms.
  if cfg.allowFirstMVarMatch then
    if let some r ← forFirstConj? ctx g Δp Δs qIn inBupd
        (fun c => pure (c.hasExprMVar && !c.consumeMData.isMVar))
        (fun gf t rest? => tryExactAtom? ctx gf Δp Δs t rest? inBupd false) then
      match r with
      | none => return (none, deferred, witnesses)
      | some g' => return ← slAbductLoop g' cfg stHints deferred witnesses rhsDepth lhsDepth (steps - 1)
  -- Pass 7c: once all spatial conjuncts are discharged, peel remaining `⌜φ⌝` into `deferred`
  -- using the full post-opening `LCtx`.
  if countSpatialConjs ctx qIn == 0 then
    let (gp?, defP) ← peelRemainingPures g deferred
    return (gp?, defP, witnesses)
  -- Pass 8a: bounded backtracking on `∨ₛ` and `if ?b = true then ... else ...` (`?b : Bool`).
  if cfg.allowBacktrack then
    let btRes? ← forFirstConj? ctx g Δp Δs qIn inBupd
      (fun c => do
        if (ctx.isSepOr? c).isSome then return true
        if c.consumeMData.isAppOfArity ``ite 5 then
          return (c.consumeMData.getArg! 1).hasExprMVar
        return false)
      (fun gf t rest? => gf.withContext do
        if let some (a, b) := ctx.isSepOr? t then
          for (branch, isL) in #[(a, true), (b, false)] do
            let stB ← saveState
            let he := if isL then ctx.mkApp ``IpmLogic.sepOr_intro_left #[a, b]
                      else ctx.mkApp ``IpmLogic.sepOr_intro_right #[a, b]
            if let some g1 ← replaceHeadTarget? ctx gf Δp Δs t branch rest? inBupd false he then
              let (g2?, def2, wit2) ← slAbductLoop g1 { cfg with allowBacktrack := false }
                stHints deferred witnesses rhsDepth lhsDepth (min steps 48)
              let closed ← match g2? with
                | none => pure true
                | some g2 => pure (← isOnlySlCont? g2).isSome
              if closed && !(← anyRefutablePure def2 deferred.size) then return some (g2?, def2, wit2)
            restoreState stB
        if t.consumeMData.isAppOfArity ``ite 5 then
          let cond := (← instantiateMVars (t.consumeMData.getArg! 1)).consumeMData
          -- Find a bare `Bool` MVar `?b` in `cond` (`?b = true` or `?b = false`).
          let boolMv? : Option MVarId :=
            match cond.eq? with
            | some (_, l, r) =>
              if l.consumeMData.isMVar && (r.isConstOf ``Bool.true || r.isConstOf ``Bool.false) then
                some l.consumeMData.mvarId!
              else none
            | none => none
          if let some bmv := boolMv? then
            for val in #[mkConst ``Bool.true, mkConst ``Bool.false] do
              let stB ← saveState
              if ← (try isDefEq (mkMVar bmv) val catch _ => pure false) then
                let (g2?, def2, wit2) ← slAbductLoop gf { cfg with allowBacktrack := false }
                  stHints deferred witnesses rhsDepth lhsDepth (min steps 48)
                let closed ← match g2? with
                  | none => pure true
                  | some g2 => pure (← isOnlySlCont? g2).isSome
                if closed && !(← anyRefutablePure def2 deferred.size) then return some (g2?, def2, wit2)
              restoreState stB
        return none)
    if let some (g'?, def', wit') := btRes? then
      return (g'?, def', wit')
  -- Pass 8b: introduce a sole trailing `∀ₛ` or `A -∗ B` (when not `SlCont`).
  if cfg.introWands && (ctx.isSepConj? qIn).isNone && !inBupd then
    if let some (u, α, Φ) := ctx.isSepForall? qIn then
      let (fa, hfa) := ctx.mkSepForallIntroArgs u α
      let prf := ctx.mkApp ``EnvsEntails.forall_introG #[α, fa, hfa, Δp, Δs, Φ] [u]
      if let some (some g1) ← applyExactOrOne? g prf false then
        let (_, g2) ← g1.intro1P
        return ← slAbductLoop g2 cfg stHints deferred witnesses rhsDepth lhsDepth (steps - 1)
    if let some (a, b) := ctx.isSepImp? qIn then
      let nm ← g.withContext (freshName Δp Δs "hw")
      let prf := ctx.mkApp ``EnvsEntails.wand_intro_spatial #[mkStrLit nm, Δp, Δs, a, b]
      if let some (some g1) ← applyExactOrOne? g prf false then
        match ← unpackIpmCtxCore g1 true with
        | none => return (none, deferred, witnesses)
        | some g2 => return ← slAbductLoop g2 cfg stHints deferred witnesses rhsDepth lhsDepth (steps - 1)
  return (some g, deferred, witnesses)

/-- Run the full Diaframe bi-abduction engine on `g0` (entering IPM if `g0` is a raw `P ⊢ Q`,
    unpacking `Δs`, entering `|==>` if `cfg.allowBupd` and `ElimBupd` holds, running `slAbductLoop`,
    and discharging deferred pure obligations with `auto_pure`). -/
def slAbductCore (g0 : MVarId) (cfg : SlConfig := {})
    (initialDeferred : Array MVarId := #[]) (initialWitnesses : Array MVarId := #[])
    (unpackFirst : Bool := true) : MetaM SlResult := do
  let (g1, _) ← ensureIpmGoal g0
  let g2? ← if unpackFirst then unpackIpmCtxCore g1 cfg.allowBupd else pure (some g1)
  let some g2 := g2? | return { ipmGoal? := none, pureGoals := [], witnessGoals := [] }
  -- Optionally wrap goal in `|==>` when `ElimBupd` holds (fast typeclass lookup first; defer the
  -- expensive `wpBlockTerm` `blockAbsorbsBupd` fallback until a plain run leaves a residual).
  let (g3, enteredBupd) ← if cfg.allowBupd then
    g2.withContext do
      let some (ctx, Δp, Δs, inBupd, qIn) ← parseSlGoal? g2 | return (g2, false)
      if inBupd then return (g2, true)
      if let some eb ← trySynthElimBupdFast? ctx qIn then
        let prf := ctx.mkApp ``enter_bupd_of_elimBupd #[Δp, Δs, qIn, eb]
        if let some (some gB) ← applyExactOrOne? g2 prf false then return (gB, true)
      return (g2, false)
  else pure (g2, false)
  let stHints ← getSlHintState
  let stBeforeLoop ← saveState
  let (gRem0a?, def0a, wit0a) ← slAbductLoop g3 cfg stHints initialDeferred initialWitnesses
    cfg.maxRhsDepth cfg.maxLhsDepth cfg.maxSteps
  let (gRem0?, def0a, wit0) ← do
    if cfg.allowBupd && !enteredBupd then
      let hasSpatialLeft ← match gRem0a? with
        | none => pure false
        | some gr => pure (← isOnlySlCont? gr).isNone
      if hasSpatialLeft then
        let eb? ← g2.withContext do
          let some (ctx, Δp, Δs, _, qIn) ← parseSlGoal? g2 | return none
          let some eb ← trySynthElimBupdFull? ctx qIn | return none
          return some (ctx, Δp, Δs, qIn, eb)
        if let some (ctx, Δp, Δs, qIn, eb) := eb? then
          restoreState stBeforeLoop
          let prf := ctx.mkApp ``enter_bupd_of_elimBupd #[Δp, Δs, qIn, eb]
          if let some (some gB) ← applyExactOrOne? g2 prf false then
            slAbductLoop gB cfg stHints initialDeferred initialWitnesses
              cfg.maxRhsDepth cfg.maxLhsDepth cfg.maxSteps
          else
            slAbductLoop g3 cfg stHints initialDeferred initialWitnesses
              cfg.maxRhsDepth cfg.maxLhsDepth cfg.maxSteps
        else pure (gRem0a?, def0a, wit0a)
      else pure (gRem0a?, def0a, wit0a)
    else pure (gRem0a?, def0a, wit0a)
  -- Peel any remaining `⌜φ⌝` conjuncts (e.g. alongside an unmatched spatial residual) with the
  -- final post-opening `LCtx`.
  let (gRem?, def0) ← match gRem0? with
    | none => pure (none, def0a)
    | some gr => peelRemainingPures gr def0a
  -- Final deferred pure-obligation discharge (fixpoint for MVar pins, then `auto_pure`).
  let (def1, _) ← sweepRigidPins def0
  let pureCfg : AutoPureConfig :=
    if cfg.useSmt then .full
    else if cfg.fastPure then .fast
    else .deferred
  let mut remPure : List MVarId := []
  for pm in def1 do
    if ← pm.isAssigned then continue
    let left ← autoPurePartial pm pureCfg
    remPure := remPure ++ left
  -- Collect any still-unassigned non-`Prop` witness MVars.
  let mut remWit : List MVarId := []
  for wm in wit0 do
    if ← wm.isAssigned then continue
    if !(remWit.contains wm) then remWit := remWit ++ [wm]
  let gRem? ← match gRem? with
    | none => pure none
    | some gr => pure (some (← canonIpmGoal gr))
  return { ipmGoal? := gRem?, pureGoals := remPure, witnessGoals := remWit }

/-- Parse optional `[h1, h2, ...]` inline hints into `(extraUnfolds, extraLemmas)`. -/
def elabSlHints (ts : Array Term) : TacticM (Array Name × Array Expr) := withMainContext do
  let mut unfolds : Array Name := #[]
  let mut lemmas : Array Expr := #[]
  for t in ts do
    if t.raw.isIdent then
      let resolved? ← try some <$> resolveGlobalConstNoOverload t.raw catch _ => pure none
      if let some nm := resolved? then
        let info ← getConstInfo nm
        if info.isDefinition then
          let isP ← forallTelescopeReducing info.type fun _ b => isProp b
          if !isP then
            unfolds := unfolds.push nm
            continue
    let e ← elabTerm t none
    lemmas := lemmas.push e
  return (unfolds, lemmas)

/-- Partition unassigned metavariables embedded in an elaborated term (e.g. `?_` holes passed to
    `sl_apply` / `sl_have`) into `Prop` and data metavariables. -/
private def collectTermMVars (e : Expr) : MetaM (Array MVarId × Array MVarId) := do
  let mvs ← getMVarsNoDelayed e
  let mut props : Array MVarId := #[]
  let mut data : Array MVarId := #[]
  for mv in mvs do
    if ← mv.isAssigned then continue
    let ty ← mv.withContext do instantiateMVars (← mv.getType)
    if ← mv.withContext (isProp ty) then props := props.push mv
    else data := data.push mv
  return (props, data)

/-- Backward-apply an entailment lemma `h : ∀ ..., P ⊢ Q_lem` (matching `Q_lem` against the
    current IPM goal `Q` modulo `isDefEq` or same-head argument congruence, absorbing `|==>` when
    `ElimBupd Q` holds), then run `slAbductCore` on `P` and discharge `h`'s `Prop` premises. -/
def slApplyCore (g0 : MVarId) (lemExpr : Expr) (cfg : SlConfig := {}) : MetaM (List MVarId) := do
  let (g1, _) ← ensureIpmGoal g0
  let some g := (← unpackIpmCtxCore g1 cfg.allowBupd) | return []
  g.withContext do
    let (extraProps, extraData) ← collectTermMVars lemExpr
    let some (ctx, Δp, Δs, Q0) ← parseEnvsEntailsCtx? (← instantiateMVars (← g.getType))
      | throwError "sl_apply: expected an IPM or entailment goal"
    let Q := stripHeadLets (← instantiateMVars Q0)
    let qBupd? ← isBupdR? ctx Q
    let (mvars, bis, body) ← forallMetaTelescopeReducing (← inferType lemExpr)
    let some (pLem, qLem, isB) ← parseEntailsOrBupd? ctx body
      | throwError "sl_apply: lemma must conclude in `P ⊢ Q` (got `{body}`)"
    let qLemFull := if isB then ctx.mkBupd qLem else qLem
    let he0 := mkAppN lemExpr mvars
    let cappedDefEq (a b : Expr) : MetaM Bool := do
      let r? ← withCappedMeta? 15000 (do if ← isDefEq a b then return some () else return none)
      return r?.isSome
    -- Match `qLemFull` against `Q` (reducible `isDefEq` → same-head congruence → `|==>` inner → capped default `isDefEq`).
    let he ← do
      let st ← saveState
      if ← (try withTransparency .reducible (isDefEq qLemFull Q) catch _ => pure false) then
        pure he0
      else
        restoreState st
        if let some hEq ← tryCongrEq? qLemFull Q .fast true then
          pure (ctx.mkEntailsTrans pLem qLemFull Q he0 (ctx.mkEntailsOfEq qLemFull Q hEq))
        else if let some qIn := qBupd? then
          let stB ← saveState
          if !isB && (← try withTransparency .reducible (isDefEq qLem qIn) catch _ => pure false) then
            pure (ctx.mkEntailsTrans pLem qLem Q he0 (ctx.mkApp ``IpmLogic.bupd_intro #[qLem]))
          else
            restoreState stB
            if !isB && (← cappedDefEq qLem qIn) then
              pure (ctx.mkEntailsTrans pLem qLem Q he0 (ctx.mkApp ``IpmLogic.bupd_intro #[qLem]))
            else
              restoreState stB
              if ← cappedDefEq qLemFull Q then pure he0
              else throwError "sl_apply: conclusion `{qLemFull}` does not match goal `{Q}`"
        else
          if ← cappedDefEq qLemFull Q then pure he0
          else throwError "sl_apply: conclusion `{qLemFull}` does not match goal `{Q}`"
    let some (props, data) ← resolveInstAndCollectProps mvars bis
      | throwError "sl_apply: failed to synthesize typeclass instance for lemma"
    let allProps := extraProps ++ props.toArray
    let allData := extraData ++ data.toArray
    -- Preserve `|==>` directly when `Q = |==> qIn` (including `abbrev`s), or via fast `ElimBupd Q`.
    -- Defer the expensive `wpBlockTerm` `blockAbsorbsBupd` fallback until a plain run leaves a
    -- spatial residual.
    let applyPlain : MetaM MVarId := do
      let prf2 := ctx.mkApp ``EnvsEntails.conseq_goal #[Δp, Δs, Q, pLem, he]
      let some (some gp2) ← applyExactOrOne? g prf2 false
        | throwError "sl_apply: failed to apply consequence rule"
      pure gp2
    let stPre ← saveState
    let (gPre, usedBupd) ← do
      if cfg.allowBupd then
        if let some qIn := qBupd? then
          let prfB := ctx.mkApp ``bupd_conseq_goal_bupd #[Δp, Δs, qIn, pLem, he]
          if let some (some gp) ← applyExactOrOne? g prfB false then pure (gp, true)
          else pure (← applyPlain, false)
        else if let some eb ← trySynthElimBupdFast? ctx Q then
          let prf := ctx.mkApp ``conseq_goal_bupd_elim #[Δp, Δs, pLem, Q, eb, he]
          if let some (some gp) ← applyExactOrOne? g prf false then pure (gp, true)
          else pure (← applyPlain, false)
        else pure (← applyPlain, false)
      else pure (← applyPlain, false)
    let res0 ← slAbductCore gPre cfg allProps allData (unpackFirst := false)
    let res ← do
      if cfg.allowBupd && !usedBupd && res0.ipmGoal?.isSome then
        if let some eb ← trySynthElimBupdFull? ctx Q then
          restoreState stPre
          let prf := ctx.mkApp ``conseq_goal_bupd_elim #[Δp, Δs, pLem, Q, eb, he]
          if let some (some gp) ← applyExactOrOne? g prf false then
            slAbductCore gp cfg allProps allData (unpackFirst := false)
          else
            slAbductCore (← applyPlain) cfg allProps allData (unpackFirst := false)
        else pure res0
      else pure res0
    return res.ipmGoal?.toList ++ res.pureGoals ++ res.witnessGoals

/-- Forward-apply `lemExpr : ∀ ..., P ⊢ Q` (or `P ⊢ |==> Q`) by automatically bi-abducting `P`
    from `Δp`/`Δs` (no manual `consuming [...]` list!) and unpacking `Q` into `Δs`. -/
def slHaveCore (g0 : MVarId) (lemExpr : Expr) (outName : String := "h")
    (cfg : SlConfig := {}) (unpackOut : Bool := true) : MetaM (List MVarId) := do
  let (g1, _) ← ensureIpmGoal g0
  let some g := (← unpackIpmCtxCore g1 cfg.allowBupd) | return []
  g.withContext do
    let some (ctx, Δp, Δs, G0) ← parseEnvsEntailsCtx? (← instantiateMVars (← g.getType))
      | throwError "sl_have: expected an IPM or entailment goal"
    let G := stripHeadLets (← instantiateMVars G0)
    let (mvars, bis, body) ← forallMetaTelescopeReducing (← inferType lemExpr)
    let some (pLem, qLem, isB) ← parseEntailsOrBupd? ctx body
      | throwError "sl_have: lemma must conclude in `P ⊢ Q` (got `{body}`)"
    let he := mkAppN lemExpr mvars
    let (extraProps, extraData) ← collectTermMVars lemExpr
    let some (props, data) ← resolveInstAndCollectProps mvars bis
      | throwError "sl_have: failed to synthesize typeclass instance"
    let allProps := extraProps ++ props.toArray
    let allData := extraData ++ data.toArray
    let applyHavePlain : MetaM MVarId := do
      let prf2 := ctx.mkApp ``sl_have_plain #[Δp, Δs, pLem, qLem, G, he]
      let some (some gs2) ← applyExactOrOne? g prf2 false
        | throwError "sl_have: failed to apply `sl_have_plain`"
      pure gs2
    let stHave ← saveState
    let (gStep, usedBupd) ← do
      if isB then
        let some eb ← trySynthElimBupdFull? ctx G
          | throwError "sl_have: goal does not satisfy `ElimBupd` for view-shift lemma"
        let prf := ctx.mkApp ``sl_have_bupd #[Δp, Δs, pLem, qLem, G, eb, he]
        let some (some gs) ← applyExactOrOne? g prf false
          | throwError "sl_have: failed to apply `sl_have_bupd`"
        pure (gs, true)
      else if cfg.allowBupd then
        if let some eb ← trySynthElimBupdFast? ctx G then
          let prf := ctx.mkApp ``sl_have_plain_bupd #[Δp, Δs, pLem, qLem, G, eb, he]
          if let some (some gs) ← applyExactOrOne? g prf false then pure (gs, true)
          else pure (← applyHavePlain, false)
        else pure (← applyHavePlain, false)
      else pure (← applyHavePlain, false)
    let res0 ← slAbductCore gStep { cfg with introWands := false } allProps allData false
    let res ← do
      if !isB && cfg.allowBupd && !usedBupd then
        let needRetry ← match res0.ipmGoal? with
          | none => pure false
          | some gr => pure (← isOnlySlCont? gr).isNone
        if needRetry then
          if let some eb ← trySynthElimBupdFull? ctx G then
            restoreState stHave
            let prf := ctx.mkApp ``sl_have_plain_bupd #[Δp, Δs, pLem, qLem, G, eb, he]
            if let some (some gs) ← applyExactOrOne? g prf false then
              slAbductCore gs { cfg with introWands := false } allProps allData false
            else
              slAbductCore (← applyHavePlain) { cfg with introWands := false } allProps allData false
          else pure res0
        else pure res0
      else pure res0
    let contGoals ← match res.ipmGoal? with
      | none => pure []
      | some gr =>
        match ← stripSlCont? gr with
        | none => pure [gr] -- partial residual of `P` remains visible!
        | some gWand =>
          gWand.withContext do
            let some (c2, dp2, ds2, _, qw) ← parseSlGoal? gWand | return [gWand]
            let some (qa, qb) := c2.isSepImp? qw | return [gWand]
            let nm ← freshName dp2 ds2 outName
            let prf := c2.mkApp ``EnvsEntails.wand_intro_spatial #[mkStrLit nm, dp2, ds2, qa, qb]
            let some (some gIn) ← applyExactOrOne? gWand prf false | return [gWand]
            if unpackOut then
              return (← unpackIpmCtxCore gIn true).toList
            else
              return [← canonIpmGoal gIn]
    if res.witnessGoals.isEmpty then
      return res.pureGoals ++ contGoals
    -- Place `natural` data MVars still appearing in `contGoals` (e.g. conclusion-only implicit
    -- arguments of `lemExpr`) after `contGoals` so subsequent tactics can unify them; keep explicit
    -- `?_` (`syntheticOpaque`) and non-dependent witness MVars before `contGoals`.
    let mut contMVs : Array MVarId := #[]
    for cg in contGoals do
      contMVs := contMVs ++ (← cg.withContext do
        let mut acc ← getMVars (← cg.getType)
        for d in (← getLCtx) do
          if !d.isImplementationDetail && d.type.hasExprMVar then
            acc := acc ++ (← getMVars d.type)
        pure acc)
    let mut witBefore : List MVarId := []
    let mut witAfter : List MVarId := []
    for wm in res.witnessGoals do
      let decl ← wm.getDecl
      if decl.kind matches .natural && contMVs.contains wm then
        witAfter := witAfter ++ [wm]
      else
        witBefore := witBefore ++ [wm]
    return res.pureGoals ++ witBefore ++ contGoals ++ witAfter

/-! ## 6. User-Facing Tactics -/

/-- Enter IPM if needed and unpack `emp`, `∗`, `⌜φ⌝`, `∃ₛ`, `□`, and `|==>` in `Δs`. -/
elab "sl_unpack" : tactic => do
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  replaceMainGoal (← unpackIpmCtxCore g true).toList

/-- Partial-progress Diaframe framing inside IPM (no all-or-nothing rollback, no `∨ₛ` backtrack). -/
syntax (name := slFrameTac) "sl_frame" (" [" term,* "]")? : tactic
elab_rules : tactic
  | `(tactic| sl_frame $[ [ $[$hs],* ] ]?) => do
    let (unfs, lems) ← match hs with
      | some ts => elabSlHints ts
      | none => pure (#[], #[])
    let cfg : SlConfig := {
      allowBacktrack := false, introWands := false,
      extraUnfolds := unfs, extraLemmas := lems
    }
    let res ← slAbductCore (← getMainGoal) cfg
    replaceMainGoal (res.ipmGoal?.toList ++ res.pureGoals ++ res.witnessGoals)

/-- Full Diaframe-style separation-logic automation: enters IPM, unpacks `Δs`, peels `∃ₛ`,
    bi-abducts memory (affine match, carve, reclaim, coalesce), restores wands, unfolds/splits/
    merges `@[sl_*]` predicates on demand, and discharges pure goals with `auto_pure`. -/
syntax (name := slAutoTac) "sl_auto" (" [" term,* "]")? : tactic
elab_rules : tactic
  | `(tactic| sl_auto $[ [ $[$hs],* ] ]?) => do
    let (unfs, lems) ← match hs with
      | some ts => elabSlHints ts
      | none => pure (#[], #[])
    let cfg : SlConfig := { extraUnfolds := unfs, extraLemmas := lems }
    let res ← slAbductCore (← getMainGoal) cfg
    replaceMainGoal (res.ipmGoal?.toList ++ res.pureGoals ++ res.witnessGoals)

/-- Closing variant of `sl_auto` (enables SMT fallback on pure goals; fails if any goal remains). -/
syntax (name := slAutoBangTac) "sl_auto!" (" [" term,* "]")? : tactic
elab_rules : tactic
  | `(tactic| sl_auto! $[ [ $[$hs],* ] ]?) => do
    let (unfs, lems) ← match hs with
      | some ts => elabSlHints ts
      | none => pure (#[], #[])
    let cfg : SlConfig := { useSmt := true, extraUnfolds := unfs, extraLemmas := lems }
    let res ← slAbductCore (← getMainGoal) cfg
    let gs := res.ipmGoal?.toList ++ res.pureGoals ++ res.witnessGoals
    if !gs.isEmpty then
      replaceMainGoal gs
      let msg := MessageData.joinSep (gs.take 3 |>.map MessageData.ofGoal) m!"\n\n"
      throwError "sl_auto!: {gs.length} goal(s) remain:\n{msg}"
    replaceMainGoal []

/-- Backward-apply `h : ∀ ..., P ⊢ Q` (with `|==>` absorption and argument congruence) and run
    `sl_auto` on `P` and `h`'s `Prop` premises. -/
syntax (name := slApplyTac) "sl_apply " term (" with " "[" term,* "]")? : tactic
elab_rules : tactic
  | `(tactic| sl_apply $e:term $[with [ $[$hs],* ]]?) => withMainContext do
    let lem ← elabTerm e none
    let (unfs, lems) ← match hs with
      | some ts => elabSlHints ts
      | none => pure (#[], #[])
    let gs ← slApplyCore (← getMainGoal) lem { extraUnfolds := unfs, extraLemmas := lems }
    replaceMainGoal gs

/-- Optional binder name (`h` or `_`) for `sl_have` and `sl_pack`. -/
syntax slBindName := ident <|> "_"

private def parseSlBindName (stx? : Option (TSyntax ``slBindName)) (dflt : String) : String :=
  match stx? with
  | some s =>
    match s with
    | `(slBindName| $id:ident) => id.getId.eraseMacroScopes.toString
    | _ => dflt
  | none => dflt

/-- Forward-apply `h : ∀ ..., P ⊢ Q` (or `P ⊢ |==> Q`) by automatically bi-abducting `P` from
    `Δp`/`Δs` and unpacking `Q` into `Δs`. -/
syntax (name := slHaveTac) "sl_have " (atomic(slBindName " := "))? term (" with " "[" term,* "]")? : tactic
elab_rules : tactic
  | `(tactic| sl_have $[$nm:slBindName :=]? $e:term $[with [ $[$hs],* ]]?) => withMainContext do
    let outNm := parseSlBindName nm "h"
    let lem ← elabTerm e none
    let (unfs, lems) ← match hs with
      | some ts => elabSlHints ts
      | none => pure (#[], #[])
    let gs ← slHaveCore (← getMainGoal) lem outNm { extraUnfolds := unfs, extraLemmas := lems } true
    replaceMainGoal gs

/-- Pack a spatial predicate `P` by bi-abducting its unfolded definition from `Δp`/`Δs` and
    storing the packed `P` as a single leaf in `Δs`. -/
syntax (name := slPackTac) "sl_pack " (atomic(slBindName " := "))? term (" with " "[" term,* "]")? : tactic
elab_rules : tactic
  | `(tactic| sl_pack $[$nm:slBindName :=]? $p:term $[with [ $[$hs],* ]]?) => withMainContext do
    let outNm := parseSlBindName nm "hpack"
    let (g, _) ← ensureIpmGoal (← getMainGoal)
    let some (ctx, _, _, _) ← g.withContext do parseEnvsEntailsCtx? (← g.getType)
      | throwError "sl_pack: expected an IPM goal"
    let pExpr ← g.withContext (elabTerm p (some ctx.propTy))
    let (unfs0, lems) ← match hs with
      | some ts => elabSlHints ts
      | none => pure (#[], #[])
    let unfs := match pExpr.consumeMData.getAppFn.constName? with
      | some cn => if unfs0.contains cn then unfs0 else unfs0.push cn
      | none => unfs0
    let reflLem := ctx.mkEntailsRefl pExpr
    let gs ← slHaveCore g reflLem outNm { extraUnfolds := unfs, extraLemmas := lems } false
    replaceMainGoal gs

end ProofLib.Core.Auto.SL
