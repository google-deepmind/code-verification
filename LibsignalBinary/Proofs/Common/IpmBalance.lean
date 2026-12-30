/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.IPM.Core
public meta import ProofLib.Core.V5.MidProg.IpmBridge

/-!
# O(1)-Proof Balanced IPM Environment Rebalancing & Fast `v5_ipm_do`

`ProofLib.Core.V5.MidProg.IpmBridge.v5WithProgEntails` re-enters IPM via `startCore` (emitting
`O(N)` `elim_spatial_sepConj` + `Env.mkNode` + `pull_node_right_empty` steps) and then calls
`restoreIpmLeafNames`, which invokes `renameHypCore` once per leaf on a left-skewed `Env` tree
(`O(N^2)` `Env.pull_node_left` applications per `v5_ipm_do` call, up to 500k+ `Expr` nodes in a
single theorem).

Because `Env.interp` ignores leaf names and is associative with `Env.empty` unit via
`Env.interp_flattenLeft`, stripping leaf names and flattening both sides proves
`eRaw.interp = Δs.interp` in a single definitional `rfl` check while simultaneously dropping
`emp` leaves, restoring saved user hypothesis names, and building a height-`⌈log₂ N⌉` balanced
binary `Env` tree (`0` `elim_spatial_sepConj`, `0` `pull_node_left`, `0` `renameHypCore`).

Importing and `open scoped LibsignalBinary.Proofs.Common.IpmBalance` provides:
- `ipm_balance`: rebalance `Δp` and `Δs` in-place in one `rfl` step.
- scoped elaborator override for `v5_ipm_do <tac>` (reusing `ProofLib.Core.V5`'s existing
  `v5_ipm_do` syntax node so exported macros like `rd_step_ops` still elaborate cleanly in
  downstream files without `IpmBalance` open): drop-in replacement using direct `rfl` balanced
  re-entry with transparent fallback to `startCore` + `rebalanceAndRestoreIpm`.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Common.IpmBalance

open AtomSep.IPM (Env IpmLogic EnvsEntails IsPersistent)

public section

/-- Erase leaf names from an IPM `Env` tree while preserving its exact leaf order and shape. -/
@[expose] def stripEnvNames {Prop_ : Type} : Env Prop_ → Env Prop_
  | .empty => .empty
  | .leaf _ P => .leaf "" P
  | .node l r => .node (stripEnvNames l) (stripEnvNames r)

theorem interp_stripEnvNames {Prop_ : Type} [L : IpmLogic Prop_] (e : Env Prop_) :
    (stripEnvNames e).interp = e.interp := by
  induction e with
  | empty => rfl
  | leaf _ _ => rfl
  | node l r ihl ihr => simp [stripEnvNames, Env.interp, ihl, ihr]

/-- Any two `Env` trees with identical non-empty in-order proposition sequences (ignoring leaf names
    and parenthesization) have equal interpretations, verifiable by `rfl` on `flattenLeft`. -/
theorem interp_eq_of_flattenLeft_stripEnvNames {Prop_ : Type} [L : IpmLogic Prop_]
    {e₁ e₂ : Env Prop_}
    (h : Env.flattenLeft .empty (stripEnvNames e₁) = Env.flattenLeft .empty (stripEnvNames e₂)) :
    e₁.interp = e₂.interp := by
  have h1 := Env.interp_flattenLeft (L := L) .empty (stripEnvNames e₁)
  have h2 := Env.interp_flattenLeft (L := L) .empty (stripEnvNames e₂)
  rw [h] at h1
  have h3 : L.sepConj L.emp (stripEnvNames e₁).interp =
      L.sepConj L.emp (stripEnvNames e₂).interp := h1.symm.trans h2
  simp only [L.emp_sepConj, interp_stripEnvNames] at h3
  exact h3

/-- Simultaneously rename leaves and rebalance both `Δp` and `Δs` in an `EnvsEntails` goal via
    a single definitional `rfl` check on `Env.flattenLeft .empty (stripEnvNames ·)`. -/
theorem envsEntails_rebalance_and_rename {Prop_ : Type} [L : IpmLogic Prop_]
    {Δp Δp' Δs Δs' : Env Prop_} {Q : Prop_}
    (hp : Env.flattenLeft .empty (stripEnvNames Δp) = Env.flattenLeft .empty (stripEnvNames Δp'))
    (hs : Env.flattenLeft .empty (stripEnvNames Δs) = Env.flattenLeft .empty (stripEnvNames Δs'))
    (h : EnvsEntails Δp' Δs' Q) : EnvsEntails Δp Δs Q := by
  unfold EnvsEntails at h ⊢
  rw [interp_eq_of_flattenLeft_stripEnvNames hp, interp_eq_of_flattenLeft_stripEnvNames hs]
  exact h

/-- Direct `O(1)`-proof entry from `P ⊢ Q` into `EnvsEntails .empty Δs Q` (zero `elim_spatial_sepConj`). -/
theorem envsEntails_enter_direct_empty {Prop_ : Type} [L : IpmLogic Prop_]
    {P Q : Prop_} {eRaw Δs : Env Prop_}
    (hRaw : eRaw.interp = P)
    (hFlat : Env.flattenLeft .empty (stripEnvNames eRaw) = Env.flattenLeft .empty (stripEnvNames Δs))
    (h : EnvsEntails .empty Δs Q) : L.Entails P Q := by
  unfold EnvsEntails at h
  rw [← hRaw, interp_eq_of_flattenLeft_stripEnvNames hFlat]
  simpa [Env.interp, L.pers_emp, L.emp_sepConj] using h

/-- Direct `O(1)`-proof entry from `P₀ ∗ P' ⊢ Q` (with `[IsPersistent P₀]`) into
    `EnvsEntails (.leaf n₀ P₀) Δs Q`. -/
theorem envsEntails_enter_direct_pers_leaf {Prop_ : Type} [L : IpmLogic Prop_]
    {P Q P₀ : Prop_} [hp0 : IsPersistent P₀] {n₀ : String} {eRaw Δs : Env Prop_}
    (hRaw : L.sepConj P₀ eRaw.interp = P)
    (hFlat : Env.flattenLeft .empty (stripEnvNames eRaw) = Env.flattenLeft .empty (stripEnvNames Δs))
    (h : EnvsEntails (.leaf n₀ P₀) Δs Q) : L.Entails P Q := by
  unfold EnvsEntails at h
  rw [← hRaw, interp_eq_of_flattenLeft_stripEnvNames hFlat]
  simpa [Env.interp, L.pers_eq_self P₀ hp0.persistent] using h

/-- Direct `O(1)`-proof entry from `□ P_p ∗ P_s ⊢ Q` into `EnvsEntails Δp Δs Q`. -/
theorem envsEntails_enter_direct_pers_box {Prop_ : Type} [L : IpmLogic Prop_]
    {P Q : Prop_} {eRawP Δp eRawS Δs : Env Prop_}
    (hRaw : L.sepConj (L.pers eRawP.interp) eRawS.interp = P)
    (hFlatP : Env.flattenLeft .empty (stripEnvNames eRawP) = Env.flattenLeft .empty (stripEnvNames Δp))
    (hFlatS : Env.flattenLeft .empty (stripEnvNames eRawS) = Env.flattenLeft .empty (stripEnvNames Δs))
    (h : EnvsEntails Δp Δs Q) : L.Entails P Q := by
  unfold EnvsEntails at h
  rw [← hRaw, interp_eq_of_flattenLeft_stripEnvNames hFlatP, interp_eq_of_flattenLeft_stripEnvNames hFlatS]
  exact h

end

public meta section

open Lean Meta Elab Tactic
open AtomSep.IPM.Engine (IpmCtx parseEnvsEntailsCtx?)
open AtomSep.IPM.CoreOps (startCore)
open ProofLib.Core.V5 (isIpmGoal v5ExitIpmClean restoreConcreteEntailsGoal extractProgEntails?)

/-- Collect all `(name, propExpr)` leaves of a concrete `Env` tree in left-to-right order.
    Returns `none` if the tree contains any opaque/variable sub-expression. -/
private partial def collectConcreteEnvLeaves? (envExpr : Expr) :
    MetaM (Option (Array (String × Expr))) := do
  let e ← whnfR envExpr
  if e.isAppOfArity ``Env.empty 1 then
    return some #[]
  else if e.isAppOfArity ``Env.leaf 3 then
    let nm := match (← whnfR (e.getArg! 1)) with
      | .lit (.strVal s) => s
      | _ => ""
    return some #[(nm, e.getArg! 2)]
  else if e.isAppOfArity ``Env.node 3 then
    let some l ← collectConcreteEnvLeaves? (e.getArg! 1) | return none
    let some r ← collectConcreteEnvLeaves? (e.getArg! 2) | return none
    return some (l ++ r)
  else
    return none

/-- Build a height-balanced binary `Env` tree from `leaves[lo:hi]` preserving exact in-order sequence. -/
private partial def buildBalancedEnv (ctx : IpmCtx) (leaves : Array (String × Expr))
    (lo hi : Nat) : Expr :=
  if hi ≤ lo then
    ctx.mkEnvEmpty
  else if lo + 1 == hi then
    let (nm, p) := leaves[lo]!
    ctx.mkEnvLeaf (mkStrLit nm) p
  else
    let mid := (lo + hi) / 2
    ctx.mkEnvNode (buildBalancedEnv ctx leaves lo mid) (buildBalancedEnv ctx leaves mid hi)

/-- Collect `(name, propExpr)` leaves (skipping unnamed) for name-restoration lookup. -/
private partial def collectSavedNames (envExpr : Expr) : MetaM (Array (String × Expr)) := do
  let e ← whnfR envExpr
  if e.isAppOfArity ``Env.leaf 3 then
    let nm := match (← whnfR (e.getArg! 1)) with
      | .lit (.strVal s) => s
      | _ => ""
    return if nm.isEmpty then #[] else #[(nm, e.getArg! 2)]
  else if e.isAppOfArity ``Env.node 3 then
    return (← collectSavedNames (e.getArg! 1)) ++ (← collectSavedNames (e.getArg! 2))
  else
    return #[]

/-- Pure mirror of `AtomSep.IPM.Engine.freshName`. -/
private def pickFreshStr (used : Std.HashSet String) (base : String) : String :=
  if !used.contains base then base
  else Id.run do
    for i in [1:2048] do
      let cand := s!"{base}{i}"
      if !used.contains cand then return cand
    return s!"{base}_fresh"

/-- Parse a `sepConj`/`emp` expression into `(eRaw, autoNamedLeaves)` where `eRaw.interp ≡ e` by
    `rfl` and `autoNamedLeaves` assigns the exact same `H`/`H1`/`H11` auto-names as
    `AtomSep.IPM.Engine.autoSplitSpatial`. Returns `none` if any leaf is `⌜_⌝`, `∃ₛ`, `□`, `|==>`,
    or `IsPersistent` so `startCore` handles special forms identically. -/
private partial def parseSepTreeAutoNamed? (ctx : IpmCtx) (e : Expr) (hName : String)
    (used : Std.HashSet String) :
    MetaM (Option (Expr × Array (String × Expr) × Std.HashSet String)) := do
  let e ← instantiateMVars e
  if ctx.isEmp e then
    return some (ctx.mkEnvEmpty, #[], used.erase hName)
  if let some (a, b) := ctx.isSepConj? e then
    let u0 := used.erase hName
    let n1 := pickFreshStr u0 hName
    let u1 := u0.insert n1
    let n2 := pickFreshStr u1 hName
    let u2 := u1.insert n2
    let some (ea, la, u3) ← parseSepTreeAutoNamed? ctx a n1 u2 | return none
    let some (eb, lb, u4) ← parseSepTreeAutoNamed? ctx b n2 u3 | return none
    return some (ctx.mkEnvNode ea eb, la ++ lb, u4)
  if (ctx.isPure? e).isSome || (ctx.isSepExists? e).isSome ||
     (ctx.isPers? e).isSome || (ctx.isBupd? e).isSome then
    return none
  if (← synthInstance? (mkApp3 (mkConst ``IsPersistent) ctx.propTy ctx.inst e)).isSome then
    return none
  return some (ctx.mkEnvLeaf (mkStrLit "") e, #[(hName, e)], used)

/-- Parse a persistent-side `sepConj`/`emp` expression (allowing persistent atoms). -/
private partial def parsePersTreeAutoNamed? (ctx : IpmCtx) (e : Expr) (hName : String)
    (used : Std.HashSet String) :
    MetaM (Option (Expr × Array (String × Expr) × Std.HashSet String)) := do
  let e ← instantiateMVars e
  if ctx.isEmp e then
    return some (ctx.mkEnvEmpty, #[], used.erase hName)
  if let some (a, b) := ctx.isSepConj? e then
    let u0 := used.erase hName
    let n1 := pickFreshStr u0 hName
    let u1 := u0.insert n1
    let n2 := pickFreshStr u1 hName
    let u2 := u1.insert n2
    let some (ea, la, u3) ← parsePersTreeAutoNamed? ctx a n1 u2 | return none
    let some (eb, lb, u4) ← parsePersTreeAutoNamed? ctx b n2 u3 | return none
    return some (ctx.mkEnvNode ea eb, la ++ lb, u4)
  if (ctx.isPure? e).isSome || (ctx.isSepExists? e).isSome ||
     (ctx.isPers? e).isSome || (ctx.isBupd? e).isSome then
    return none
  return some (ctx.mkEnvLeaf (mkStrLit "") e, #[(hName, e)], used)

/-- Replace auto-names with matching saved user names (preserving exact `autoSplitSpatial`
    auto-names for unmatched newly-created leaves). -/
private def restoreAutoNamedLeaves (leaves : Array (String × Expr))
    (saved : Array (String × Expr)) (used0 : Std.HashSet String) :
    MetaM (Array (String × Expr) × Std.HashSet String) := do
  let mut u := used0
  let mut out : Array (String × Expr) := #[]
  for (autoName, prop) in leaves do
    let mut picked := autoName
    for (origName, origProp) in saved do
      if u.contains origName then continue
      if ← withTransparency .reducible (isDefEq prop origProp) then
        picked := origName
        u := u.insert origName
        break
    out := out.push (picked, prop)
  return (out, u)

/-- Rename leaves against `saved` (when non-empty) and rebalance both `Δp` and `Δs` in one
    `envsEntails_rebalance_and_rename rfl rfl` step. -/
def rebalanceAndRestoreIpm (mvarId : MVarId) (saved : Array (String × Expr)) :
    TacticM MVarId := do
  let some (ctx, Δp, Δs, Q) ← mvarId.withContext do
    parseEnvsEntailsCtx? (← instantiateMVars (← mvarId.getType))
    | return mvarId
  let dpLeaves? ← mvarId.withContext (collectConcreteEnvLeaves? Δp)
  let dsLeaves? ← mvarId.withContext (collectConcreteEnvLeaves? Δs)
  let mut used : Std.HashSet String := {}
  let renameArr (arr : Array (String × Expr)) (used0 : Std.HashSet String) :
      MetaM (Array (String × Expr) × Std.HashSet String) := do
    if saved.isEmpty then
      return (arr, used0)
    let mut u := used0
    let mut out : Array (String × Expr) := #[]
    for (curName, curProp) in arr do
      let mut picked := curName
      for (origName, origProp) in saved do
        if u.contains origName then continue
        if ← withTransparency .reducible (isDefEq curProp origProp) then
          picked := origName
          u := u.insert origName
          break
      out := out.push (picked, curProp)
    return (out, u)
  let (dpNew, used1) ← mvarId.withContext do
    match dpLeaves? with
    | some arr =>
      let (arr', u') ← renameArr arr used
      return (buildBalancedEnv ctx arr' 0 arr'.size, u')
    | none => return (Δp, used)
  let (dsNew, _) ← mvarId.withContext do
    match dsLeaves? with
    | some arr =>
      let (arr', u') ← renameArr arr used1
      return (buildBalancedEnv ctx arr' 0 arr'.size, u')
    | none => return (Δs, used1)
  if dpNew == Δp && dsNew == Δs then
    return mvarId
  let st ← saveState
  try
    let newGoalTy := ctx.mkApp ``EnvsEntails #[dpNew, dsNew, Q]
    let g' ← mvarId.withContext (mkFreshExprSyntheticOpaqueMVar newGoalTy)
    let flatP := mkApp2 (mkConst ``Env.flattenLeft) ctx.propTy
      (mkApp (mkConst ``Env.empty) ctx.propTy)
    let lhsP := mkApp flatP (mkApp2 (mkConst ``stripEnvNames) ctx.propTy Δp)
    let lhsS := mkApp flatP (mkApp2 (mkConst ``stripEnvNames) ctx.propTy Δs)
    let hp ← mvarId.withContext (mkEqRefl lhsP)
    let hs ← mvarId.withContext (mkEqRefl lhsS)
    let pf := mkAppN (mkConst ``envsEntails_rebalance_and_rename)
      #[ctx.propTy, ctx.inst, Δp, dpNew, Δs, dsNew, Q, hp, hs, g']
    mvarId.assign pf
    return g'.mvarId!
  catch _ =>
    restoreState st
    return mvarId

/-- Try direct `O(1)`-proof balanced re-entry from `P ⊢ Q` into `EnvsEntails Δp Δs Q` without
    invoking `startCore`'s `O(N)` `elim_spatial_sepConj` loop. Returns `none` to fall back to
    `startCore` + `rebalanceAndRestoreIpm` whenever `P` contains pure/existential/bupd forms. -/
private def tryEnterBalancedDirect? (ctx : IpmCtx) (g : MVarId) (savedNames : Array (String × Expr)) :
    TacticM (Option MVarId) := do
  let st ← saveState
  try
    let some (_, lhs, rhs) ← g.withContext do
      extractProgEntails? (← instantiateMVars (← g.getType))
      | return none
    let flatBase := mkApp2 (mkConst ``Env.flattenLeft) ctx.propTy
      (mkApp (mkConst ``Env.empty) ctx.propTy)
    -- Case 1: `□ P_p ∗ P_s ⊢ Q` or `P₀ ∗ P_s ⊢ Q` with `[IsPersistent P₀]`
    if let some (pL, pR) := ctx.isSepConj? lhs then
      let uInit : Std.HashSet String := ({} : Std.HashSet String).insert "H" |>.insert "H1"
      if let some pInner := ctx.isPers? pL then
        if let (some (eRawP, leavesP, _), some (eRawS, leavesS, _)) ← g.withContext do
            match ← parsePersTreeAutoNamed? ctx pInner "H" uInit with
            | some (ep, lp, up) => return (some (ep, lp, up), ← parseSepTreeAutoNamed? ctx pR "H1" up)
            | none => return (none, none) then
          let (namedP, u1) ← g.withContext (restoreAutoNamedLeaves leavesP savedNames {})
          let (namedS, _) ← g.withContext (restoreAutoNamedLeaves leavesS savedNames u1)
          let dpNew := buildBalancedEnv ctx namedP 0 namedP.size
          let dsNew := buildBalancedEnv ctx namedS 0 namedS.size
          let newGoalTy := ctx.mkApp ``EnvsEntails #[dpNew, dsNew, rhs]
          let g' ← g.withContext (mkFreshExprSyntheticOpaqueMVar newGoalTy)
          let hRaw ← g.withContext (mkEqRefl lhs)
          let hFlatP ← g.withContext (mkEqRefl (mkApp flatBase (mkApp2 (mkConst ``stripEnvNames) ctx.propTy eRawP)))
          let hFlatS ← g.withContext (mkEqRefl (mkApp flatBase (mkApp2 (mkConst ``stripEnvNames) ctx.propTy eRawS)))
          let pf := mkAppN (mkConst ``envsEntails_enter_direct_pers_box)
            #[ctx.propTy, ctx.inst, lhs, rhs, eRawP, dpNew, eRawS, dsNew, hRaw, hFlatP, hFlatS, g']
          if ← g.withContext (isDefEq (← inferType pf) (← g.getType)) then
            g.assign pf
            return some g'.mvarId!
      else
        let persInst? ← g.withContext do
          synthInstance? (mkApp3 (mkConst ``IsPersistent) ctx.propTy ctx.inst pL)
        if let some persInst := persInst? then
          if let some (eRawS, leavesS, _) ← g.withContext (parseSepTreeAutoNamed? ctx pR "H1" uInit) then
            let (namedP, u1) ← g.withContext (restoreAutoNamedLeaves #[("H", pL)] savedNames {})
            let (namedS, _) ← g.withContext (restoreAutoNamedLeaves leavesS savedNames u1)
            let (n0, _) := namedP[0]!
            let dpNew := ctx.mkEnvLeaf (mkStrLit n0) pL
            let dsNew := buildBalancedEnv ctx namedS 0 namedS.size
            let newGoalTy := ctx.mkApp ``EnvsEntails #[dpNew, dsNew, rhs]
            let g' ← g.withContext (mkFreshExprSyntheticOpaqueMVar newGoalTy)
            let hRaw ← g.withContext (mkEqRefl lhs)
            let hFlatS ← g.withContext (mkEqRefl (mkApp flatBase (mkApp2 (mkConst ``stripEnvNames) ctx.propTy eRawS)))
            let pf := mkAppN (mkConst ``envsEntails_enter_direct_pers_leaf)
              #[ctx.propTy, ctx.inst, lhs, rhs, pL, persInst, mkStrLit n0, eRawS, dsNew, hRaw, hFlatS, g']
            if ← g.withContext (isDefEq (← inferType pf) (← g.getType)) then
              g.assign pf
              return some g'.mvarId!
    -- Case 2: plain spatial tree `P ⊢ Q` (`Δp = .empty`)
    if let some (eRawS, leavesS, _) ← g.withContext (parseSepTreeAutoNamed? ctx lhs "H" (({} : Std.HashSet String).insert "H")) then
      let (namedS, _) ← g.withContext (restoreAutoNamedLeaves leavesS savedNames {})
      let dpNew := ctx.mkEnvEmpty
      let dsNew := buildBalancedEnv ctx namedS 0 namedS.size
      let newGoalTy := ctx.mkApp ``EnvsEntails #[dpNew, dsNew, rhs]
      let g' ← g.withContext (mkFreshExprSyntheticOpaqueMVar newGoalTy)
      let hRaw ← g.withContext (mkEqRefl lhs)
      let hFlatS ← g.withContext (mkEqRefl (mkApp flatBase (mkApp2 (mkConst ``stripEnvNames) ctx.propTy eRawS)))
      let pf := mkAppN (mkConst ``envsEntails_enter_direct_empty)
        #[ctx.propTy, ctx.inst, lhs, rhs, eRawS, dsNew, hRaw, hFlatS, g']
      if ← g.withContext (isDefEq (← inferType pf) (← g.getType)) then
        g.assign pf
        return some g'.mvarId!
    restoreState st
    return none
  catch _ =>
    restoreState st
    return none

/-- Rebalance `Δp` and `Δs` in the current `EnvsEntails` IPM goal into height-`⌈log₂ N⌉`
    binary trees in one `rfl` step. -/
scoped elab "ipm_balance" : tactic => do
  let g0 ← getMainGoal
  let g1 ← rebalanceAndRestoreIpm g0 #[]
  replaceMainGoal [g1]

/-- Drop-in balanced replacement for `v5_ipm_do`: exits IPM, runs `tac`, and re-enters IPM with
    restored hypothesis names and height-balanced `Δp`/`Δs` in one `rfl` step. -/
def v5WithProgEntailsBalanced (action : TacticM Unit) : TacticM Unit := do
  let g0 ← getMainGoal
  let otherGoals := (← getGoals).tail!
  let wasIpm ← isIpmGoal g0
  if !wasIpm then
    setGoals [g0]
    action
    restoreConcreteEntailsGoal
    setGoals ((← getGoals) ++ otherGoals)
    return
  let some (ctx0, Δp0, Δs0, _) ← g0.withContext do
    parseEnvsEntailsCtx? (← instantiateMVars (← g0.getType))
    | setGoals [g0]; action; restoreConcreteEntailsGoal; setGoals ((← getGoals) ++ otherGoals); return
  let savedNames ← g0.withContext do
    return (← collectSavedNames Δp0) ++ (← collectSavedNames Δs0)
  let gPlain ← v5ExitIpmClean g0
  setGoals [gPlain]
  action
  restoreConcreteEntailsGoal
  let curGoals ← getGoals
  let mut newGoals : List MVarId := []
  for g in curGoals do
    let isEnt ← g.withContext do
      let ty ← instantiateMVars (← g.getType)
      return (← extractProgEntails? ty).isSome && (← parseEnvsEntailsCtx? ty).isNone
    if isEnt then
      if let some gDirect ← tryEnterBalancedDirect? ctx0 g savedNames then
        newGoals := newGoals ++ [gDirect]
      else
        let started ← startCore g none
        for sg in started do
          newGoals := newGoals ++ [← rebalanceAndRestoreIpm sg savedNames]
    else
      newGoals := newGoals ++ [g]
  setGoals (newGoals ++ otherGoals)

-- Override the elaborator for `ProofLib.Core.V5`'s existing `v5_ipm_do` syntax (without
-- declaring a separate syntax kind) so public macros expanded under `open scoped IpmBalance`
-- (e.g. `rd_step_ops`, `mdp_step_ops`, `hs_step_ops`) still elaborate cleanly in downstream
-- modules that do not import/open `IpmBalance`.
scoped elab_rules : tactic
  | `(tactic| v5_ipm_do $tac:tacticSeq) =>
      v5WithProgEntailsBalanced (evalTactic tac)

end
