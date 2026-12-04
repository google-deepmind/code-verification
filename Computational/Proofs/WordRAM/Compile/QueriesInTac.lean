/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean -- shake: keep
public import Computational.Proofs.WordRAM.Compile.CompCompileOn  -- proof-setup: allow-public-import

/-!
# A structural tactic for `QueriesIn` (`QueriesInTac`)

Untrusted. `qin_tac` proves goals `QueriesIn U cm` by walking the (static) `Comp` syntax of `cm`:
it unfolds definitions / `let`s at the head of `cm`, splits `And`, closes `True`, and handles
Lean-level `if`/`dite` (on run-time-independent but possibly symbolic conditions, e.g. setup
counts) by proving *both* branches (`qin_ite` / `qin_dite`). Registered "lift" lemmas (`qin_lift`
attribute-free: passed as a list of names) are tried before unfolding. The leftover goals are the
per-query-node tag obligations `U g` (closed afterwards, e.g. by `decide`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.QueriesInTac

open OracleSpec
open _root_.ReductionDsl (Sig Ty Ops Comp Iface)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)

section Lemmas

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

theorem qin_ite {U : I.Tag → Prop} {Γ : List (Ty S)} {t : Ty S} {c : Prop} [inst : Decidable c]
    {a b : Comp O I Γ t} (ha : QueriesIn U a) (hb : QueriesIn U b) :
    QueriesIn U (if c then a else b) := by
  cases inst with
  | isTrue _ => exact ha
  | isFalse _ => exact hb

theorem qin_dite {U : I.Tag → Prop} {Γ : List (Ty S)} {t : Ty S} {c : Prop} [inst : Decidable c]
    {a : c → Comp O I Γ t} {b : ¬c → Comp O I Γ t} (ha : ∀ h, QueriesIn U (a h))
    (hb : ∀ h, QueriesIn U (b h)) : QueriesIn U (if h : c then a h else b h) := by
  cases inst with
  | isTrue h => exact ha h
  | isFalse h => exact hb h

/-- An `ite` between two comp-valued functions, applied to an argument. -/
theorem qin_ite_app {U : I.Tag → Prop} {Γ : List (Ty S)} {t : Ty S} {α : Sort _} {c : Prop}
    [inst : Decidable c] {f g : α → Comp O I Γ t} {x : α} (ha : QueriesIn U (f x))
    (hb : QueriesIn U (g x)) : QueriesIn U ((if c then f else g) x) := by
  cases inst with
  | isTrue _ => exact ha
  | isFalse _ => exact hb

variable {U : I.Tag → Prop}

theorem qin_ret {Γ : List (Ty S)} {t : Ty S} (e : ReductionDsl.Expr O Γ t) :
    QueriesIn U (Comp.ret (I := I) e) := trivial
theorem qin_bind {Γ : List (Ty S)} {a b : Ty S} {c : Comp O I Γ a} {k : Comp O I (a :: Γ) b}
    (h1 : QueriesIn U c) (h2 : QueriesIn U k) : QueriesIn U (Comp.bind c k) := ⟨h1, h2⟩
theorem qin_ite' {Γ : List (Ty S)} {t : Ty S} {e : ReductionDsl.Expr O Γ .bool}
    {c d : Comp O I Γ t} (h1 : QueriesIn U c) (h2 : QueriesIn U d) :
    QueriesIn U (Comp.ite e c d) := ⟨h1, h2⟩
theorem qin_caseOpt {Γ : List (Ty S)} {t u : Ty S} {e : ReductionDsl.Expr O Γ (.opt t)}
    {n : Comp O I Γ u} {s : Comp O I (t :: Γ) u} (h1 : QueriesIn U n) (h2 : QueriesIn U s) :
    QueriesIn U (Comp.caseOpt e n s) := ⟨h1, h2⟩
theorem qin_caseSum {Γ : List (Ty S)} {t u v : Ty S} {e : ReductionDsl.Expr O Γ (.sum t u)}
    {l : Comp O I (t :: Γ) v} {r : Comp O I (u :: Γ) v} (h1 : QueriesIn U l)
    (h2 : QueriesIn U r) : QueriesIn U (Comp.caseSum e l r) := ⟨h1, h2⟩
theorem qin_sample {Γ : List (Ty S)} {s : I.smp.Samp} {e : ReductionDsl.Expr O Γ (I.smp.sDom s)} :
    QueriesIn U (Comp.sample (I := I) s e) := trivial
theorem qin_query {Γ : List (Ty S)} {g : I.Tag} {e : ReductionDsl.Expr O Γ (I.dom g)}
    (h : U g) : QueriesIn U (Comp.query g e) := h
theorem qin_iter {Γ : List (Ty S)} {t : Ty S} {n : Nat} {e : ReductionDsl.Expr O Γ t}
    {body : Comp O I (t :: Γ) t} (h : QueriesIn U body) : QueriesIn U (Comp.iter n e body) := h
theorem qin_findM {Γ : List (Ty S)} {t : Ty S} {K : Nat} {l : ReductionDsl.Expr O Γ (.list t)}
    {p : Comp O I (t :: Γ) .bool} (h : QueriesIn U p) : QueriesIn U (Comp.findM K l p) := h
theorem qin_anyM {Γ : List (Ty S)} {t : Ty S} {K : Nat} {l : ReductionDsl.Expr O Γ (.list t)}
    {p : Comp O I (t :: Γ) .bool} (h : QueriesIn U p) : QueriesIn U (Comp.anyM K l p) := h
theorem qin_mapM {Γ : List (Ty S)} {t u : Ty S} {K : Nat} {l : ReductionDsl.Expr O Γ (.list t)}
    {f : Comp O I (t :: Γ) u} (h : QueriesIn U f) : QueriesIn U (Comp.mapM K l f) := h
theorem qin_consumeFirstM {Γ : List (Ty S)} {t : Ty S} {K : Nat}
    {l : ReductionDsl.Expr O Γ (.list t)} {p : Comp O I (t :: Γ) .bool}
    {mk : ReductionDsl.Expr O (t :: Γ) t} (h : QueriesIn U p) :
    QueriesIn U (Comp.consumeFirstM K l p mk) := h
theorem qin_foldM {Γ : List (Ty S)} {t u : Ty S} {K : Nat} {l : ReductionDsl.Expr O Γ (.list t)}
    {z : ReductionDsl.Expr O Γ u} {f : Comp O I (t :: u :: Γ) u} (h : QueriesIn U f) :
    QueriesIn U (Comp.foldM K l z f) := h

end Lemmas

open Lean Meta Elab Tactic

@[expose] meta def isCtorName (n : Name) : MetaM Bool := do
  match (← getEnv).find? n with
  | some (.ctorInfo _) => return true
  | _ => return false

/-- Apply a lift lemma whose conclusion is `QueriesIn U (f a₁ … aₙ)` to the goal
`QueriesIn U (f b₁ … bₙ)` by *argument-wise* unification (avoids expensive whole-term `isDefEq`
on context indices such as `embedCtx Γ`). Returns the new (hypothesis) goals. -/
@[expose] meta def tryLiftLemmas (g : MVarId) (t cm : Expr) (lemmas : List Name) :
    MetaM (Option (List MVarId)) := do
  for l in lemmas do
    let s ← saveState
    try
      let e ← mkConstWithFreshMVarLevels l
      let (mvs, _, concl) ← forallMetaTelescopeReducing (← inferType e)
      unless concl.isAppOf ``QueriesIn do throwError "not QueriesIn"
      let cmL := concl.appArg!
      unless cmL.getAppFn.constName? == cm.getAppFn.constName? do throwError "head"
      unless cmL.getAppNumArgs == cm.getAppNumArgs do throwError "arity"
      for (a, b) in cmL.getAppArgs.zip cm.getAppArgs do
        unless ← isDefEq a b do throwError "arg"
      for (a, b) in concl.appFn!.getAppArgs.zip t.appFn!.getAppArgs do
        unless ← isDefEq a b do throwError "qarg"
      g.assign (mkAppN e mvs)
      let mut gs : List MVarId := []
      for mv in mvs do
        if !(← mv.mvarId!.isAssigned) then gs := gs ++ [mv.mvarId!]
      return some gs
    catch _ =>
      restoreState s
  return none

/-- The `qin_*` lemma for a `Comp` constructor. -/
@[expose] meta def ctorLemmaFor (n : Name) : Option Name :=
  match n with
  | ``Comp.ret => some ``qin_ret
  | ``Comp.bind => some ``qin_bind
  | ``Comp.ite => some ``qin_ite'
  | ``Comp.caseOpt => some ``qin_caseOpt
  | ``Comp.caseSum => some ``qin_caseSum
  | ``Comp.sample => some ``qin_sample
  | ``Comp.query => some ``qin_query
  | ``Comp.iter => some ``qin_iter
  | ``Comp.findM => some ``qin_findM
  | ``Comp.anyM => some ``qin_anyM
  | ``Comp.mapM => some ``qin_mapM
  | ``Comp.consumeFirstM => some ``qin_consumeFirstM
  | ``Comp.foldM => some ``qin_foldM
  | _ => none

/-- Walker context: lift lemmas, the root local context, and a goal cache (goals whose type
mentions only root free variables are proved once, by a root-context metavariable). -/
meta structure QinCtx where
  lemmas : List Name
  root : LocalContext
  rootInsts : LocalInstances
  cache : IO.Ref (Std.HashMap Expr MVarId)

/-- The structural walker. Returns the goals it could not close. -/
@[expose] meta partial def qinGo (cx : QinCtx) (g : MVarId) : MetaM (List MVarId) := do
  let t0 ← instantiateMVars (← g.getType)
  -- goal cache
  let g ← if t0.hasAnyFVar (fun f => !cx.root.contains f) then pure g else
    match (← cx.cache.get).get? t0 with
    | some m =>
      g.assign (mkMVar m)
      return []
    | none =>
      let m ← withLCtx cx.root cx.rootInsts (mkFreshExprMVar t0)
      g.assign m
      cx.cache.modify (·.insert t0 m.mvarId!)
      pure m.mvarId!
  let walk (gs : List MVarId) : MetaM (List MVarId) := do
    let mut acc : List MVarId := []
    for g' in gs do
      if !(← g'.isAssigned) then acc := acc ++ (← qinGo cx g')
    return acc
  let t ← whnfR t0
  if t.isAppOfArity ``True 0 then
    g.assign (mkConst ``True.intro)
    return []
  if t.isForall then
    let (_, g') ← g.intro1
    return ← qinGo cx g'
  if t.isAppOfArity ``And 2 then
    return ← walk (← g.apply (mkConst ``And.intro))
  if t.isAppOf ``QueriesIn then
    let cm := t.appArg!
    let cm' ← whnfCore cm
    let g ← if cm' == cm then pure g else g.replaceTargetDefEq ((mkApp t.appFn! cm'))
    let t := mkApp t.appFn! cm'
    match cm'.getAppFn with
    | .const n _ =>
      if ← isCtorName n then
        let some lem := ctorLemmaFor n | return [g]
        if let some gs ← tryLiftLemmas g t cm' [lem] then return ← walk gs
        let s ← saveState
        try
          return ← walk (← g.apply (← mkConstWithFreshMVarLevels lem))
        catch _ =>
          restoreState s
          return [g]
      if n == ``ite && cm'.getAppNumArgs == 6 then
        return ← walk (← g.apply (← mkConstWithFreshMVarLevels ``qin_ite_app))
      if n == ``ite then
        return ← walk (← g.apply (← mkConstWithFreshMVarLevels ``qin_ite))
      if n == ``dite then
        return ← walk (← g.apply (← mkConstWithFreshMVarLevels ``qin_dite))
      if let some gs ← tryLiftLemmas g t cm' cx.lemmas then
        return ← walk gs
      if (← getEnv).contains (n ++ `_sunfold) || (← getEnv).contains (n ++ `_unary) then
        return [g]
      match ← unfoldDefinition? cm' with
      | some cm'' =>
        let g ← g.replaceTargetDefEq ((mkApp t.appFn! cm''))
        return ← qinGo cx g
      | none => return [g]
    | _ => return [g]
  return [g]

/-- `qin_tac [l₁, …]`: structural `QueriesIn` walker (see module doc); leaves the unsolved
goals (tag obligations and any stuck nodes). -/
syntax (name := qinTac) "qin_tac" ("[" ident,* "]")? : tactic

@[expose, tactic qinTac] meta def evalQinTac : Tactic := fun stx => do
  let o := stx[1]
  let lemmas : List Name ← if o.getNumArgs = 0 then pure [] else
    o[1].getSepArgs.toList.mapM fun i => realizeGlobalConstNoOverloadWithInfo i
  let g ← getMainGoal
  let cache ← IO.mkRef {}
  let gs ← g.withContext do
    qinGo { lemmas, root := ← getLCtx, rootInsts := ← getLocalInstances, cache } g
  -- drop duplicates (cached goals are shared)
  let mut out : List MVarId := []
  for g' in gs do
    if !(← g'.isAssigned) && !out.contains g' then out := out ++ [g']
  replaceMainGoal out

end Computational.Proofs.WordRAM.Compile.QueriesInTac
