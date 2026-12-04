/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import Computational.Proofs.WordRAM.Compile.NatRangeUnif  -- proof-setup: allow-public-import

/-!
# Target normalizers for Auth arm leaves (`AuthCkArmNorm`)

Untrusted. Definitional target normalizers (`ck_optNorm`, `ck_varNorm`), context hygiene
(`ck_clearLitLB`, `ck_dedup`, `ck_headIn`), and `max` resolution (`ck_maxResL`,
`ck_shpMax_base_fst`, `ck_max_add`).
-/

public section

namespace Computational.Proofs.WordRAM.Compile.AuthCkArmNorm

open Lean Meta Elab Tactic

/-- `v` as a `Var.succ`/`Var.zero` numeral (by `whnfD` at each step). -/
@[expose] meta partial def ckNormVar (v : Expr) : MetaM Expr := do
  let v ← whnfD v
  if v.isAppOfArity ``_root_.ReductionDsl.Var.succ 5 then
    return mkApp v.appFn! (← ckNormVar v.appArg!)
  else if v.isAppOfArity ``_root_.ReductionDsl.Var.zero 3 then return v
  else throwError "ckNormVar: not a Var numeral"

@[expose] meta partial def ckEvalGet (ε v : Expr) : Option Expr :=
  if !ε.isAppOfArity ``Computational.Proofs.WordRAM.Compile.NatRange.AEnv.cons 5 then none
  else if v.isAppOfArity ``_root_.ReductionDsl.Var.zero 3 then some (ε.getArg! 3)
  else if v.isAppOfArity ``_root_.ReductionDsl.Var.succ 5 then ckEvalGet ε.appArg! v.appArg!
  else none

/-- The value of a `caseOpt` binder entry `have this := (aExpr w H ε (.var v)).1; this` when `ε.get v`
evaluates (else `none`); a `Shp.unif` value is retyped at the binder type. -/
@[expose] meta def ckOptEntry? (e : Expr) : MetaM (Option Expr) := do
  let (ty, val) ← match e with
    | .letE _ ty val (.bvar 0) _ => pure (ty, val)
    | _ =>
      if e.isAppOfArity ``letFun 4 && (e.getArg! 3).isLambda && (e.getArg! 3).bindingBody! == .bvar 0 then
        pure (e.getArg! 0, e.getArg! 2)
      else return none
  unless val.isAppOfArity ``Prod.fst 3 do return none
  let ae := val.getArg! 2
  unless ae.isAppOf ``Computational.Proofs.WordRAM.Compile.NatRange.aExpr && ae.getAppNumArgs ≥ 2 do return none
  let ex := ae.appArg!
  let εx := ae.appFn!.appArg!
  unless ex.isAppOfArity ``_root_.ReductionDsl.Expr.var 5 do return none
  let v ← try ckNormVar ex.appArg! catch _ => return none
  let some ent := ckEvalGet εx v | return none
  let ty ← whnfR ty
  if ent.isAppOfArity ``Computational.Proofs.WordRAM.Compile.NatRangeUnif.Shp.unif 5 &&
      ty.isAppOfArity ``Computational.Proofs.WordRAM.Compile.NatRange.Shp 2 then
    return some (mkApp ent.appFn! ty.appArg!)
  return some ent

/-- Replace every `caseOpt` binder entry of the target by its value (innermost first). -/
elab "ck_optNorm" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let n ← IO.mkRef 0
  let t' ← Meta.transform t (post := fun e => do
    match ← ckOptEntry? e with
    | some r => n.modify (· + 1); return .done r
    | none => return .continue)
  if (← n.get) == 0 then throwError "ck_optNorm: no caseOpt binder entry"
  replaceMainGoal [← g.replaceTargetDefEq t']

/-- Bring every `Expr.var v` index of the target to a `Var` numeral (a definitional `change`). -/
elab "ck_varNorm" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let n ← IO.mkRef 0
  let t' ← Meta.transform t (post := fun e => do
    if e.isAppOfArity ``_root_.ReductionDsl.Expr.var 5 && !e.hasLooseBVars then
      let v := e.appArg!
      unless v.isAppOfArity ``_root_.ReductionDsl.Var.zero 3 || v.isAppOfArity ``_root_.ReductionDsl.Var.succ 5 do
        if let some v' ← (try some <$> ckNormVar v catch _ => pure none) then
          n.modify (· + 1); return .done (mkApp e.appFn! v')
    return .continue)
  if (← n.get) == 0 then throwError "ck_varNorm: nothing to normalize"
  replaceMainGoal [← g.replaceTargetDefEq t']

/-- `ck_clearLitLB x`: clear every hypothesis `n ≤ x` with `n` a numeral `≥ 2^20`. -/
elab "ck_clearLitLB" x:ident : tactic => withMainContext do
  let xv ← getFVarId x
  let mut g ← getMainGoal
  let mut n := 0
  for d in (← getLCtx).decls.toArray.reverse do
    let some d := d | continue
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``LE.le 4 && (ty.getArg! 0).isConstOf ``Nat do continue
    unless (ty.getArg! 3).isFVarOf xv do continue
    let some k := (ty.getArg! 2).nat? | continue
    unless k ≥ 1048576 do continue
    try g ← g.clear d.fvarId; n := n + 1 catch _ => pure ()
  if n == 0 then throwError "ck_clearLitLB: nothing to clear"
  replaceMainGoal [g]

/-- The `Nat` `max` subterms of `e`, innermost first (each once). -/
@[expose] meta partial def ckMaxes (e : Expr) : Array Expr :=
  let rec go (e : Expr) (acc : Array Expr) : Array Expr :=
    let acc := match e with
      | .app f a => go a (go f acc)
      | .mdata _ b => go b acc
      | .proj _ _ b => go b acc
      | _ => acc
    if e.isAppOfArity ``Max.max 4 && (e.getArg! 0).isConstOf ``Nat && !e.hasLooseBVars &&
        !acc.contains e then acc.push e else acc
  go e #[]

/-- `omega` proves `a ≤ b` with every hypothesis that mentions a `max` cleared first. -/
@[expose] meta def ckOmegaLeNoMax (a b : Expr) : TacticM (Option Expr) := do
  let hm ← mkFreshExprMVar (← mkAppM ``LE.le #[a, b])
  let mut g := hm.mvarId!
  for d in (← getLCtx).decls.toArray.reverse do
    let some d := d | continue
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless (ty.find? (·.isAppOfArity ``Max.max 4)).isSome do continue
    try g ← g.clear d.fvarId catch _ => pure ()
  try
    let gs ← Tactic.run g (Tactic.withoutRecover (evalTactic (← `(tactic| omega))))
    if gs.isEmpty then return some (← instantiateMVars hm) else return none
  catch _ => return none

/-- `ck_maxResL n`: resolve innermost `max a b` subterms using `ckOmegaLeNoMax` within `n` calls. -/
elab "ck_maxResL" n:num : tactic => withMainContext do
  let t0 ← instantiateMVars (← (← getMainGoal).getType)
  if t0.getUsedConstants.any (fun c => (`ReductionDsl.Comp).isPrefixOf c ||
      (`ReductionDsl.Expr).isPrefixOf c) then
    throwError "ck_maxResL: the target mentions a program term"
  let budget := n.getNat
  let mut failed : Std.HashSet Expr := {}
  let mut k := 0
  let mut calls := 0
  for _ in [0:64] do
    if calls ≥ budget then break
    let g ← getMainGoal
    let t ← instantiateMVars (← g.getType)
    let hasMax? := fun (x : Expr) => x.isAppOfArity ``Max.max 4
    let pick := (ckMaxes t).find? fun e => !failed.contains e &&
      !((e.getArg! 2).find? hasMax?).isSome && !((e.getArg! 3).find? hasMax?).isSome
    let some m := pick | break
    let a := m.getArg! 2; let b := m.getArg! 3
    calls := calls + 1
    let eq? ← match ← g.withContext (ckOmegaLeNoMax a b) with
      | some h => pure (some (← mkAppM ``Nat.max_eq_right #[h]))
      | none =>
        calls := calls + 1
        match ← g.withContext (ckOmegaLeNoMax b a) with
        | some h => pure (some (← mkAppM ``Nat.max_eq_left #[h]))
        | none => pure none
    match eq? with
    | none => failed := failed.insert m
    | some eq =>
      let r ← g.rewrite t eq
      replaceMainGoal ((← g.replaceTargetEq r.eNew r.eqProof) :: r.mvarIds)
      k := k + 1
  if k == 0 then throwError "ck_maxResL: no max resolved"

/-- `ck_dedup`: clear every duplicate hypothesis. -/
elab "ck_dedup" : tactic => withMainContext do
  let g ← getMainGoal
  let mut seen : Std.HashSet Expr := {}
  let mut dups : Array FVarId := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if seen.contains t then dups := dups.push d.fvarId
    else seen := seen.insert t
  if dups.isEmpty then throwError "ck_dedup: no duplicate hypothesis"
  replaceMainGoal [← g.tryClearMany dups]

/-- `ck_headIn l`: succeeds iff the target has a closed subterm matching `l`'s LHS head & arity. -/
elab "ck_headIn " l:ident : tactic => withMainContext do
  let c ← resolveGlobalConstNoOverload l
  let (_, _, ty) ← forallMetaTelescopeReducing (← getConstInfo c).type
  let some (_, lhs, _) := ty.eq? | throwError "ck_headIn: not an equation"
  let lhs ← instantiateMVars lhs
  let hi := lhs.toHeadIndex; let na := lhs.headNumArgs
  let t ← instantiateMVars (← getMainTarget)
  unless (t.find? fun e => !e.hasLooseBVars && e.headNumArgs == na && e.toHeadIndex == hi).isSome do
    throwError "ck_headIn: no candidate subterm"

/-- The level of a base-type `Shp.max`. -/
theorem ck_shpMax_base_fst {S : _root_.ReductionDsl.Sig} {b : S.Base}
    (x y : Computational.Proofs.WordRAM.Compile.NatRange.Shp (_root_.ReductionDsl.Ty.base b)) :
    (show Nat × Nat from Computational.Proofs.WordRAM.Compile.NatRange.Shp.max (.base b) x y).1 =
      max (show Nat × Nat from x).1 (show Nat × Nat from y).1 := rfl

/-- Push a constant summand into a `max`. -/
theorem ck_max_add (a b c : ℕ) : max a b + c = max (a + c) (b + c) :=
  (Nat.add_max_add_right a b c).symm

end Computational.Proofs.WordRAM.Compile.AuthCkArmNorm
