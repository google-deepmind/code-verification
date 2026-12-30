/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean.Elab.Tactic.Omega
public meta import Lean.Meta.Tactic.Assumption
public meta import Lean.Meta.Tactic.Refl

/-!
# Pruned-Context `omega` Tactic (`PmOmega`)

**Not trusted.** Provides the `pm_omega` finishing tactic, which closes linear integer/natural
arithmetic goals in large Word-RAM and reduction-DSL proof contexts by trying `omega` on
progressively wider syntactic slices of the local context (ground goal, subset-FVar hypotheses,
rare-FVar hypotheses, 1-hop / 2-hop overlapping arithmetic hypotheses excluding RAM state terms,
all non-RAM arithmetic hypotheses, all arithmetic hypotheses, zeta-unfolding `assumption`/`refl`,
and finally the full local context). Every proof term is produced by Lean's standard `assumption`,
`refl`, or `Lean.Elab.Tactic.Omega.omega` and checked by the Lean kernel.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PmOmega

private meta def isNatLikeType (ty : Lean.Expr) : Bool :=
  let h := ty.cleanupAnnotations.getAppFn
  h.isConstOf ``Nat || h.isConstOf ``Int || h.isConstOf ``Fin

private meta partial def isArithProp (ty : Lean.Expr) : Bool :=
  let ty := ty.cleanupAnnotations
  let h := ty.getAppFn
  if h.isConstOf ``Eq || h.isConstOf ``Ne || h.isConstOf ``LE.le ||
     h.isConstOf ``LT.lt || h.isConstOf ``GE.ge || h.isConstOf ``GT.gt then
    let args := ty.getAppArgs
    args.size >= 1 && isNatLikeType args[0]!
  else if h.isConstOf ``Not then
    let args := ty.getAppArgs
    args.size == 1 && isArithProp args[0]!
  else if h.isConstOf ``And || h.isConstOf ``Or then
    let args := ty.getAppArgs
    args.size == 2 && (isArithProp args[0]! || isArithProp args[1]!)
  else false

private meta def hasRamAccess (e : Lean.Expr) : Bool :=
  (e.find? fun t => match t with
    | .const n _ => let s := n.getString!; s == "mem" || s == "regs" || s == "update"
    | _ => false).isSome

private meta def hasFinRef (e : Lean.Expr) : Bool :=
  (e.find? fun t => match t with
    | .const n _ => n == ``Fin
    | _ => false).isSome

private meta def fvarsOverlap (a b : Lean.FVarIdSet) : Bool :=
  a.any fun fv => b.contains fv

private meta def fvarsSubset (a b : Lean.FVarIdSet) : Bool :=
  a.all fun fv => b.contains fv

/-- Core meta-level implementation of `pm_omega`, closing arithmetic goal `g` by trying `omega` on
progressively wider syntactic context slices before falling back to zeta-unfolding
`assumption`/`refl` and the full local context. -/
meta def pmOmegaCore (g : Lean.MVarId) : Lean.MetaM Unit := do
  let initTy ← Lean.instantiateMVars (← g.getType)
  let cleanTy := initTy.cleanupAnnotations
  if (← Lean.Meta.withConfig (fun c => { c with zetaDelta := false }) <| Lean.Meta.withReducible do
      let saved ← Lean.Meta.saveState
      try g.assumption; return true
      catch _ => saved.restore; return false) then
    return
  if (← Lean.Meta.withConfig (fun c => { c with zetaDelta := false }) <| Lean.Meta.withReducible do
      let saved ← Lean.Meta.saveState
      try g.refl; return true
      catch _ => saved.restore; return false) then
    return
  let saved0 ← Lean.Meta.saveState
  let isFalseGoal := cleanTy.isConstOf ``False
  let g1 ← if isFalseGoal then pure g else do
    let some g' ← g.falseOrByContra | return
    pure g'
  let solved ← g1.withContext do
    let type ← g1.getType
    let lctx ← Lean.getLCtx
    let tryFacts (facts : List Lean.Expr) : Lean.MetaM Bool := do
      let saved ← Lean.Meta.saveState
      try
        let g' ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar type
        Lean.Elab.Tactic.Omega.omega facts g'.mvarId! {}
        let prf ← Lean.instantiateMVars g'
        g1.assign prf
        return true
      catch _ =>
        saved.restore
        return false
    let mut negFVar? : Option Lean.FVarId := none
    if !isFalseGoal then
      for decl in lctx do
        if decl.isImplementationDetail then continue
        negFVar? := some decl.fvarId
    if let some negFVar := negFVar? then
      let negExpr := Lean.mkFVar negFVar
      if (← tryFacts [negExpr]) then return true
      let negTy ← Lean.instantiateMVars (← Lean.Meta.inferType negExpr)
      let goalRam := hasRamAccess negTy
      let goalFin := hasFinRef negTy
      let seed0 := (Lean.collectFVars {} negTy).fvarSet
      let mut cands : Array (Lean.Expr × Lean.FVarIdSet × Bool × Bool × Bool) := #[]
      for decl in lctx do
        if decl.isImplementationDetail || decl.fvarId == negFVar then continue
        let ty ← if decl.type.hasExprMVar then Lean.instantiateMVars decl.type else pure decl.type
        if !isArithProp ty then continue
        let fvs := (Lean.collectFVars {} ty).fvarSet
        let isAnd := ty.cleanupAnnotations.getAppFn.isConstOf ``And
        let isRam := hasRamAccess ty
        let isFin := hasFinRef ty
        cands := cands.push (decl.toExpr, fvs, !isAnd, !isRam, !isFin)
      let mut t1s : Array Lean.Expr := #[negExpr]
      let mut t1a : Array Lean.Expr := #[negExpr]
      let mut t1b : Array Lean.Expr := #[negExpr]
      let mut fvs1 := seed0
      for (e, fvs, nonAnd, nonRam, nonFin) in cands do
        if (nonRam || goalRam) && (nonFin || goalFin) && fvarsOverlap fvs seed0 then
          t1b := t1b.push e
          if nonAnd then
            t1a := t1a.push e
            if fvarsSubset fvs seed0 then t1s := t1s.push e
          fvs1 := fvs.foldl (init := fvs1) fun acc fv => acc.insert fv
      if t1a.size > 12 then
        if t1s.size > 1 && t1s.size < t1a.size && (← tryFacts t1s.toList) then return true
        let mut fvCounts : Std.HashMap Lean.FVarId Nat := {}
        for (_, fvs, _, _, _) in cands do
          for fv in fvs do
            if seed0.contains fv then
              fvCounts := fvCounts.insert fv ((fvCounts.getD fv 0) + 1)
        let mut rare4 : Lean.FVarIdSet := {}
        let mut rare8 : Lean.FVarIdSet := {}
        for fv in seed0 do
          let c := fvCounts.getD fv 0
          if c > 0 && c ≤ 4 then rare4 := rare4.insert fv
          if c > 0 && c ≤ 8 then rare8 := rare8.insert fv
        if !rare4.isEmpty then
          let mut t0a : Array Lean.Expr := #[negExpr]
          for (e, fvs, nonAnd, nonRam, nonFin) in cands do
            if (nonRam || goalRam) && (nonFin || goalFin) && nonAnd && fvarsOverlap fvs rare4 then
              t0a := t0a.push e
          if t0a.size > 1 && t0a.size < t1a.size && (← tryFacts t0a.toList) then return true
        if !rare8.isEmpty then
          let mut t0b : Array Lean.Expr := #[negExpr]
          for (e, fvs, _, nonRam, nonFin) in cands do
            if (nonRam || goalRam) && (nonFin || goalFin) && fvarsOverlap fvs rare8 then
              t0b := t0b.push e
          if t0b.size > 1 && t0b.size < t1b.size && (← tryFacts t0b.toList) then return true
      if t1a.size > 1 && (← tryFacts t1a.toList) then return true
      if t1b.size > t1a.size && (← tryFacts t1b.toList) then return true
      let mut t2 : Array Lean.Expr := #[negExpr]
      for (e, fvs, _, nonRam, nonFin) in cands do
        if (nonRam || goalRam) && (nonFin || goalFin) && fvarsOverlap fvs fvs1 then
          t2 := t2.push e
      if t2.size > t1b.size && (← tryFacts t2.toList) then return true
      let mut t3 : Array Lean.Expr := #[negExpr]
      for (e, _, _, nonRam, nonFin) in cands do
        if nonRam && (nonFin || goalFin) then t3 := t3.push e
      if t3.size > t2.size && (← tryFacts t3.toList) then return true
      let mut t4 : Array Lean.Expr := #[negExpr]
      for (e, _, _, _, _) in cands do
        t4 := t4.push e
      if (← tryFacts t4.toList) then return true
      return false
    else
      let mut t3 : Array Lean.Expr := #[]
      let mut t4 : Array Lean.Expr := #[]
      for decl in lctx do
        if decl.isImplementationDetail then continue
        let ty ← if decl.type.hasExprMVar then Lean.instantiateMVars decl.type else pure decl.type
        if !isArithProp ty then continue
        let e := decl.toExpr
        if !hasRamAccess ty then t3 := t3.push e
        t4 := t4.push e
      if t3.size > 0 && (← tryFacts t3.toList) then return true
      if t4.size > 0 && (← tryFacts t4.toList) then return true
      return false
  if solved then return
  saved0.restore
  if (← Lean.Meta.withReducibleAndInstances do
      let saved ← Lean.Meta.saveState
      try g.assumption; return true
      catch _ => saved.restore; return false) then
    return
  if (← Lean.Meta.withReducible do
      let saved ← Lean.Meta.saveState
      try g.refl; return true
      catch _ => saved.restore; return false) then
    return
  let g2 ← if isFalseGoal then pure g else do
    let some g' ← g.falseOrByContra | return
    pure g'
  g2.withContext do
    let type ← g2.getType
    let allHyps := (← Lean.getLocalHyps).toList
    let g' ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar type
    Lean.Elab.Tactic.Omega.omega allHyps g'.mvarId! {}
    let prf ← Lean.instantiateMVars g'
    g2.assign prf

/-- Context-pruned `omega` finishing tactic for large Word-RAM and reduction-DSL proof states. -/
elab "pm_omega" : tactic => Lean.Elab.Tactic.liftMetaFinishingTactic pmOmegaCore

end Computational.Proofs.WordRAM.Compile.PmOmega
