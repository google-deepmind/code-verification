/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.BV.Addr
public meta import Lean
public meta import ProofLib.Core.BV.Addr

/-!
# Unified Pure-Context Preprocessing & Bounded Probes (`ProofLib.Core.Auto.Solvers.PureCtx`)

- **Layer / Role**: Untrusted ISA-agnostic solver infrastructure (`ProofLibCoreAuto`, zero extra
  axioms).
- **Purpose**: Shared `LCtx` hygiene, `And`-flattening, relevance pruning, and message-safe
  heartbeat-capped speculative execution used across `bv_nat`, `byte_slice_solve`, `auto_pure`,
  the separation-logic bi-abductor, and the V5 stepper.
-/

set_option autoImplicit false

/-- Extensible simp set for domain-specific pure normalization lemmas used by `auto_pure` and
    `bv_nat`. Keep entries cheap, terminating, and free of spatial/WP unfolding. -/
register_simp_attr auto_pure_simp

/-- Pre-indexed simp set of built-in `BitVec ↔ Nat` / `Bool` / `List.length` lowering lemmas used
    internally by `bv_nat` (avoids rebuilding a `DiscrTree` on every `bv_nat` invocation). -/
register_simp_attr bv_nat_simp

public meta section

namespace ProofLib.Core.Auto

open Lean Meta Elab Tactic

/-- Run a `MetaM` action under an optional heartbeat budget (in `maxHeartbeats` option units,
    i.e. multiplied by `1000` to match `IO.getNumHeartbeats`), restoring both `Meta.SavedState`
    and `Core.MessageLog` on exception or `none`. -/
def withCappedMeta? {α : Type} (budgetOpt : Nat) (act : MetaM (Option α)) : MetaM (Option α) := do
  let st ← saveState
  let msgs ← Core.getMessageLog
  let outerCtx ← readThe Core.Context
  let cur ← IO.getNumHeartbeats
  let res? ←
    MonadRuntimeException.tryCatchRuntimeEx
      (try
        withTheReader Core.Context (fun ctx =>
          let cap := budgetOpt * 1000
          let rem :=
            if ctx.maxHeartbeats == 0 then cap
            else
              let used := cur - ctx.initHeartbeats
              if used >= ctx.maxHeartbeats then 1 else min cap (ctx.maxHeartbeats - used)
          { ctx with initHeartbeats := cur, maxHeartbeats := rem }) act
      catch _ => pure none)
      (fun ex => do
        if ex.isInterrupt then throw ex
        if outerCtx.maxHeartbeats != 0 then
          let now ← IO.getNumHeartbeats
          if now - outerCtx.initHeartbeats >= outerCtx.maxHeartbeats then
            throw ex
        return none)
  Core.setMessageLog msgs
  match res? with
  | some v => return some v
  | none =>
    restoreState st
    return none

/-- Run a `TacticM` action on a single `mvarId` inside `MetaM` under a heartbeat budget,
    returning `true` iff `act` closes all goals and assigns `mvarId`. Restores state on failure. -/
def tryCloseWithTactic (mvarId : MVarId) (budgetOpt : Nat) (act : TacticM Unit) : MetaM Bool := do
  let res ← withCappedMeta? budgetOpt do
    Core.setMessageLog {}
    let gs ← Lean.Elab.Term.TermElabM.run' <| Lean.Elab.Tactic.run mvarId act
    if (← Core.getMessageLog).hasErrors then return none
    if gs.isEmpty && (← mvarId.isAssigned) then
      let val ← instantiateMVars (mkMVar mvarId)
      if !val.hasSorry && !val.hasExprMVar then
        return some ()
    return none
  return res.isSome

/-- Run a `TacticM` action on `mvarId` inside `MetaM` under a heartbeat budget, returning
    `some remainingGoals` on success and `none` on failure (restoring state). -/
def tryRunTactic? (mvarId : MVarId) (budgetOpt : Nat) (act : TacticM Unit) :
    MetaM (Option (List MVarId)) :=
  withCappedMeta? budgetOpt do
    Core.setMessageLog {}
    let gs ← Lean.Elab.Term.TermElabM.run' <| Lean.Elab.Tactic.run mvarId act
    if (← Core.getMessageLog).hasErrors then return none
    let val ← instantiateMVars (mkMVar mvarId)
    if val.hasSorry then return none
    return some gs

/-- Run a `TacticM (Option α)` speculatively with a heartbeat cap, restoring state and messages
    on `none` or exception. -/
def withCappedTactic? {α : Type} (budgetOpt : Nat) (act : TacticM (Option α)) :
    TacticM (Option α) := do
  let st ← saveState
  let msgs ← Core.getMessageLog
  let cur ← IO.getNumHeartbeats
  try
    let res ← withTheReader Core.Context (fun ctx =>
      let cap := budgetOpt * 1000
      let rem :=
        if ctx.maxHeartbeats == 0 then cap
        else
          let used := cur - ctx.initHeartbeats
          if used >= ctx.maxHeartbeats then 1 else min cap (ctx.maxHeartbeats - used)
      { ctx with initHeartbeats := cur, maxHeartbeats := rem }) act
    Core.setMessageLog msgs
    match res with
    | some v => return some v
    | none =>
      restoreState st
      return none
  catch _ =>
    Core.setMessageLog msgs
    restoreState st
    return none

/-- Return `true` if `ty` mentions separation-logic, WP, IR, or ABI-contract constants that
    pure solvers (`omega`, `bv_nat`, `bv_smt`, `grind`) should never inspect.
    Unlike `Addr.hasSpatialDisqualifyingConst`, intentionally keeps pure V4/V5 value and
    identifier constants (`AllocaId`, `W`, `MemW`, `Val`, `evalCmpPred`, `evalOvfPred`,
    `evalAdc*`, `CmpPred`, `OvfPred`) so hypotheses about `ab 0` or `evalOvfPred` are preserved. -/
def isHeavyNonPureType (ty : Expr) : Bool :=
  (ty.find? fun e =>
    match e.constName? with
    | some nm =>
      let s := nm.toString
      s.startsWith "AtomSep.SepProp" ||
      s.startsWith "AtomSep.Entails" ||
      s.startsWith "AtomSep.sepConj" ||
      s.startsWith "AtomSep.bupd" ||
      s.startsWith "AtomSep.Reaches" ||
      s.startsWith "AtomSep.WpAt" ||
      s.startsWith "AtomSep.ExecAt" ||
      s.startsWith "AtomSep.IPM." ||
      s.startsWith "AtomSep.ABI.V2." ||
      s.startsWith "AtomSep.StackBelow" ||
      s.startsWith "AtomSep.CalleeSavedPreserved" ||
      s.startsWith "AtomSep.AbiSpec" ||
      s.startsWith "AtomSep.AbiCallOk" ||
      s.startsWith "AtomSep.MachineRegs." ||
      s.startsWith "AtomSep.SimdRegs." ||
      s.startsWith "AtomSep.ObjLink.CodeAtom" ||
      s.startsWith "AtomSep.ObjLink.ObjDataAtom" ||
      s.startsWith "AtomSep.ObjLink.RODataAtom" ||
      s.startsWith "AtomSep.ObjLink.RWDataAtom" ||
      s.startsWith "AtomSep.ObjLink.BssDataAtom" ||
      s.startsWith "AtomSep.ObjLink.LinkPlacement.veneerAt" ||
      s.startsWith "AtomSep.ObjLink.LinkPlacement.reloc" ||
      s.startsWith "AtomSep.ptsTo" ||
      s.startsWith "Arm64.Obj" ||
      s.startsWith "Arm64.Process" ||
      s.startsWith "VDec.IR." ||
      s.startsWith "VDec.Lift." ||
      s.startsWith "VDec.V2." ||
      s.startsWith "VDec.V4." ||
      s.startsWith "ProofLib.Core.V4." ||
      s.startsWith "ProofLib.Arm64.V4." ||
      s.startsWith "ProofLib.Arm64.V5." ||
      s == "ProofLib.V4.wpOps" ||
      s == "ProofLib.V4.wpOp" ||
      s == "ProofLib.V4.wpTerm" ||
      s == "ProofLib.V4.wpBlockTerm" ||
      s == "ProofLib.V4.wpFnTerm" ||
      s == "ProofLib.V4.uninitBupd" ||
      s == "ProofLib.V4.V4CallSpec" ||
      s == "ProofLib.V4.V4Arch" ||
      s == "ProofLib.V4.V4Fn" ||
      s == "ProofLib.V4.V4Block" ||
      s == "ProofLib.V4.Op" ||
      s == "ProofLib.V4.Term" ||
      s == "ProofLib.Core.V5.wpProgCall" ||
      s == "ProofLib.Core.V5.wpProgCallN" ||
      s == "ProofLib.Core.V5.MidProg" ||
      s == "ProofLib.Core.V5.MidSpecOk" ||
      s == "ProofLib.Core.V5.MidBlockCtx" ||
      s.endsWith ".FnSpecAt" ||
      s.endsWith ".AbiCallOk" ||
      s.endsWith ".CallSpec" ||
      s.endsWith ".SepProp" ||
      s.endsWith ".Entails" ||
      s.endsWith ".Reaches" ||
      s.endsWith ".hasCall" ||
      s.endsWith ".hasCallInd" ||
      s.endsWith ".calls"
    | none => false).isSome

/-- Strip leading `let` bindings and metadata without unfolding definitions. -/
partial def stripLets (e : Expr) : Expr :=
  match e.consumeMData with
  | .letE _ _ v b _ => stripLets (b.instantiate1 v)
  | e' => e'

/-- Collect flat `And` leaf `(name, type, proof)` triples from `prf : ty` up to `maxDepth`. -/
private partial def collectAndLeaves (base : Name) (ty prf : Expr) (depth : Nat)
    (acc : Array Hypothesis) : Array Hypothesis :=
  if depth == 0 then
    acc.push { userName := base, type := ty, value := prf }
  else
    let tyC := stripLets ty
    if tyC.isAppOfArity ``And 2 then
      let a := tyC.getArg! 0
      let b := tyC.getArg! 1
      let p1 := mkApp3 (mkConst ``And.left) a b prf
      let p2 := mkApp3 (mkConst ``And.right) a b prf
      let acc := collectAndLeaves base a p1 (depth - 1) acc
      collectAndLeaves base b p2 (depth - 1) acc
    else
      acc.push { userName := base, type := ty, value := prf }

/-- Flatten top-level pure `And` hypotheses in `mvarId`'s local context in a single batched
    `assertHypotheses` call, clearing the compound parents when nothing depends on them.
    Makes deeply nested tuple facts (`h.2.2.2.1`) immediately visible to `assumption` and `omega`. -/
def flattenAndHyps (mvarId : MVarId) (maxDepth : Nat := 32) (maxNew : Nat := 128) :
    MetaM MVarId := mvarId.withContext do
  let mut toAdd : Array Hypothesis := #[]
  let mut toClear : Array FVarId := #[]
  let lctx ← getLCtx
  for decl in lctx do
    if decl.isImplementationDetail || decl.isLet then continue
    if toAdd.size >= maxNew then break
    let ty := stripLets (← instantiateMVars decl.type)
    if ty.isAppOfArity ``And 2 && !isHeavyNonPureType ty then
      let leaves := collectAndLeaves decl.userName ty decl.toExpr maxDepth #[]
      if leaves.size > 1 then
        for lf in leaves do
          if !isHeavyNonPureType lf.type && !lf.type.consumeMData.isConstOf ``True then
            toAdd := toAdd.push lf
        toClear := toClear.push decl.fvarId
  if toAdd.isEmpty && toClear.isEmpty then
    return mvarId
  let (_, g1) ← mvarId.assertHypotheses toAdd
  g1.tryClearMany toClear

/-- Drop heavy separation-logic / WP / ABI-contract `Prop` hypotheses from `mvarId`. -/
def clearHeavyHyps (mvarId : MVarId) : MetaM MVarId := mvarId.withContext do
  let mut toClear : Array FVarId := #[]
  for decl in (← getLCtx) do
    if decl.isImplementationDetail || decl.isLet then continue
    let ty ← instantiateMVars decl.type
    if isHeavyNonPureType ty then
      if ← isProp ty then
        toClear := toClear.push decl.fvarId
  if toClear.isEmpty then return mvarId
  mvarId.tryClearMany toClear

/-- Bounded expression-size counter (returns `limit + 1` once `limit` is exceeded). -/
private partial def exprSizeBoundedPure (e : Expr) (limit : Nat) : Nat :=
  let rec go (e : Expr) (acc : Nat) : Nat :=
    if acc > limit then acc
    else
      let acc := acc + 1
      match e with
      | .app f a => go a (go f acc)
      | .lam _ t b _ => go b (go t acc)
      | .forallE _ t b _ => go b (go t acc)
      | .letE _ t v b _ => go b (go v (go t acc))
      | .mdata _ b => go b acc
      | .proj _ _ b => go b acc
      | _ => acc
  go e 0

/-- True when `ty` is an equality `v = rhs` or `lhs = v` where `v` is an `FVarId` in `active`.
    Returns the direct `FVarId`s on the other side. -/
private def matchDirectedPureDefEq? (ty : Expr) (active : FVarIdSet) :
    MetaM (Option (Array FVarId)) := do
  let c := ty.cleanupAnnotations
  unless c.isAppOfArity ``Eq 3 do return none
  let lhs := (c.getArg! 1).cleanupAnnotations
  let rhs := (c.getArg! 2).cleanupAnnotations
  if lhs.isFVar && active.contains lhs.fvarId! then
    return some (← AtomSep.BV.Addr.directFVars rhs)
  if rhs.isFVar && active.contains rhs.fvarId! && !lhs.isFVar then
    return some (← AtomSep.BV.Addr.directFVars lhs)
  return none

/-- True if `ty` is a `BitVec` equality `a = b` (deprioritized vs. `Nat`/`Int` bounds in wave 3a). -/
private def isPureBitVecEqProp (ty : Expr) : Bool :=
  let c := ty.cleanupAnnotations
  c.isAppOfArity ``Eq 3 && (c.getArg! 0).cleanupAnnotations.isAppOfArity ``BitVec 1

/-- `AllocaId`-safe BFS relevance pruner for pure goals. Mirrors `Addr.pruneRelevantBvContext`
    but filters candidates with `isHeavyNonPureType` (preserving pure V4/V5 constants such as
    `AllocaId`, `W`, `MemW`, `Val`, `evalCmpPred`, and `evalOvfPred`). -/
def pruneRelevantPureContext (mvarId : MVarId) (maxHyps : Nat := 48) (maxHops : Nat := 4) :
    MetaM (MVarId × Bool) := do
  let (keep, didDropProp) ← mvarId.withContext do
    let lctx ← getLCtx
    let tgt ← instantiateMVars (← mvarId.getType)
    let goalFVars ← AtomSep.BV.Addr.collectClosedFVars lctx #[tgt]
    let mut totalPureProps : Nat := 0
    let mut cands : Array (FVarId × Expr × Array FVarId) := #[]
    for decl in lctx do
      if decl.isImplementationDetail then continue
      let ty ← instantiateMVars decl.type
      if ← isProp ty then
        if !ty.isConstOf ``True && !isHeavyNonPureType ty then
          totalPureProps := totalPureProps + 1
          if !ty.hasExprMVar && exprSizeBoundedPure ty 800 ≤ 800 then
            let fvs ← AtomSep.BV.Addr.directFVars ty
            cands := cands.push (decl.fvarId, ty, fvs)

    let mut keep : FVarIdSet := {}
    let mut active := goalFVars

    -- Wave 1: Direct goal-cone subset props (including ground props with 0 FVars).
    for (fv, _, fvs) in cands do
      if keep.size < maxHyps && fvs.all (goalFVars.contains ·) then
        keep := keep.insert fv

    -- Wave 2: Directed definition-equality expansion (`v = rhs` / `lhs = v`, ≤ `maxHops` hops).
    for _ in [:maxHops] do
      let mut added := false
      for (_, ty, _) in cands do
        if let some rhsFvs ← matchDirectedPureDefEq? ty active then
          for fv in rhsFvs do
            if !active.contains fv then
              active := active.insert fv
              added := true
              if let some decl := lctx.find? fv then
                for fv2 in (← AtomSep.BV.Addr.directFVars decl.type) do
                  active := active.insert fv2
      if !added then break
    for (fv, _, fvs) in cands do
      if keep.size < maxHyps && !keep.contains fv && !fvs.isEmpty && fvs.all (active.contains ·) then
        keep := keep.insert fv

    -- Wave 3a: Transitive FVar-intersection prioritizing non-`BitVec`-equality props.
    for _ in [:maxHops] do
      let mut changed := false
      for (fv, ty, fvs) in cands do
        if keep.size < maxHyps && !keep.contains fv && !isPureBitVecEqProp ty &&
            fvs.any (active.contains ·) then
          keep := keep.insert fv
          changed := true
          for x in fvs do active := active.insert x
      if !changed || keep.size >= maxHyps then break

    -- Wave 3b: Transitive FVar-intersection over all remaining compact pure props.
    for _ in [:maxHops] do
      let mut changed := false
      for (fv, _, fvs) in cands do
        if keep.size < maxHyps && !keep.contains fv && fvs.any (active.contains ·) then
          keep := keep.insert fv
          changed := true
          for x in fvs do active := active.insert x
      if !changed || keep.size >= maxHyps then break

    return (keep, decide (keep.size < totalPureProps))
  let mvarPruned ← AtomSep.BV.Addr.pruneGoalContext mvarId keep
  return (mvarPruned, didDropProp)

/-- Prepare a pure goal for `omega` / `bv_nat` / `bv_smt`: clear heavy non-pure hypotheses,
    flatten pure `And` hypotheses, and optionally prune to the `AllocaId`-safe BFS relevance cone
    of the target. -/
def prepPureGoal (mvarId : MVarId) (pruneRelevant : Bool := true)
    (maxHyps : Nat := 48) (maxHops : Nat := 4) : MetaM MVarId := do
  let g ← clearHeavyHyps mvarId
  let g ← flattenAndHyps g
  if pruneRelevant then
    return (← pruneRelevantPureContext g maxHyps maxHops).1
  else
    return g

/-- Recursively split a goal `A ∧ B` into its conjunct subgoals (closing `True` leaves). -/
partial def splitAndGoal (mvarId : MVarId) (fuel : Nat := 32) : MetaM (List MVarId) := do
  if ← mvarId.isAssigned then return []
  if fuel == 0 then return [mvarId]
  mvarId.withContext do
    let ty := stripLets (← instantiateMVars (← mvarId.getType))
    if ty.isConstOf ``True then
      mvarId.assign (mkConst ``True.intro)
      return []
    if ty.isAppOfArity ``And 2 then
      let a := ty.getArg! 0
      let b := ty.getArg! 1
      let ma ← mkFreshExprSyntheticOpaqueMVar a
      let mb ← mkFreshExprSyntheticOpaqueMVar b
      mvarId.assign (mkApp4 (mkConst ``And.intro) a b ma mb)
      let ga ← splitAndGoal ma.mvarId! (fuel - 1)
      let gb ← splitAndGoal mb.mvarId! (fuel - 1)
      return ga ++ gb
    return [mvarId]

/-- Search `LCtx` (including inside nested `And` hypotheses without mutating `LCtx`) for a proof
    of `target` up to reducible definitional equality. -/
partial def findInAndHyp? (target ty prf : Expr) (depth : Nat := 32) : MetaM (Option Expr) := do
  let tyC := stripLets ty
  if tyC == target then return some prf
  if ← withTransparency .reducible (isDefEq tyC target) then
    return some prf
  if depth > 0 && tyC.isAppOfArity ``And 2 then
    let a := tyC.getArg! 0
    let b := tyC.getArg! 1
    if let some p ← findInAndHyp? target a (mkApp3 (mkConst ``And.left) a b prf) (depth - 1) then
      return some p
    if let some p ← findInAndHyp? target b (mkApp3 (mkConst ``And.right) a b prf) (depth - 1) then
      return some p
  return none

/-- Fast assumption check that also peels nested `And` hypotheses and handles symmetric `Eq`
    and `False` in `LCtx`, without calling `whnf` at default transparency. -/
def tryFastAssumption (mvarId : MVarId) : MetaM Bool := mvarId.withContext do
  let tgt := stripLets (← instantiateMVars (← mvarId.getType))
  if tgt.hasExprMVar then return false
  if tgt.isConstOf ``True then
    mvarId.assign (mkConst ``True.intro)
    return true
  if let some (_, lhs, rhs) := tgt.eq? then
    if lhs == rhs then
      mvarId.assign (← mkEqRefl lhs)
      return true
    let st ← saveState
    if ← (try withTransparency .reducible (isDefEq lhs rhs) catch _ => pure false) then
      mvarId.assign (← mkEqRefl lhs)
      return true
    restoreState st
  let symTgt? ← match tgt.eq? with
    | some (_, l, r) => pure (some (← mkEq r l))
    | none => pure none
  let falseE := mkConst ``False
  let tgtHeavy := isHeavyNonPureType tgt
  for decl in (← getLCtx) do
    if decl.isImplementationDetail then continue
    let dty ← instantiateMVars decl.type
    if !tgtHeavy && isHeavyNonPureType dty then continue
    if let some p ← findInAndHyp? tgt dty decl.toExpr then
      mvarId.assign p
      return true
    if let some stgt := symTgt? then
      if let some p ← findInAndHyp? stgt dty decl.toExpr then
        mvarId.assign (← mkEqSymm p)
        return true
    if let some pf ← findInAndHyp? falseE dty decl.toExpr then
      mvarId.assign (mkApp2 (mkConst ``False.elim [Level.zero]) tgt pf)
      return true
  -- Check for contradictory `b = true` / `b = false` or `p` / `¬ p` hypotheses in `LCtx`.
  let mut boolTrue : Array (Expr × Expr) := #[]
  let mut boolFalse : Array (Expr × Expr) := #[]
  for decl in (← getLCtx) do
    if decl.isImplementationDetail then continue
    let dty := stripLets (← instantiateMVars decl.type)
    if isHeavyNonPureType dty then continue
    if let some (eqTy, l0, r0) := dty.eq? then
      if eqTy.consumeMData.isConstOf ``Bool then
        let l := l0.consumeMData
        let r := r0.consumeMData
        if l.isConstOf ``Bool.true && r.isConstOf ``Bool.false then
          let pf := mkApp4 (mkConst ``Bool.noConfusion [Level.zero]) tgt
            (mkConst ``Bool.true) (mkConst ``Bool.false) decl.toExpr
          mvarId.assign pf; return true
        else if l.isConstOf ``Bool.false && r.isConstOf ``Bool.true then
          let pf := mkApp4 (mkConst ``Bool.noConfusion [Level.zero]) tgt
            (mkConst ``Bool.false) (mkConst ``Bool.true) decl.toExpr
          mvarId.assign pf; return true
        else if r.isConstOf ``Bool.true then
          boolTrue := boolTrue.push (l, decl.toExpr)
        else if l.isConstOf ``Bool.true then
          boolTrue := boolTrue.push (r, ← mkEqSymm decl.toExpr)
        else if r.isConstOf ``Bool.false then
          boolFalse := boolFalse.push (l, decl.toExpr)
        else if l.isConstOf ``Bool.false then
          boolFalse := boolFalse.push (r, ← mkEqSymm decl.toExpr)
  for (bt, pT) in boolTrue do
    for (bf, pF) in boolFalse do
      if bt == bf then
        let hTF ← mkEqTrans (← mkEqSymm pT) pF
        let pf := mkApp4 (mkConst ``Bool.noConfusion [Level.zero]) tgt
          (mkConst ``Bool.true) (mkConst ``Bool.false) hTF
        mvarId.assign pf
        return true
  return false

/-- If `mvarId` is a rigid MVar-pinning equality `?m = e` or `e = ?m` (where `?m` is a bare
    unassigned assignable metavariable and `e` contains no unassigned metavariables), assign
    `?m := e` and close `mvarId` with `Eq.refl`. Returns `true` iff pinned and closed. -/
def tryPinRigidEqMVar (mvarId : MVarId) : MetaM Bool := mvarId.withContext do
  if ← mvarId.isAssigned then return true
  let tgt := (← instantiateMVars (← mvarId.getType)).consumeMData
  let some (_, lhs0, rhs0) := tgt.eq? | return false
  let lhs := lhs0.consumeMData
  let rhs := rhs0.consumeMData
  let tryAssign (mvExpr valExpr : Expr) : MetaM Bool := do
    if !mvExpr.isMVar then return false
    if valExpr.hasExprMVar then return false
    let mvId := mvExpr.mvarId!
    if ← mvId.isAssigned then return false
    if !(← mvId.isAssignable) then return false
    let st ← saveState
    try
      if ← isDefEq mvExpr valExpr then
        mvarId.assign (← mkEqRefl valExpr)
        return true
      restoreState st
      return false
    catch _ =>
      restoreState st
      return false
  if ← tryAssign lhs rhs then return true
  if ← tryAssign rhs lhs then return true
  return false

/-- Return `true` if `e` contains a `BitVec` bitwise/shift/cast/insert operator where `bv_solve`
    is worth invoking after `bv_nat` fails. -/
def hasBitwiseOrBvOp (e : Expr) : Bool :=
  (e.find? fun x =>
    match x.constName? with
    | some ``HAnd.hAnd | some ``HOr.hOr | some ``HXor.hXor | some ``Complement.complement
    | some ``HShiftLeft.hShiftLeft | some ``HShiftRight.hShiftRight
    | some ``BitVec.sshiftRight | some ``BitVec.rotateLeft | some ``BitVec.rotateRight
    | some ``BitVec.extractLsb | some ``BitVec.extractLsb' | some ``BitVec.getLsbD
    | some ``BitVec.signExtend | some ``BitVec.append | some ``BitVec.msb
    | some ``BitVec.ofNat | some ``BitVec.toNat | some ``BitVec.setWidth
    | some ``BitVec.zeroExtend | some ``BitVec.truncate => true
    | some nm =>
      let s := nm.toString
      s == "ProofLib.V4.bvInsertBits" || s == "ProofLib.V4.bvClz" ||
      s == "ProofLib.V4.bvCtz" || s == "ProofLib.V4.bvRbit" ||
      s == "ProofLib.V4.bvBswap" || s == "ProofLib.V4.bvPopcnt"
    | none => false).isSome

/-- Return `true` if `e` contains a genuine bitwise/shift/rotate/extract/sign-extend/V4 bit-op
    beyond the linear `BitVec` casts (`ofNat`, `toNat`, `setWidth`, `zeroExtend`, `truncate`) that
    `bv_nat` already lowers directly. -/
def hasTrueBitwiseOp (e : Expr) : Bool :=
  (e.find? fun x =>
    match x.constName? with
    | some ``HAnd.hAnd | some ``HOr.hOr | some ``HXor.hXor | some ``Complement.complement
    | some ``HShiftLeft.hShiftLeft | some ``HShiftRight.hShiftRight
    | some ``BitVec.sshiftRight | some ``BitVec.rotateLeft | some ``BitVec.rotateRight
    | some ``BitVec.extractLsb | some ``BitVec.extractLsb' | some ``BitVec.getLsbD
    | some ``BitVec.signExtend | some ``BitVec.append | some ``BitVec.msb => true
    | some nm =>
      let s := nm.toString
      s == "ProofLib.V4.bvInsertBits" || s == "ProofLib.V4.bvClz" ||
      s == "ProofLib.V4.bvCtz" || s == "ProofLib.V4.bvRbit" ||
      s == "ProofLib.V4.bvBswap" || s == "ProofLib.V4.bvPopcnt"
    | none => false).isSome

/-- Return `true` if `e` contains nonlinear bitwise operators that `bv_nat` cannot lower to linear
    `Nat` arithmetic (used to drop unrelated bitmask hypotheses on linear/affine goals). Keeps
    constant-RHS `<<<`/`>>>` and constant-RHS `&&&` masks that `bv_nat` lowers cleanly. -/
def hasHeavyBitwiseOp (e : Expr) : Bool :=
  (e.find? fun x =>
    let xC := x.consumeMData
    if xC.isAppOfArity ``HAnd.hAnd 6 then
      (xC.getArg! 4).hasFVar && (xC.getArg! 5).hasFVar
    else if xC.isAppOfArity ``HShiftLeft.hShiftLeft 6 || xC.isAppOfArity ``HShiftRight.hShiftRight 6 then
      (xC.getArg! 5).hasFVar
    else
      match xC.constName? with
      | some ``HOr.hOr | some ``HXor.hXor
      | some ``BitVec.sshiftRight | some ``BitVec.rotateLeft | some ``BitVec.rotateRight
      | some ``BitVec.extractLsb | some ``BitVec.extractLsb' | some ``BitVec.getLsbD => true
      | some nm =>
        let s := nm.toString
        s == "ProofLib.V4.bvInsertBits" || s == "ProofLib.V4.bvClz" ||
        s == "ProofLib.V4.bvCtz" || s == "ProofLib.V4.bvRbit" ||
        s == "ProofLib.V4.bvBswap" || s == "ProofLib.V4.bvPopcnt"
      | none => false).isSome

/-- Return `true` if `e` mentions list/byte-slice/word-encoding operators. -/
def hasByteSliceOp (e : Expr) : Bool :=
  (e.find? fun x =>
    match x.constName? with
    | some ``List.take | some ``List.drop | some ``List.extract | some ``List.append
    | some ``HAppend.hAppend | some ``List.set | some ``List.getD | some ``List.cons
    | some ``List.nil | some ``List.replicate | some ``List.map | some ``List.length
    | some ``ByteArray.data | some ``ByteArray.toList | some ``ByteArray.size
    | some ``ByteArray.extract | some ``GetElem.getElem => true
    | some nm =>
      let s := nm.toString
      s.endsWith "leBytes16" || s.endsWith "leBytes32" ||
      s.endsWith "leBytes64" || s.endsWith "leBytes128" ||
      s.endsWith "word16OfBytesLE" || s.endsWith "word32OfBytesLE" ||
      s.endsWith "word64OfBytesLE" || s.endsWith "word128OfBytesLE" ||
      s.endsWith "readSlice" || s.endsWith "writeSlice" ||
      s == "ProofLib.V4.Val.encodeLE" || s == "ProofLib.V4.Val.decodeLE"
    | none => false).isSome

/-- Return `true` if `e` mentions slice/word-encoding operators beyond bare `List.length` and
    `GetElem.getElem` (so `i < bs.length` and `bs[i] = c` do not trigger `byte_slice_solve` during
    fast speculative probes). -/
def hasTrueByteSliceOp (e : Expr) : Bool :=
  (e.find? fun x =>
    match x.constName? with
    | some ``List.take | some ``List.drop | some ``List.extract | some ``List.append
    | some ``HAppend.hAppend | some ``List.set | some ``List.getD
    | some ``List.replicate | some ``List.map
    | some ``ByteArray.data | some ``ByteArray.toList
    | some ``ByteArray.extract => true
    | some nm =>
      let s := nm.toString
      s.endsWith "leBytes16" || s.endsWith "leBytes32" ||
      s.endsWith "leBytes64" || s.endsWith "leBytes128" ||
      s.endsWith "word16OfBytesLE" || s.endsWith "word32OfBytesLE" ||
      s.endsWith "word64OfBytesLE" || s.endsWith "word128OfBytesLE" ||
      s.endsWith "readSlice" || s.endsWith "writeSlice" ||
      s == "ProofLib.V4.Val.encodeLE" || s == "ProofLib.V4.Val.decodeLE"
    | none => false).isSome

/-- Return `true` if `e` mentions `ite`, `dite`, `Option`, `Except`, or `Bool` conditionals. -/
def hasCondOp (e : Expr) : Bool :=
  (e.find? fun x =>
    match x.constName? with
    | some ``ite | some ``dite | some ``cond
    | some ``Option.some | some ``Option.none | some ``Option.isSome | some ``Option.isNone
    | some ``Option.getD | some ``Option.map | some ``Option.bind
    | some ``Except.ok | some ``Except.error => true
    | _ => false).isSome

/-- Return `true` if `e` mentions `BitVec` anywhere (including equality/inequality types). -/
def mentionsBitVec (e : Expr) : Bool :=
  (e.find? fun x => x.isConstOf ``BitVec).isSome

end ProofLib.Core.Auto
