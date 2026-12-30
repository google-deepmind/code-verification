/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.Solvers.CondNorm
public import ProofLib.Core.Auto.Solvers.PureCtx
public import ProofLib.Core.Auto.Solvers.BvNat
public import ProofLib.Core.Auto.Solvers.ByteSlice
public meta import Lean
public meta import ProofLib.Core.Solvers.CondNorm
public meta import ProofLib.Core.Auto.Solvers.PureCtx
public meta import ProofLib.Core.Auto.Solvers.BvNat
public meta import ProofLib.Core.Auto.Solvers.ByteSlice

/-!
# Unified Tiered Pure Solver Dispatcher (`ProofLib.Core.Auto.Solvers.AutoPure`)

- **Layer / Role**: Untrusted ISA-agnostic solver dispatcher (`ProofLibCoreAuto`, zero extra
  axioms).
- **Purpose**: Composes `PureCtx`, `BvNat`, `ByteSlice`, `CondNorm`, `bv_solve`, and `bv_smt`
  behind a single, heartbeat-capped, theory-gated interface:
  - `tryAutoPure` / `autoPureProve?` / `decideProp?` / `decideBool?` for `MetaM` consumers
    (separation-logic bi-abduction and the V5 stepper).
  - `auto_pure`, `auto_pure_fast`, and `cond_bv_solve` for proof scripts.
-/

set_option autoImplicit false

public meta section

namespace ProofLib.Core.Auto

open Lean Meta Elab Tactic

/-- Configuration controlling `tryAutoPure` aggressiveness and per-tier heartbeat caps. -/
structure AutoPureConfig where
  /-- Allow external proof-producing SAT/SMT (`bv_smt`, `slice_smt`, `bv_kernel`). -/
  useSmt : Bool := false
  /-- Allow a second unpruned `bv_nat` pass when relevance pruning missed a fact. -/
  allowUnpruned : Bool := false
  /-- Allow `cond_bv_solve` (deciding `ite`/`dite` guards, up to `maxCondSplits`). -/
  allowCond : Bool := true
  /-- Allow `Classical.em` case splitting on undecided `ite`/`dite` guards (Tier 5). -/
  allowCondSplit : Bool := false
  /-- Maximum `ite`/`dite` splits inside `cond_bv_solve`. -/
  maxCondSplits : Nat := 4
  /-- Allow `byte_slice_solve` (Tier 3). -/
  allowSlice : Bool := true
  /-- When `true`, gate Tier 3 on `hasTrueByteSliceOp` (skipping bare `List.length`/`GetElem`). -/
  sliceOnlyTrue : Bool := false
  /-- Allow `v5_bv_solve` / `bv_solve_fast` (Tier 4, which may invoke `grind`). -/
  allowBvSolve : Bool := true
  /-- When `true`, gate Tier 4 on `hasTrueBitwiseOp` rather than any `BitVec` occurrence. -/
  bvSolveOnlyBitwise : Bool := false
  /-- Heartbeat cap (option units) for `bv_nat`. -/
  bvNatBudget : Nat := 25000
  /-- Heartbeat cap (option units) for `byte_slice_solve`. -/
  sliceBudget : Nat := 30000
  /-- Heartbeat cap (option units) for `v5_bv_solve`. -/
  bvBudget : Nat := 45000
  deriving Inhabited

/-- Ultra-cheap configuration for speculative branch pruning and refutation checks: runs
    assumption, affine BV, and capped `bv_nat` only (no `grind`, `bv_smt`, `cond_solve`, or
    `byte_slice_solve`). -/
def AutoPureConfig.branchPrune : AutoPureConfig :=
  { useSmt := false, allowUnpruned := false, allowCond := false, allowCondSplit := false,
    maxCondSplits := 0, allowSlice := false, allowBvSolve := false,
    bvNatBudget := 8000, sliceBudget := 0, bvBudget := 0 }

/-- Fast configuration for speculative probes inside bi-abduction and `auto_pure_fast`. -/
def AutoPureConfig.fast : AutoPureConfig :=
  { useSmt := false, allowUnpruned := false, allowCond := true, allowCondSplit := false,
    maxCondSplits := 2, allowSlice := true, sliceOnlyTrue := true,
    allowBvSolve := true, bvSolveOnlyBitwise := true,
    bvNatBudget := 18000, sliceBudget := 20000, bvBudget := 25000 }

/-- Non-speculative configuration for final deferred pure obligations (`sl_auto`, `sl_apply`,
    `sl_have`, `v5_call!`): keeps `useSmt := false`, and invokes `byte_slice_solve`,
    `v5_bv_solve_fast`, and bounded `ite` splits only after assumption and pruned/unpruned
    `bv_nat` have failed. -/
def AutoPureConfig.deferred : AutoPureConfig :=
  { useSmt := false, allowUnpruned := true, allowCond := true, allowCondSplit := true,
    maxCondSplits := 2, allowSlice := true, sliceOnlyTrue := false,
    allowBvSolve := true, bvSolveOnlyBitwise := false,
    bvNatBudget := 30000, sliceBudget := 30000, bvBudget := 25000 }

/-- Full configuration for user-facing `auto_pure` and final deferred pure obligations. -/
def AutoPureConfig.full : AutoPureConfig :=
  { useSmt := true, allowUnpruned := true, allowCond := true, allowCondSplit := true,
    maxCondSplits := 6, allowSlice := true, sliceOnlyTrue := false,
    allowBvSolve := true, bvSolveOnlyBitwise := false,
    bvNatBudget := 40000, sliceBudget := 50000, bvBudget := 80000 }

/-- Find the first `ite`/`dite` condition `c : Prop` (free of loose bound vars and MVars) in `e`. -/
private partial def findIteCond? (e : Expr) : Option Expr :=
  let e := e.consumeMData
  if e.isAppOfArity ``ite 5 || e.isAppOfArity ``dite 5 then
    let c := e.getArg! 1
    if !c.hasLooseBVars && !c.hasExprMVar then some c
    else
      match findIteCond? (e.getArg! 3) with
      | some r => some r
      | none => findIteCond? (e.getArg! 4)
  else
    match e with
    | .app f a =>
      match findIteCond? f with
      | some r => some r
      | none => findIteCond? a
    | .letE _ _ v b _ =>
      match findIteCond? v with
      | some r => some r
      | none => findIteCond? b
    | .forallE _ d b _ =>
      match findIteCond? d with
      | some r => some r
      | none => if b.hasLooseBVar 0 then none else findIteCond? b
    | .proj _ _ s => findIteCond? s
    | _ => none

/-- Try to close a single atomic (non-`And`) pure `Prop` goal using the tiered solver stack. -/
private partial def tryAutoPureAtom (mvarId : MVarId) (cfg : AutoPureConfig)
    (condFuel : Nat) : MetaM Bool := do
  if ← mvarId.isAssigned then return true
  let tgt ← mvarId.withContext do instantiateMVars (← mvarId.getType)
  if tgt.hasExprMVar then return false
  -- Peel `∀` / `→` (including `¬ P`).
  if tgt.isForall && !tgt.isAppOfArity ``Not 1 then
    let (_, g') ← mvarId.intros
    let subs ← splitAndGoal g'
    for s in subs do
      if !(← tryAutoPureAtom s cfg condFuel) then return false
    return true
  -- Tier 0: `True`, `rfl`, `And`-peeling `assumption`, symmetric `Eq`, `False` in `LCtx`.
  if ← tryFastAssumption mvarId then return true
  -- Tier 0b: closed ground `decide +kernel` (tiny budget, avoids large `Fin` blowups).
  if !tgt.hasFVar && !tgt.isForall then
    if ← tryCloseWithTactic mvarId 5000 (evalTactic (← `(tactic| decide +kernel))) then
      return true
  -- Tier 1: `< 1 ms` reflective affine `BitVec` equality.
  if ← AtomSep.BV.Addr.tryCloseBvAffineEq? mvarId then return true
  -- Tier 1b: `bv_nat` (handles `Nat`, `Int`, `BitVec ↔ Nat`, `List.length`, `evalCmpPred`,
  -- `evalOvfPred`, `BEq`/`BNe`, `decide`, `Bool` connectives, and `@[auto_pure_simp]`).
  if ← tryBvNat mvarId cfg.bvNatBudget cfg.allowUnpruned then return true
  -- Tier 2: `ite`/`dite` guard reduction & `cond_solve` (when conditional ops appear).
  if cfg.allowCond && condFuel > 0 && hasCondOp tgt then
    if let some c := findIteCond? tgt then
      -- Try deciding `c` or `¬ c` using `bv_nat` / `tryFastAssumption` first (no branching!).
      let subCfg := { cfg with allowCond := false, useSmt := false }
      let decided? : Option (Bool × Expr) ← mvarId.withContext do
        if let some hc ← withCappedMeta? cfg.bvNatBudget (do
            let mv ← mkFreshExprSyntheticOpaqueMVar c
            if ← tryAutoPureAtom mv.mvarId! subCfg 0 then return some (← instantiateMVars mv)
            return none) then
          return some (true, hc)
        let nc := mkApp (mkConst ``Not) c
        if let some hnc ← withCappedMeta? cfg.bvNatBudget (do
            let mv ← mkFreshExprSyntheticOpaqueMVar nc
            if ← tryAutoPureAtom mv.mvarId! subCfg 0 then return some (← instantiateMVars mv)
            return none) then
          return some (false, hnc)
        return none
      if let some (isT, hc) := decided? then
        let ok ← tryCloseWithTactic mvarId (cfg.bvNatBudget + 15000) do
          let g ← getMainGoal
          let hTy := if isT then c else mkApp (mkConst ``Not) c
          let (_, g1) ← (← g.assert `_hAutoCond hTy hc).intro1P
          setGoals [g1]
          let hId := mkIdent `_hAutoCond
          evalTactic (← `(tactic| simp -failIfUnchanged only [$hId:ident, ↓reduceIte, ↓reduceDIte, ite_true, ite_false, not_false_eq_true, not_true_eq_false]))
          for sg in (← getGoals) do
            if !(← tryAutoPureAtom sg cfg (condFuel - 1)) then
              throwError "cond branch open"
          setGoals []
        if ok then return true
    if ← tryCloseWithTactic mvarId 20000 (evalTactic (← `(tactic| cond_solve))) then
      return true
  -- Tier 3: `byte_slice_solve` (only when list/byte-slice/word ops appear).
  if cfg.allowSlice && (if cfg.sliceOnlyTrue then hasTrueByteSliceOp tgt else hasByteSliceOp tgt) then
    if ← tryCloseWithTactic mvarId cfg.sliceBudget (byteSliceSolveCore cfg.useSmt) then
      return true
  -- Tier 4: `v5_bv_solve` (skipping redundant `bv_nat`, which already ran in Tier 1b).
  let runBv :=
    if cfg.bvSolveOnlyBitwise then hasTrueBitwiseOp tgt
    else hasBitwiseOrBvOp tgt || mentionsBitVec tgt
  if cfg.allowBvSolve && runBv then
    if ← tryCloseWithTactic mvarId cfg.bvBudget (v5BvSolveCore cfg.useSmt (skipBvNat := true)) then
      return true
  -- Tier 5: bounded `by_cases` split on an `ite`/`dite` guard (only in `full` / `cond_bv_solve`).
  if cfg.allowCond && cfg.allowCondSplit && condFuel > 0 && hasCondOp tgt then
    if let some c := findIteCond? tgt then
      let ok ← tryCloseWithTactic mvarId (cfg.bvNatBudget * 2) do
        let g ← getMainGoal
        let emPf ← g.withContext do
          let notC := mkApp (mkConst ``Not) c
          let gTy ← g.getType
          mkAppOptM ``Or.elim #[some c, some notC, some gTy, some (mkApp (mkConst ``Classical.em) c)]
        let gs0 ← g.apply emPf
        for sg0 in gs0 do
          let (_, sg) ← sg0.intro `_hAutoSplit
          setGoals [sg]
          let hId := mkIdent `_hAutoSplit
          evalTactic (← `(tactic| simp -failIfUnchanged only [$hId:ident, ↓reduceIte, ↓reduceDIte, ite_true, ite_false, not_false_eq_true, not_true_eq_false]))
          for sg2 in (← getGoals) do
            if !(← tryAutoPureAtom sg2 cfg (condFuel - 1)) then
              throwError "split branch open"
        setGoals []
      if ok then return true
  return false

/-- Try to close `mvarId` (splitting `And` goals first). Returns `true` iff completely closed;
    restores state on failure. -/
def tryAutoPure (mvarId : MVarId) (cfg : AutoPureConfig := .fast) : MetaM Bool := do
  let st ← saveState
  let msgs ← Core.getMessageLog
  try
    let subs ← splitAndGoal mvarId
    for s in subs do
      if !(← tryAutoPureAtom s cfg cfg.maxCondSplits) then
        Core.setMessageLog msgs
        restoreState st
        return false
    Core.setMessageLog msgs
    return true
  catch _ =>
    Core.setMessageLog msgs
    restoreState st
    return false

/-- Partially close `mvarId` by splitting `And` and closing every solvable conjunct, returning
    only the genuinely unsolved atomic pure subgoals. -/
def autoPurePartial (mvarId : MVarId) (cfg : AutoPureConfig := .full) : MetaM (List MVarId) := do
  if ← mvarId.isAssigned then return []
  let subs ← splitAndGoal mvarId
  let mut rem : List MVarId := []
  for s in subs do
    if ← s.isAssigned then continue
    if ← tryPinRigidEqMVar s then continue
    if !(← tryAutoPure s cfg) then
      rem := rem ++ [s]
  return rem

/-- Prove `prop : Prop` in the current `MetaM` context, returning `some proof` or `none`. -/
def autoPureProve? (prop : Expr) (cfg : AutoPureConfig := .fast) : MetaM (Option Expr) := do
  let prop ← instantiateMVars prop
  if prop.hasExprMVar then return none
  let st ← saveState
  let mv ← mkFreshExprSyntheticOpaqueMVar prop
  if ← tryAutoPure mv.mvarId! cfg then
    return some (← instantiateMVars mv)
  restoreState st
  return none

/-- Try to decide `φ : Prop`, returning `some (true, h : φ)` or `some (false, h : ¬ φ)`. -/
def decideProp? (φ : Expr) (cfg : AutoPureConfig := .fast) : MetaM (Option (Bool × Expr)) := do
  let φ ← instantiateMVars φ
  if φ.hasExprMVar then return none
  if let some h ← autoPureProve? φ cfg then
    return some (true, h)
  if let some h ← autoPureProve? (mkApp (mkConst ``Not) φ) cfg then
    return some (false, h)
  return none

/-- Try to decide `c : Bool`, returning `some (true, h : c = true)` or
    `some (false, h : c = false)`. -/
def decideBool? (c : Expr) (cfg : AutoPureConfig := .fast) : MetaM (Option (Bool × Expr)) := do
  let c ← instantiateMVars c
  if c.hasExprMVar then return none
  if c.consumeMData.isConstOf ``Bool.true then
    return some (true, ← mkEqRefl c)
  if c.consumeMData.isConstOf ``Bool.false then
    return some (false, ← mkEqRefl c)
  if let some h ← autoPureProve? (← mkEq c (mkConst ``Bool.true)) cfg then
    return some (true, h)
  if let some h ← autoPureProve? (← mkEq c (mkConst ``Bool.false)) cfg then
    return some (false, h)
  return none

/-- Unified zero-TCB pure solver (`rfl`/`assumption` → `bv_addr` → `bv_nat` → `cond_bv_solve` →
    `byte_slice_solve` → `v5_bv_solve` incl. `bv_smt`). -/
elab "auto_pure" : tactic => do
  let g ← getMainGoal
  if ← tryAutoPure g .full then
    replaceMainGoal []
  else
    let rem ← autoPurePartial g .full
    if rem.isEmpty then replaceMainGoal []
    else
      let msg := MessageData.joinSep (rem.take 3 |>.map MessageData.ofGoal) m!"\n\n"
      throwError "auto_pure: {rem.length} subgoal(s) remain:\n{msg}"

/-- Fast variant of `auto_pure` without external SAT/SMT fallback. -/
elab "auto_pure_fast" : tactic => do
  let g ← getMainGoal
  if ← tryAutoPure g .fast then
    replaceMainGoal []
  else
    throwError "auto_pure_fast: could not close goal"

/-- Conditional + `BitVec` solver: reduces/splits `ite`/`dite`/`Option`/`Bool` guards using
    `bv_nat` and `cond_solve`. -/
elab "cond_bv_solve" : tactic => do
  let g ← getMainGoal
  let cfg : AutoPureConfig := { AutoPureConfig.full with maxCondSplits := 8 }
  if ← tryAutoPure g cfg then
    replaceMainGoal []
  else
    throwError "cond_bv_solve: could not close goal"

end ProofLib.Core.Auto
