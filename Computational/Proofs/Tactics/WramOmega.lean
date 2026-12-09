/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Computational.Proofs.Tactics.WramOmegaDefs
public meta import Lean.Elab.Tactic
public meta import Lean.Elab.Tactic.Omega

/-!
# Linear Arithmetic Over `@[wram_arith]` Definitions (`wram_omega`)

Adapted from `cslib-frontier` (`CslibFrontier.Tactic.WramOmega`). `wram_omega` unfolds definitions
tagged `@[wram_arith]` (addresses, sizes, cost bounds, and predicates such as `MainSecurity.Fits`),
reduces constructor field projections and local `let`s, supplies `0 < 2 ^ e` positivity and
pairwise `2 ^ e₁ ≤ 2 ^ e₂` / `2 * 2 ^ e₁ ≤ 2 ^ e₂` monotonicity facts, and closes the resulting
linear arithmetic goal with `omega`.

## Main definitions

* `wram_omega`, `wram_omega [h₁, h₂]`: linear arithmetic solver unfolding `@[wram_arith]` definitions.
* `wram_omega_silent`, `tryProve`: silent heartbeat-bounded discharger for tactic authors.
-/

public meta section

set_option autoImplicit false

namespace Computational.Proofs.Tactics.WramOmega

open Lean Meta Elab Tactic
open Computational.Proofs.Tactics.WramOmegaDefs (Kind wramArithExt isPowerOfTwo proveOmega?)

/-- Whether `wram_omega` warns when it unfolded nothing, so that `omega` alone proves the goal. -/
register_option linter.unnecessaryWramOmega : Bool := {
  defValue := true
  descr := "warn when `wram_omega` unfolds no `@[wram_arith]` definition: `omega` proves the goal"
}

/-- Whether `omega` compares numbers of type `α`. -/
private def isNumberType (α : Expr) : Bool :=
  α.isConstOf ``Nat || α.isConstOf ``Int || α.isAppOfArity ``Fin 1

/-- Whether `omega` reads a hypothesis of type `type` once the tagged predicates are unfolded. -/
private partial def isArithmetic (tagged : NameMap Kind) (type : Expr) : Bool :=
  match_expr type with
  | Eq α _ _ => isNumberType α
  | Ne α _ _ => isNumberType α
  | LE.le α _ _ _ => isNumberType α
  | LT.lt α _ _ _ => isNumberType α
  | GE.ge α _ _ _ => isNumberType α
  | GT.gt α _ _ _ => isNumberType α
  | Dvd.dvd α _ _ _ => isNumberType α
  | Not p => isArithmetic tagged p
  | And p q => isArithmetic tagged p || isArithmetic tagged q
  | Or p q => isArithmetic tagged p || isArithmetic tagged q
  | Iff p q => isArithmetic tagged p || isArithmetic tagged q
  | _ =>
    match type with
    | .forallE _ p q _ =>
      !q.hasLooseBVars && (isArithmetic tagged p || isArithmetic tagged q)
    | .mdata _ b => isArithmetic tagged b
    | _ =>
      match type.getAppFn with
      | .const name _ => tagged.find? name == some .predicate
      | _ => false

/-- What `wram_omega` unfolds. -/
private structure Context where
  /-- The active `@[wram_arith]` definitions. -/
  tagged : NameMap Kind
  /-- The local definitions (`set x := …`) to unfold. -/
  locals : FVarIdSet

/-- What `wram_omega` has met so far. -/
private structure State where
  /-- The tagged definitions unfolded, in the order met. -/
  unfolded : Array Name := #[]
  /-- The tagged definitions met whose bodies are not visible here. -/
  hidden : Array Name := #[]
  /-- Whether a local definition was unfolded, a constructor field was read, or a `let` reduced. -/
  reduced : Bool := false
  /-- The powers of two met, deduplicated by hash for `0 < 2 ^ k` positivity facts. -/
  powers : ExprSet := {}
  /-- Up to `maxPowerExps` distinct powers of two, in the order met, for pairwise monotonicity. -/
  monoPowers : Array Expr := #[]

/-- Unfolds terms, with the active `@[wram_arith]` definitions. -/
private abbrev UnfoldM := ReaderT Context <| StateRefT State MetaM

/-- Whether `e` mentions something `ctx` unfolds. -/
private def Context.mentions (ctx : Context) (e : Expr) : Bool :=
  e.getUsedConstants.any ctx.tagged.contains ||
    (!ctx.locals.isEmpty && e.hasAnyFVar ctx.locals.contains)

/-- The local definitions (`set x := …`): first those mentioning a definition in `tagged`,
directly or through an earlier local definition, then all of them. -/
private def localDefinitions (tagged : NameMap Kind) : MetaM (FVarIdSet × FVarIdSet) := do
  let mut ctx : Context := { tagged, locals := {} }
  let mut all : FVarIdSet := {}
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some value := d.value? | continue
    all := all.insert d.fvarId
    if ctx.mentions (← instantiateMVars value) then
      ctx := { ctx with locals := ctx.locals.insert d.fvarId }
  return (ctx.locals, all)

/-- `e` with the reducible definitions at its head unfolded. Safe under binders. -/
private partial def unfoldReducibleHead (e : Expr) : MetaM Expr := do
  let .const name us := e.getAppFn | return e
  unless ← isReducible name do return e
  let info ← getConstInfo name
  unless info.hasValue && info.levelParams.length == us.length do return e
  unfoldReducibleHead ((← instantiateValueLevelParams info us).betaRev e.getAppRevArgs)

/-- Replace a structure field projection applied to a constructor by its field value. -/
private def reduceField? (t : Expr) : MetaM (Option Expr) := do
  let .const name _ := t.getAppFn | return none
  let some info ← getProjectionFnInfo? name | return none
  if info.fromClass then return none
  let args := t.getAppArgs
  let some struct := args[info.numParams]? | return none
  let some field ← projectCore? (← unfoldReducibleHead struct) info.i | return none
  return some (mkAppN field (args.extract (info.numParams + 1) args.size))

/-- Unfold tagged definitions, local definitions, constructor field projections, and `let`s. -/
private def unfoldTagged (e : Expr) : UnfoldM Expr := do
  let ctx ← read
  let reduce (t : Expr) : UnfoldM TransformStep := do
    let some t ← reduceField? t | return .continue
    modify fun s => { s with reduced := true }
    return .visit t
  let e ← Core.transform e (post := reduce) (pre := fun t => do
    match t.getAppFn with
    | .fvar fvarId =>
      if ctx.locals.contains fvarId then
        if let some value ← fvarId.getValue? then
          modify fun s => { s with reduced := true }
          return .visit ((← instantiateMVars value).betaRev t.getAppRevArgs)
      return .continue
    | .const name us =>
      unless ctx.tagged.contains name do return .continue
      let info ← getConstInfo name
      unless info.hasValue && info.levelParams.length == us.length do
        unless (← get).hidden.contains name do
          modify fun s => { s with hidden := s.hidden.push name }
        return .continue
      unless (← get).unfolded.contains name do
        modify fun s => { s with unfolded := s.unfolded.push name }
      let value ← instantiateValueLevelParams info us
      return .visit (value.betaRev t.getAppRevArgs (useZeta := true))
    | _ => return .continue)
  unless (e.find? (·.isLet)).isSome do return e
  modify fun s => { s with reduced := true }
  zetaReduce e (zetaDelta := false)

/-- The most distinct powers of two compared pairwise for monotonicity. -/
private def maxPowerExps : Nat := 8

/-- The `maxHeartbeats` budget for one exponent comparison `e₁ ≤ e₂`, in thousands. -/
private def maxMonoHeartbeats : Nat := 20000

/-- A proof of `lhs ≤ rhs` by `omega` from `hyps`, or `none`. -/
private def proveLe? (hyps : List Expr) (lhs rhs : Expr) : MetaM (Option Expr) := do
  proveOmega? maxMonoHeartbeats hyps (← mkAppM ``LE.le #[lhs, rhs])

/-- Proofs of monotonicity between distinct powers of two `(2 ^ e₁, 2 ^ e₂)` in `powers`. -/
private def powerMonoFacts (powers : Array Expr) (initCount : Nat) (hyps : List Expr) :
    MetaM (Array Expr) := do
  let ps := powers.extract 0 maxPowerExps
  if ps.size < 2 then return #[]
  let iBound := if ps.size > 4 && initCount > 0 then min initCount ps.size else ps.size
  let two := mkNatLit 2
  let twoPos := mkApp (mkConst ``Nat.zero_lt_succ) (mkNatLit 1)
  let mkWeak (t₁ e₁ t₂ e₂ hLe : Expr) : MetaM (Option Expr) := do
    let type ← mkAppM ``LE.le #[t₁, t₂]
    let value := mkAppN (mkConst ``Nat.pow_le_pow_right) #[two, twoPos, e₁, e₂, hLe]
    unless ← isDefEq type (← inferType value) do return none
    some <$> mkExpectedTypeHint value type
  let mkStrict (t₁ e₁ t₂ e₂ hLt : Expr) : MetaM (Option Expr) := do
    let succE₁ := mkApp (mkConst ``Nat.succ) e₁
    let hpow := mkAppN (mkConst ``Nat.pow_le_pow_right) #[two, twoPos, succE₁, e₂, hLt]
    let heq := mkApp2 (mkConst ``Nat.pow_succ') two e₁
    let twoMulT₁ ← mkAppM ``HMul.hMul #[two, t₁]
    let type ← mkAppM ``LE.le #[twoMulT₁, t₂]
    let hLeEq ← mkAppM ``Nat.le_of_eq #[← mkEqSymm heq]
    let value ← mkAppM ``Nat.le_trans #[hLeEq, hpow]
    unless ← isDefEq type (← inferType value) do return none
    some <$> mkExpectedTypeHint value type
  let mut out : Array Expr := #[]
  for i in [:iBound] do
    let t₁ := ps[i]!
    let e₁ := t₁.appArg!
    for j in [i + 1:ps.size] do
      let t₂ := ps[j]!
      let e₂ := t₂.appArg!
      if e₁.nat?.isSome && e₂.nat?.isSome then continue
      if let some h₁₂ ← proveLe? hyps e₁ e₂ then
        if let some hLt ← proveLe? hyps (mkApp (mkConst ``Nat.succ) e₁) e₂ then
          if let some fact ← mkStrict t₁ e₁ t₂ e₂ hLt then out := out.push fact
        else
          if let some fact ← mkWeak t₁ e₁ t₂ e₂ h₁₂ then out := out.push fact
          if let some h₂₁ ← proveLe? hyps e₂ e₁ then
            if let some fact ← mkWeak t₂ e₂ t₁ e₁ h₂₁ then out := out.push fact
      else if let some h₂₁ ← proveLe? hyps e₂ e₁ then
        if let some hLt ← proveLe? hyps (mkApp (mkConst ``Nat.succ) e₂) e₁ then
          if let some fact ← mkStrict t₂ e₂ t₁ e₁ hLt then out := out.push fact
        else
          if let some fact ← mkWeak t₂ e₂ t₁ e₁ h₂₁ then out := out.push fact
  return out

/-- Record the powers of two in `e`. -/
private def recordPowers (e : Expr) : UnfoldM Unit :=
  e.forEachWhere isPowerOfTwo fun t => do
    unless t.hasLooseBVars || (← get).powers.contains t do
      modify fun s =>
        { s with
          powers := s.powers.insert t
          monoPowers :=
            if s.monoPowers.size < maxPowerExps then s.monoPowers.push t else s.monoPowers }

/-- The facts `0 < 2 ^ k` for the powers of two met so far. -/
private def powerFacts : UnfoldM (Array Expr) :=
  return (← get).powers.toArray.map fun t => mkApp (mkConst ``Nat.two_pow_pos) t.appArg!

/-- Whether `omega` reads a hypothesis of type `type`, up to unfolding reducible definitions. -/
private def readByOmega (type : Expr) : UnfoldM Bool := do
  let tagged := (← read).tagged
  if isArithmetic tagged type then return true
  let .const name _ := type.getAppFn | return false
  unless ← isReducible name do return false
  return isArithmetic tagged (← whnfR type)

/-- Close the goal `g` with `omega`, run on `facts` and on the hypotheses other than `replaced`. -/
private def omegaWith (g : MVarId) (replaced : FVarIdSet) (facts : Array Expr) :
    MetaM (Option Exception) := do
  let saved ← saveState
  try
    let some g ← g.falseOrByContra | return none
    g.withContext do
      let type ← g.getType
      let proof ← mkFreshExprSyntheticOpaqueMVar type
      let hyps := (← getLocalHyps).filter fun h => !replaced.contains h.fvarId!
      Omega.omega (hyps ++ facts).toList proof.mvarId!
      g.assign (← mkAuxTheorem type (← instantiateMVars proof) (zetaDelta := true))
    return none
  catch ex =>
    saved.restore
    return some ex

/-- `wram_omega` proves a linear arithmetic goal over `Nat`/`Int`, unfolding `@[wram_arith]`
definitions, constructor field projections, local definitions, and injecting `0 < 2 ^ e` and
power-of-two monotonicity facts. Optional `[h₁, h₂]` supplies extra facts unfolded like the goal. -/
syntax (name := wramOmega) "wram_omega" (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| wram_omega%$tk $[[$args,*]]?) => do
    let tagged := wramArithExt.getState (← getEnv)
    let terms ← ((args.map (·.getElems)).getD #[]).mapM fun t =>
      withMainContext <| elabTerm t none
    liftMetaFinishingTactic fun g => g.withContext do
      let (locals, allLocals) ← localDefinitions tagged
      let unfoldGoal (g : MVarId) : UnfoldM (MVarId × Array Expr) := do
        let target ← unfoldTagged (← instantiateMVars (← g.getType))
        recordPowers target
        let mut facts := #[]
        for h in terms do
          let type ← unfoldTagged (← instantiateMVars (← inferType h))
          recordPowers type
          facts := facts.push (← mkExpectedTypeHint h type)
        return (← g.replaceTargetDefEq target, facts)
      let prove : UnfoldM Unit := do
        let (g, facts) ← unfoldGoal g
        let pos₁ ← powerFacts
        if (← omegaWith g {} (facts ++ pos₁)).isNone then
          let state ← get
          if state.unfolded.isEmpty && !state.reduced && state.powers.isEmpty && terms.isEmpty then
            Linter.logLintIf linter.unnecessaryWramOmega tk m!"`wram_omega` unfolded no \
              `@[wram_arith]` definition here: `omega` proves this goal."
          return
        let mono₁Candidates := (← get).monoPowers
        if mono₁Candidates.size ≥ 2 then
          let savedMono₁ ← Meta.saveState
          let hyps₁ ← (← getLocalHyps).filterM fun h => do readByOmega (← inferType h)
          let mono₁ ← powerMonoFacts mono₁Candidates mono₁Candidates.size
            (hyps₁ ++ facts ++ pos₁).toList
          if !mono₁.isEmpty then
            if (← omegaWith g {} (facts ++ pos₁ ++ mono₁)).isNone then
              return
          savedMono₁.restore
        withReader ({ · with locals := allLocals }) do
          let ctx ← read
          let (g, facts) ← unfoldGoal g
          let initPowers := (← get).monoPowers.size
          let mut facts := facts
          let mut plainArith : Array Expr := #[]
          let mut replaced : FVarIdSet := {}
          for d in ← getLCtx do
            if d.isImplementationDetail then continue
            let type ← instantiateMVars d.type
            unless ← readByOmega type do continue
            if ctx.mentions type then
              let type ← unfoldTagged type
              recordPowers type
              facts := facts.push (← mkExpectedTypeHint d.toExpr type)
              replaced := replaced.insert d.fvarId
            else
              recordPowers type
              plainArith := plainArith.push d.toExpr
          let posFacts ← powerFacts
          let mut err? ← omegaWith g replaced (facts ++ posFacts)
          let monoCandidates := (← get).monoPowers
          if err?.isSome && monoCandidates.size ≥ 2 then
            let savedMono ← Meta.saveState
            let monoFacts ← powerMonoFacts monoCandidates initPowers
              (plainArith ++ facts ++ posFacts).toList
            unless monoFacts.isEmpty do
              err? ← omegaWith g replaced (facts ++ posFacts ++ monoFacts)
            if err?.isSome then
              savedMono.restore
          let some ex := err? | return
          let state ← get
          let names (ns : Array Name) :=
            MessageData.joinSep (ns.map (m!"`{.ofConstName ·}`")).toList ", "
          let unfolded := if state.unfolded.isEmpty then
              m!"No `@[wram_arith]` definition occurs in the goal or in an arithmetic hypothesis."
            else m!"Unfolded: {names state.unfolded}."
          let hidden := if state.hidden.isEmpty then m!"" else
            m!"\nTagged `@[wram_arith]` but not unfolded, as their bodies are not visible in \
              this module: {names state.hidden}."
          throwError "wram_omega: `omega` could not prove the goal with the `@[wram_arith]` \
            definitions and the local definitions unfolded in the goal and in the \
            arithmetic hypotheses. Products are unknowns to `omega`: give bounds on them with \
            `wram_omega [h]`.\n{unfolded}{hidden}\n{ex.toMessageData}"
      (prove.run { tagged, locals }).run' {}

/-- Try to prove `g` with `wram_omega` (plus optional extra fact expressions `extra`) without
emitting warnings or exceeding `maxHeartbeats` (in thousands). -/
def tryProve (g : MVarId) (maxHeartbeats : Nat := 20000) (extra : Array Expr := #[]) :
    MetaM Bool := do
  let env ← getEnv
  let tagged := wramArithExt.getState env
  let saved ← saveState
  let ok ← g.withContext do
    let tgt ← instantiateMVars (← g.getType)
    let tgtArith ← if isArithmetic tagged tgt then pure true else do
      let .const name _ := tgt.getAppFn | pure false
      if ← isReducible name then pure (isArithmetic tagged (← whnfR tgt)) else pure false
    unless tgtArith do return false
    let (locals, allLocals) ← localDefinitions tagged
    let hasTagOrPow (e : Expr) : Bool :=
      e.getUsedConstants.any tagged.contains ||
        (!allLocals.isEmpty && e.hasAnyFVar allLocals.contains) ||
        (e.find? isPowerOfTwo).isSome
    let tgtHas := hasTagOrPow tgt
    let mut relevant := tgtHas
    if !relevant then
      for h in extra do
        if hasTagOrPow (← instantiateMVars (← inferType h)) then
          relevant := true
          break
    if !relevant then
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        let ty ← instantiateMVars d.type
        if isArithmetic tagged ty && hasTagOrPow ty then
          relevant := true
          break
    unless relevant do return false
    let attempt : MetaM Bool := do
      let unfoldGoal (g : MVarId) : UnfoldM (MVarId × Array Expr) := do
        let target ← unfoldTagged (← instantiateMVars (← g.getType))
        recordPowers target
        let mut extraFacts := #[]
        for h in extra do
          let ty ← unfoldTagged (← instantiateMVars (← inferType h))
          recordPowers ty
          extraFacts := extraFacts.push (← mkExpectedTypeHint h ty)
        return (← g.replaceTargetDefEq target, extraFacts)
      let prove : UnfoldM Bool := do
        let g ←
          if tgtHas || !extra.isEmpty then
            let (g₁, extra₁) ← unfoldGoal g
            if (← omegaWith g₁ {} (extra₁ ++ (← powerFacts))).isNone then return true
            pure g₁
          else
            pure g
        withReader ({ · with locals := allLocals }) do
          let ctx ← read
          let (g₂, extra₂) ← unfoldGoal g
          let mut facts : Array Expr := extra₂
          let mut replaced : FVarIdSet := {}
          for d in ← getLCtx do
            if d.isImplementationDetail then continue
            let type ← instantiateMVars d.type
            unless ← readByOmega type do continue
            if ctx.mentions type then
              let type ← unfoldTagged type
              recordPowers type
              facts := facts.push (← mkExpectedTypeHint d.toExpr type)
              replaced := replaced.insert d.fvarId
            else
              recordPowers type
          let st ← get
          if replaced.isEmpty && st.unfolded.isEmpty && !st.reduced && st.powers.isEmpty then
            return false
          return (← omegaWith g₂ replaced (facts ++ (← powerFacts))).isNone
      (prove.run { tagged, locals }).run' {}
    let budget : MetaM Bool :=
      withCurrHeartbeats <| withTheReader Core.Context
        (fun ctx => { ctx with maxHeartbeats := maxHeartbeats * 1000 }) attempt
    tryCatchRuntimeEx budget fun _ => return false
  unless ok do saved.restore
  return ok

/-- Silent, heartbeat-bounded `wram_omega` for use inside tactic dischargers. -/
syntax (name := wramOmegaSilent) "wram_omega_silent" : tactic

elab_rules : tactic
  | `(tactic| wram_omega_silent) => do
    withMainContext do
      let g ← getMainGoal
      if ← tryProve g then
        replaceMainGoal []
      else
        throwError "wram_omega_silent: could not prove goal"

end Computational.Proofs.Tactics.WramOmega
