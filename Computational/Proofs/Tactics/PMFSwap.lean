/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import VCVio.EvalDist.EvalDistEq
public import VCVio.OracleComp.EvalDist.Measure
public meta import Lean.Elab.Tactic.Location

/-!
# Reordering Independent Samples (`pmf_swap` and `pmf_hoist`)

Adapted from `cslib-frontier` (`CslibFrontier.Tactic.PMFSwap`) and extended to support both:

1. **Mathlib `PMF` chains** (`p = q` for `PMF α`, using `PMF.bind_comm`), including custom
   commutation lemmas `pmf_swap [h]` and `pmf_hoist [(occ := n)] q`.
2. **VCVio `OracleComp` / `ProbComp` chains** (`mx =ᵈ my` via `EvalDistEq` and `𝒟[mx] = 𝒟[my]`
   via `EvalDistEq.evalDist_eq`, using `OracleComp.EvalDistEq.bind_bind_swap` and
   `EvalDistEq.bind_right`).

## Main definitions

* `pmf_swap`: prove an equation of `PMF`s, `EvalDistEq` (`=ᵈ`), or `𝒟[·] = 𝒟[·]` whose sides draw
  the same independent samples in different orders.
* `pmf_hoist`: move independent samples of a given `PMF` or `OracleComp` distribution to the front
  of their chains.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Tactics.PMFSwap

open Lean Meta Elab Tactic

/-! ### `PMF` chain engine -/

private meta inductive HeadKey where
  | const (n : Name)
  | fvar (x : FVarId)
  deriving BEq

private meta def headKey? (e : Expr) : Option HeadKey :=
  match e.getAppFn with
  | .const n _ => some (.const n)
  | .fvar x => some (.fvar x)
  | _ => none

private meta structure Comm where
  thm : AbstractMVarsResult
  stx : Syntax
  key : HeadKey
  arity : Nat

private meta def Comm.inst (c : Comm) : MetaM (Expr × Expr × Expr × Array Expr) := do
  let (ms, _, pf) ← openAbstractMVarsResult c.thm
  let (xs, _, ty) ← forallMetaTelescopeReducing (← instantiateMVars (← inferType pf))
  let some (_, lhs, rhs) := (← instantiateMVars ty).cleanupAnnotations.eq?
    | throwError "pmf_swap: {c.stx} is not an equation"
  return (mkAppN pf xs, lhs, rhs, ms ++ xs)

private meta def samplerOf? (lhs rhs : Expr) : Option Expr := do
  let some (_, _, _, .lam _ _ body _) := lhs.app4? ``PMF.bind | none
  let .app F _ := body | none
  if F.hasLooseBVars then none
  let .app F' (.lam ..) := rhs | none
  if F' != F then none
  if F.getAppFn.isMVar then none
  return F

private meta def elabComm (stx : Syntax) : TacticM Comm := do
  let thm ←
    withTheReader Term.Context (fun ctx => { ctx with ignoreTCFailures := true }) <|
      Term.withoutModifyingElabMetaStateWithInfo <| withRef stx <| Term.withoutErrToSorry do
        abstractMVars (← Term.elabTerm stx none)
  let c : Comm := { thm, stx, key := .const .anonymous, arity := 0 }
  let shape : Option (HeadKey × Nat) ← withNewMCtxDepth do
    let (_, lhs, rhs, _) ← c.inst
    return (samplerOf? lhs rhs).bind fun F => (headKey? F).map (·, F.getAppNumArgs)
  let some (key, arity) := shape
    | throwErrorAt stx "pmf_swap: {stx} is not a commutation lemma for a sampler `F`.\n\
        The expected form is\n  μ.bind (fun b => F (k b)) = F (fun a => μ.bind fun b => k b a)\n\
        for every distribution `μ`."
  return { c with key, arity }

private meta def synthInstances (ms : Array Expr) : MetaM Unit := do
  for m in ms do
    let m ← instantiateMVars m
    if let .mvar id := m then
      if (← isClass? (← inferType m)).isSome then
        id.assign (← synthInstance (← inferType m))

private meta structure Pat where
  head : Expr
  comm? : Option Comm := none

private meta structure Sample extends Pat where
  cont : Expr

private meta def customSample? (comms : Array Comm) (e : Expr) : MetaM (Option Sample) := do
  if comms.isEmpty then return none
  let .app F k := e | return none
  let some key := headKey? F | return none
  for c in comms do
    unless c.key == key && c.arity == F.getAppNumArgs do continue
    let ok ← withNewMCtxDepth do
      let (_, _, rhs, _) ← c.inst
      let .app F' _ := rhs | return false
      withReducible <| isDefEq F' F
    if ok then return some { head := F, comm? := some c, cont := k }
  return none

private meta def sample? (comms : Array Comm) (e : Expr) : MetaM (Option Sample) := do
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``Bind.bind 6 then
    let args := e.getAppArgs
    if args[0]!.cleanupAnnotations.isConstOf ``PMF then
      return some { head := args[4]!, cont := args[5]! }
  match_expr e with
  | PMF.bind _ _ p f => return some { head := p, cont := f }
  | PMF.map α _ g p =>
    let n := if let .lam m .. := g then m else `x
    let cont ← withLocalDeclD n α fun x => do
      mkLambdaFVars #[x] (← mkAppM ``PMF.pure #[g.beta #[x]])
    return some { head := p, cont }
  | _ => customSample? comms e

private meta def withBody {α : Type} (f : Expr) (k : Expr → Expr → MetaM α) : MetaM α := do
  let .forallE n dom _ _ ← whnf (← inferType f)
    | throwError "pmf_swap: expected a continuation, got{indentExpr f}"
  let n := if let .lam m .. := f then m else n
  withLocalDeclD n dom fun x => k x (f.beta #[x])

private meta def outcomeType (p : Expr) : MetaM Expr := do
  let ty ← instantiateMVars (← inferType p)
  let .app (.const ``PMF _) α := ty
    | throwError "pmf_swap: expected a distribution `PMF α`, got{indentExpr p}\n\
        of type{indentExpr ty}"
  return α

private meta def Pat.sampleType (p : Pat) : MetaM Expr := do
  if p.comm?.isNone then return ← outcomeType p.head
  let .forallE _ kTy _ _ ← whnf (← inferType p.head)
    | throwError "pmf_swap: internal error: a sampler is not a function"
  let .forallE _ α _ _ ← whnf kTy
    | throwError "pmf_swap: internal error: a continuation is not a function"
  return α

private meta def Pat.front (p : Pat) (k : Expr) : MetaM Expr :=
  if p.comm?.isSome then return mkApp p.head k else mkAppM ``PMF.bind #[p.head, k]

private meta def stepCongr (p : Pat) (f h : Expr) : MetaM Expr := do
  let F ← withLocalDeclD `k (← inferType f) fun k => do mkLambdaFVars #[k] (← p.front k)
  mkCongrArg F h

private meta def sameHead (p q : Pat) : MetaM Bool := do
  if p.comm?.isSome != q.comm?.isSome then return false
  withNewMCtxDepth <| withReducible <| isDefEq p.head q.head

private meta partial def findDepths (comms : Array Comm) (q : Pat) (e : Expr) (depth : Nat := 0) :
    MetaM (Array Nat) := do
  let some s ← sample? comms e | return #[]
  let here ← sameHead s.toPat q
  if q.comm?.isSome && s.comm?.isSome then return if here then #[depth] else #[]
  let rest ← withBody s.cont fun _ body => findDepths comms q body (depth + 1)
  return if here then #[depth] ++ rest else rest

private meta partial def firstDepth? (q e : Expr) (depth : Nat := 0) : MetaM (Option Nat) := do
  let some s ← sample? #[] e | return none
  if ← withReducible <| isDefEq s.head q then return some depth
  withBody s.cont fun _ body => firstDepth? q body (depth + 1)

private meta def commProof (c : Comm) (lhs rhs : Expr) : MetaM Expr := do
  let (pf, l, r, ms) ← c.inst
  unless ← isDefEq l lhs <&&> isDefEq r rhs do
    throwError "pmf_swap: {c.stx} does not prove{indentExpr (← mkEq lhs rhs)}"
  synthInstances ms
  let pf ← instantiateMVars pf
  if pf.hasExprMVar then
    throwError "pmf_swap: {c.stx} does not determine all of its arguments in{indentExpr lhs}"
  return pf

private meta def swapProof (p q : Pat) (G lhs rhs : Expr) : MetaM Expr :=
  match p.comm?, q.comm? with
  | none, none => mkAppM ``PMF.bind_comm #[p.head, q.head, G]
  | none, some c => commProof c lhs rhs
  | some c, none => do mkEqSymm (← commProof c rhs lhs)
  | some _, some _ => throwError "pmf_swap: internal error: two samplers do not commute"

private meta partial def hoistAt (comms : Array Comm) (q : Pat) (e : Expr) :
    Nat → MetaM (Expr × Expr)
  | 0 => do
    let some s ← sample? comms e | throwError "pmf_swap: internal error: no sample to move"
    let e' ← q.front s.cont
    return (e', ← mkExpectedTypeHint (← mkEqRefl e) (← mkEq e e'))
  | k + 1 => do
    let some s ← sample? comms e | throwError "pmf_swap: internal error: no sample to move"
    let p := s.toPat
    let (hcont, G) ← withBody s.cont fun x body => do
      let (inner, h) ← hoistAt comms q body k
      return (← mkLambdaFVars #[x] h, ← mkLambdaFVars #[x] inner.appArg!)
    let h₁ ← stepCongr p s.cont (← mkFunExt hcont)
    let .forallE xName xTy _ _ ← whnf (← inferType s.cont)
      | throwError "pmf_swap: internal error: continuation is not a function"
    let xName := if let .lam m .. := s.cont then m else xName
    let yName ← withBody s.cont fun x _ => do
      return if let .lam n .. := G.beta #[x] then n else `y
    let lhs ← p.front (← withLocalDeclD xName xTy fun x => do
      mkLambdaFVars #[x] (← q.front (G.beta #[x])))
    let e' ← q.front (← withLocalDeclD yName (← q.sampleType) fun y => do
      let pCont ← withLocalDeclD xName xTy fun x => do mkLambdaFVars #[x] (G.beta #[x, y])
      mkLambdaFVars #[y] (← p.front pCont))
    let h₂ ← swapProof p q G lhs e'
    return (e', ← mkExpectedTypeHint (← mkEqTrans h₁ h₂) (← mkEq e e'))

private meta abbrev Alignment := Pat × Nat × Nat

private meta def alignments (comms : Array Comm) (lhs rhs : Expr) : MetaM (Array Alignment) := do
  if let some s ← sample? comms rhs then
    let ks ← findDepths comms s.toPat lhs
    unless ks.isEmpty do return ks.map ((s.toPat, ·, 0))
  if let some s ← sample? comms lhs then
    return (← findDepths comms s.toPat rhs).map ((s.toPat, 0, ·))
  return #[]

private meta partial def independentHeads (comms : Array Comm) (e : Expr)
    (earlier : Array Expr := #[]) : MetaM (Array Pat) := do
  let some s ← sample? comms e | return #[]
  let dep := earlier.any fun x => s.head.containsFVar x.fvarId!
  let rest ← withBody s.cont fun x body => independentHeads comms body (earlier.push x)
  return if dep then rest else #[s.toPat] ++ rest

private meta def forced? (comms : Array Comm) (lhs rhs : Expr) : MetaM (Option Alignment) := do
  for q in ← independentHeads comms rhs do
    let kls ← findDepths comms q lhs
    let krs ← findDepths comms q rhs
    if let (#[kl], #[kr]) := (kls, krs) then return some (q, kl, kr)
  return none

private meta def realize (comms : Array Comm) (lhs rhs : Expr) :
    Alignment → MetaM (Pat × Expr × Expr × Expr × Expr)
  | (q, kl, kr) => do
    let (lhs', hl) ← hoistAt comms q lhs kl
    let (rhs', hr) ← hoistAt comms q rhs kr
    return (q, lhs'.appArg!, rhs'.appArg!, hl, hr)

private meta def combine (lhs rhs : Expr) (q : Pat) (f hl hr h : Expr) : MetaM Expr := do
  let hmid ← stepCongr q f h
  let pf ← mkEqTrans (← mkEqTrans hl hmid) (← mkEqSymm hr)
  mkExpectedTypeHint pf (← mkEq lhs rhs)

private meta def searchBudget : Nat := 256

private meta partial def search (comms : Array Comm) (fuel : IO.Ref Nat) (lhs rhs : Expr) :
    MetaM (Option Expr) := do
  if (← fuel.get) == 0 then return none
  fuel.modify (· - 1)
  if ← withNewMCtxDepth <| withReducible <| isDefEq lhs rhs then
    return some (← mkExpectedTypeHint (← mkEqRefl lhs) (← mkEq lhs rhs))
  for a in ← alignments comms lhs rhs do
    let some (q, f, g, hl, hr) ←
        if comms.isEmpty then some <$> realize comms lhs rhs a
        else observing? (realize comms lhs rhs a) | continue
    let h? ← withBody f fun x fx => do
      let some h ← search comms fuel fx (g.beta #[x]) | return none
      return some (← mkLambdaFVars #[x] h)
    if let some h := h? then
      return some (← combine lhs rhs q f hl hr (← mkFunExt h))
  return none

private meta def peel? (comms : Array Comm) (goal : MVarId) (forcedOnly := false) :
    MetaM (Option (FVarId × Nat × MVarId)) :=
  goal.withContext do
    let some (_, lhs, rhs) := (← instantiateMVars (← goal.getType)).cleanupAnnotations.eq?
      | return none
    let some a ← (do
        if let some a ← forced? comms lhs rhs then return some a
        if forcedOnly then return none
        return (← alignments comms lhs rhs)[0]?) | return none
    let (q, f, g, hl, hr) ← realize comms lhs rhs a
    let ty ← withBody f fun x fx => do mkForallFVars #[x] (← mkEq fx (g.beta #[x]))
    let m ← mkFreshExprSyntheticOpaqueMVar ty (← goal.getTag)
    goal.assign (← combine lhs rhs q f hl hr (← mkFunExt m))
    let (x, goal') ← m.mvarId!.intro1
    return some (x, a.2.2, goal')

private meta inductive Closed where
  | closed
  | noMatching
  | outOfBudget

private meta partial def closeGo (comms : Array Comm) (g : MVarId) : MetaM Closed := g.withContext do
  let some (_, lhs, rhs) := (← instantiateMVars (← g.getType)).cleanupAnnotations.eq?
    | return .noMatching
  let fuel ← IO.mkRef searchBudget
  if let some pf ← search comms fuel lhs rhs then
    g.assign pf
    return .closed
  if (← fuel.get) != 0 then return .noMatching
  let some (_, _, g') ← peel? comms g (forcedOnly := true) | return .outOfBudget
  closeGo comms g'

private meta def close (comms : Array Comm) (goal : MVarId) : MetaM Closed := do
  let s ← saveState
  let r ← closeGo comms goal
  unless r matches .closed do s.restore
  return r

private meta partial def chainMsgs (comms : Array Comm) (e : Expr)
    (earlier : Array Expr := #[]) : MetaM (Array MessageData) := do
  let some s ← sample? comms e | return #[]
  let dep := earlier.any fun x => s.head.containsFVar x.fvarId!
  let msg ← addMessageContext
    m!"{s.head}{if dep then " (depends on an earlier sample)" else ""}"
  let rest ← withBody s.cont fun x body => chainMsgs comms body (earlier.push x)
  return #[msg] ++ rest

private meta def noCommonSample (comms : Array Comm) (lhs rhs : Expr) : MetaM MessageData := do
  let ls ← chainMsgs comms lhs
  let rs ← chainMsgs comms rhs
  if ls.isEmpty || rs.isEmpty then
    return m!"pmf_swap: both sides must be chains of `PMF.bind` or `OracleComp` binds.\n\
      Left side:{indentExpr lhs}\nRight side:{indentExpr rhs}"
  let list (ms : Array MessageData) := indentD (MessageData.joinSep ms.toList Format.line)
  return m!"pmf_swap: the two sides have no independent sample in common.\n\
    Left side samples:{list ls}\nRight side samples:{list rs}\n\
    A sample can move to the front only when its distribution does not depend on earlier samples."

private meta def origPos (stripped : Array Nat) (k : Nat) : Nat := Id.run do
  let mut seen := 0
  for i in [0:k + stripped.size + 1] do
    if stripped.contains i then continue
    if seen == k then return i
    seen := seen + 1
  return k + stripped.size

/-! ### VCVio `OracleComp` / `EvalDistEq` (`=ᵈ`) and `𝒟[·] = 𝒟[·]` chain engine -/

private meta def isOracleCompHead (e : Expr) : MetaM Bool := do
  let c := e.cleanupAnnotations
  if c.isAppOf ``OracleComp then return true
  return (← whnfR c).isAppOf ``PFunctor.FreeM

private meta def ocSample? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``Bind.bind 6 then
    let args := e.getAppArgs
    if ← isOracleCompHead args[0]! then
      return some (args[4]!, args[5]!)
  return none

private meta def ocSameHead (p q : Expr) : MetaM Bool :=
  withNewMCtxDepth <| withReducible <| isDefEq p q

private meta partial def ocFindDepths (q e : Expr) (depth : Nat := 0) : MetaM (Array Nat) := do
  let some (p, f) ← ocSample? e | return #[]
  let here ← ocSameHead p q
  let rest ← withBody f fun _ body => ocFindDepths q body (depth + 1)
  return if here then #[depth] ++ rest else rest

private meta partial def ocFirstDepth? (q e : Expr) (depth : Nat := 0) : MetaM (Option Nat) := do
  let some (p, f) ← ocSample? e | return none
  if ← withReducible <| isDefEq p q then return some depth
  withBody f fun _ body => ocFirstDepth? q body (depth + 1)

private meta def mkEvalDistEq (lhs rhs : Expr) : MetaM Expr :=
  mkAppM ``EvalDistEq #[lhs, rhs]

private meta partial def ocHoistAt (q e : Expr) : Nat → MetaM (Expr × Expr)
  | 0 => do
    let some (_, f) ← ocSample? e | throwError "pmf_swap: internal error: no OracleComp bind"
    let e' ← mkAppM ``Bind.bind #[q, f]
    let pf ← mkAppM ``EvalDistEq.refl #[e]
    return (e', ← mkExpectedTypeHint pf (← mkEvalDistEq e e'))
  | k + 1 => do
    let some (p, f) ← ocSample? e | throwError "pmf_swap: internal error: no OracleComp bind"
    let (hcont, G) ← withBody f fun x body => do
      let (inner, h) ← ocHoistAt q body k
      return (← mkLambdaFVars #[x] h, ← mkLambdaFVars #[x] inner.appArg!)
    let h₁ ← mkAppM ``EvalDistEq.bind_right #[p, hcont]
    let .forallE xName xTy _ _ ← whnf (← inferType f)
      | throwError "pmf_swap: internal error: continuation is not a function"
    let xName := if let .lam m .. := f then m else xName
    let yName ← withBody f fun x _ => do
      return if let .lam n .. := G.beta #[x] then n else `y
    let qTy ← whnfR (← inferType q)
    let yTy := qTy.appArg!
    let e' ← mkAppM ``Bind.bind #[q, ← withLocalDeclD yName yTy fun y => do
      let pCont ← withLocalDeclD xName xTy fun x => do mkLambdaFVars #[x] (G.beta #[x, y])
      mkLambdaFVars #[y] (← mkAppM ``Bind.bind #[p, pCont])]
    let h₂ ← mkAppM ``OracleComp.EvalDistEq.bind_bind_swap #[p, q, G]
    let pf ← mkAppM ``EvalDistEq.trans #[h₁, h₂]
    return (e', ← mkExpectedTypeHint pf (← mkEvalDistEq e e'))

private meta def ocAlignments (lhs rhs : Expr) : MetaM (Array (Expr × Nat × Nat)) := do
  if let some (p, _) ← ocSample? rhs then
    let ks ← ocFindDepths p lhs
    unless ks.isEmpty do return ks.map ((p, ·, 0))
  if let some (p, _) ← ocSample? lhs then
    return (← ocFindDepths p rhs).map ((p, 0, ·))
  return #[]

private meta partial def ocIndependentHeads (e : Expr) (earlier : Array Expr := #[]) :
    MetaM (Array Expr) := do
  let some (p, f) ← ocSample? e | return #[]
  let dep := earlier.any fun x => p.containsFVar x.fvarId!
  let rest ← withBody f fun x body => ocIndependentHeads body (earlier.push x)
  return if dep then rest else #[p] ++ rest

private meta def ocForced? (lhs rhs : Expr) : MetaM (Option (Expr × Nat × Nat)) := do
  for q in ← ocIndependentHeads rhs do
    let kls ← ocFindDepths q lhs
    let krs ← ocFindDepths q rhs
    if let (#[kl], #[kr]) := (kls, krs) then return some (q, kl, kr)
  return none

private meta def ocCombine (lhs rhs q hl hr hcont : Expr) : MetaM Expr := do
  let hmid ← mkAppM ``EvalDistEq.bind_right #[q, hcont]
  let h1 ← mkAppM ``EvalDistEq.trans #[hl, hmid]
  let hsymm ← mkAppM ``EvalDistEq.symm #[hr]
  let pf ← mkAppM ``EvalDistEq.trans #[h1, hsymm]
  mkExpectedTypeHint pf (← mkEvalDistEq lhs rhs)

private meta partial def ocSearch (fuel : IO.Ref Nat) (lhs rhs : Expr) : MetaM (Option Expr) := do
  if (← fuel.get) == 0 then return none
  fuel.modify (· - 1)
  if ← withNewMCtxDepth <| withReducible <| isDefEq lhs rhs then
    let pf ← mkAppM ``EvalDistEq.refl #[lhs]
    return some (← mkExpectedTypeHint pf (← mkEvalDistEq lhs rhs))
  for (q, kl, kr) in ← ocAlignments lhs rhs do
    let some (lhs', hl) ← observing? (ocHoistAt q lhs kl) | continue
    let some (rhs', hr) ← observing? (ocHoistAt q rhs kr) | continue
    let f := lhs'.appArg!
    let g := rhs'.appArg!
    let h? ← withBody f fun x fx => do
      let some h ← ocSearch fuel fx (g.beta #[x]) | return none
      return some (← mkLambdaFVars #[x] h)
    if let some h := h? then
      return some (← ocCombine lhs rhs q hl hr h)
  return none

private meta def ocPeel? (goal : MVarId) (forcedOnly := false) :
    MetaM (Option (FVarId × Nat × MVarId)) :=
  goal.withContext do
    let target := (← instantiateMVars (← goal.getType)).cleanupAnnotations
    unless target.isAppOfArity ``EvalDistEq 9 do return none
    let args := target.getAppArgs
    let lhs := args[7]!
    let rhs := args[8]!
    let some (q, kl, kr) ← (do
        if let some a ← ocForced? lhs rhs then return some a
        if forcedOnly then return none
        return (← ocAlignments lhs rhs)[0]?) | return none
    let (lhs', hl) ← ocHoistAt q lhs kl
    let (rhs', hr) ← ocHoistAt q rhs kr
    let f := lhs'.appArg!
    let g := rhs'.appArg!
    let ty ← withBody f fun x fx => do mkForallFVars #[x] (← mkEvalDistEq fx (g.beta #[x]))
    let m ← mkFreshExprSyntheticOpaqueMVar ty (← goal.getTag)
    goal.assign (← ocCombine lhs rhs q hl hr m)
    let (x, goal') ← m.mvarId!.intro1
    return some (x, kr, goal')

private meta partial def ocCloseGo (g : MVarId) : MetaM Closed := g.withContext do
  let target := (← instantiateMVars (← g.getType)).cleanupAnnotations
  unless target.isAppOfArity ``EvalDistEq 9 do return .noMatching
  let args := target.getAppArgs
  let lhs := args[7]!
  let rhs := args[8]!
  let fuel ← IO.mkRef searchBudget
  if let some pf ← ocSearch fuel lhs rhs then
    g.assign pf
    return .closed
  if (← fuel.get) != 0 then return .noMatching
  let some (_, _, g') ← ocPeel? g (forcedOnly := true) | return .outOfBudget
  ocCloseGo g'

private meta def ocClose (goal : MVarId) : MetaM Closed := do
  let s ← saveState
  let r ← ocCloseGo goal
  unless r matches .closed do s.restore
  return r

/-- Extract `(mx, my)` if `target` is `𝒟[mx] = 𝒟[my]` where both are `OracleComp` computations. -/
private meta def matchEvalDistEqGoal? (target : Expr) : MetaM (Option (Expr × Expr)) := do
  let some (_, lhs, rhs) := target.cleanupAnnotations.eq? | return none
  let l := lhs.cleanupAnnotations
  let r := rhs.cleanupAnnotations
  if l.isAppOf ``evalDist && l.isApp && r.isAppOf ``evalDist && r.isApp then
    let mx := l.appArg!
    let my := r.appArg!
    if (← isOracleCompHead (← inferType mx)) && (← isOracleCompHead (← inferType my)) then
      return some (mx, my)
  return none

/-- Reorder independent samples in a `PMF` equality, `EvalDistEq` (`=ᵈ`), or `𝒟[·] = 𝒟[·]` goal. -/
syntax (name := pmfSwap) "pmf_swap" (" [" term,* "]")? (" with" (ppSpace colGt binderIdent)+)? :
  tactic

@[inherit_doc pmfSwap]
elab_rules : tactic
  | `(tactic| pmf_swap $[[$hs,*]]? $[with $xs*]?) => do
    let names : Array (Option Name) := (xs.getD #[]).map fun
      | `(binderIdent| $n:ident) => some n.getId
      | _ => none
    let goal ← getMainGoal
    let origTarget ← goal.withContext do instantiateMVars (← goal.getType)
    let origClean := origTarget.cleanupAnnotations
    -- Branch A: VCVio `EvalDistEq` (`=ᵈ`) or `𝒟[mx] = 𝒟[my]`
    let ocGoal? : Option MVarId ← do
      if origClean.isAppOfArity ``EvalDistEq 9 then
        pure (some goal)
      else if (← goal.withContext (matchEvalDistEqGoal? origClean)).isSome then
        goal.withContext do
          let some (mx, my) ← matchEvalDistEqGoal? origClean | return none
          let eqTy ← mkEvalDistEq mx my
          let m ← mkFreshExprSyntheticOpaqueMVar eqTy (← goal.getTag)
          let pf ← mkAppM ``EvalDistEq.evalDist_eq #[m]
          goal.assign pf
          pure (some m.mvarId!)
      else
        pure none
    if let some ocGoal := ocGoal? then
      if ((hs.map (·.getElems)).getD #[]).size > 0 then
        throwError "pmf_swap: custom sampler lemmas `[...]` are only supported on `PMF` goals"
      if names.isEmpty then
        match ← ocClose ocGoal with
        | .closed => replaceMainGoal []; return
        | .outOfBudget => throwError "pmf_swap: search budget ({searchBudget} steps) exhausted."
        | .noMatching => pure ()
      let mut g := ocGoal
      let mut stripped : Array (FVarId × Nat) := #[]
      repeat
        if !names.isEmpty && stripped.size == names.size then break
        let some (x, kr, g') ← ocPeel? g | break
        stripped := stripped.push (x, origPos (stripped.map (·.2)) kr)
        g := g'
      if stripped.isEmpty then
        throwError "pmf_swap: no independent `OracleComp` bind in common.{indentExpr origTarget}"
      for (x, _) in stripped.qsort (·.2 < ·.2), n? in names do
        if let some n := n? then g ← g.rename x n
      if stripped.size < names.size then
        g.withContext do
          throwError "pmf_swap: only {stripped.size} of the {names.size} named samples can be \
            stripped; what remains is{indentExpr (← instantiateMVars (← g.getType))}"
      if names.isEmpty then
        let s ← saveState
        try
          let t ← g.withContext do instantiateMVars (← g.getType)
          if t.cleanupAnnotations.isAppOfArity ``EvalDistEq 9 then
            let a := t.cleanupAnnotations.getAppArgs
            if ← g.withContext (withReducible <| isDefEq a[7]! a[8]!) then
              g.withContext do g.assign (← mkAppM ``EvalDistEq.refl #[a[7]!])
              replaceMainGoal []
              return
        catch _ => s.restore
      replaceMainGoal [g]
      return
    -- Branch B: Mathlib `PMF` equality
    let comms ← ((hs.map (·.getElems)).getD #[]).mapM fun h => elabComm h
    goal.withContext do
      let some (ty, lhs, rhs) := origClean.eq?
        | throwError "pmf_swap: expected a `PMF` equality, `EvalDistEq`, or `𝒟[·] = 𝒟[·]` \
            goal{indentExpr origTarget}"
      unless (← whnfR ty).isAppOf ``PMF do
        throwError "pmf_swap: expected a `PMF`, `EvalDistEq`, or `𝒟[·] = 𝒟[·]` goal, \
          got equation in{indentExpr ty}"
      if names.isEmpty then
        match ← close comms goal with
        | .closed => replaceMainGoal []; return
        | .outOfBudget => throwError "pmf_swap: search budget ({searchBudget} steps) exhausted."
        | .noMatching => pure ()
      let mut g := goal
      let mut stripped : Array (FVarId × Nat) := #[]
      repeat
        if !names.isEmpty && stripped.size == names.size then break
        let some (x, kr, g') ← peel? comms g | break
        stripped := stripped.push (x, origPos (stripped.map (·.2)) kr)
        g := g'
      if stripped.isEmpty then throwError (← noCommonSample comms lhs rhs)
      for (x, _) in stripped.qsort (·.2 < ·.2), n? in names do
        if let some n := n? then g ← g.rename x n
      if stripped.size < names.size then
        g.withContext do
          throwError "pmf_swap: only {stripped.size} of the {names.size} named samples can be \
            stripped; what remains is{indentExpr (← instantiateMVars (← g.getType))}"
      if names.isEmpty then
        let s ← saveState
        try
          g.refl
          replaceMainGoal []
          return
        catch _ => s.restore
      replaceMainGoal [g]

/-- An occurrence `(occ := n)` of a distribution, counted from 1. -/
syntax pmfHoistOcc := atomic("(" &"occ") " := " num ")"

/-- Move independent samples of `q` (`PMF α` or `OracleComp spec α` inside `𝒟[·]`) to the front
of their bind chains. -/
syntax (name := pmfHoist) "pmf_hoist " (pmfHoistOcc ppSpace)? term
  (Lean.Parser.Tactic.location)? : tactic

@[inherit_doc pmfHoist]
elab_rules : tactic
  | `(tactic| pmf_hoist $[(occ := $n?)]? $qStx $[$loc]?) => withMainContext do
    let occ? := n?.map (·.getNat)
    if occ? == some 0 then throwError "pmf_hoist: occurrences are counted from 1"
    let q ← instantiateMVars (← elabTerm qStx none (mayPostpone := true))
    if ← isOracleCompHead (← inferType q) then
      -- Hoist inside `𝒟[...]` subexpressions via `EvalDistEq.evalDist_eq`.
      let hoisted ← IO.mkRef false
      let seen ← IO.mkRef 0
      let methods : Simp.Methods := {
        pre := fun e => do
          if occ?.isSome && (← hoisted.get) then return .done { expr := e }
          unless e.isAppOf ``evalDist && e.isApp do return .continue
          let prog := e.appArg!
          unless ← isOracleCompHead (← inferType prog) do return .continue
          let some k ← ocFirstDepth? q prog | return .continue
          let q ← instantiateMVars q
          let mut k := k
          if let some n := occ? then
            let ks ← ocFindDepths q prog
            if ks.isEmpty then return .continue
            let before ← seen.get
            seen.set (before + ks.size)
            if before + ks.size < n then return .done { expr := e }
            k := ks[n - 1 - before]!
            if k == 0 then
              throwError "pmf_hoist: sample {n} of{indentExpr q}\nis already at the front"
          if k == 0 then return .continue
          let (prog', hEqD) ← ocHoistAt q prog k
          let pf ← mkAppM ``EvalDistEq.evalDist_eq #[hEqD]
          let e' := mkApp e.appFn! prog'
          hoisted.set true
          let r : Simp.Result := { expr := e', proof? := some (← mkExpectedTypeHint pf (← mkEq e e')) }
          return if occ?.isSome then .done r else .visit r }
      let ctx ← Simp.mkContext
        { zeta := false, iota := false, proj := false, memoize := occ?.isNone }
      let run (e : Expr) : MetaM Simp.Result := do
        hoisted.set false
        seen.set 0
        let (r, _) ← Simp.main e ctx (methods := methods)
        unless ← hoisted.get do
          throwError "pmf_hoist: no sample of{indentExpr q}\ncan move toward the front of its `𝒟[·]` chain"
        return r
      withLocation (expandOptLocation (mkOptionalNode loc))
        (atLocal := fun h => do
          let goal ← getMainGoal
          let r ← run (← instantiateMVars (← h.getType))
          match ← applySimpResultToLocalDecl goal h r false with
          | none => replaceMainGoal []
          | some (_, g) => replaceMainGoal [g])
        (atTarget := do
          let goal ← getMainGoal
          let target ← instantiateMVars (← goal.getType)
          let goal ← applySimpResultToTarget goal target (← run target)
          try withReducible goal.refl; replaceMainGoal []
          catch _ => replaceMainGoal [goal])
        (failed := fun _ => throwError "pmf_hoist: no sample of{indentExpr q}\ncan move")
      return
    discard <| outcomeType q
    let hoisted ← IO.mkRef false
    let seen ← IO.mkRef 0
    let methods : Simp.Methods := {
      pre := fun e => do
        if occ?.isSome && (← hoisted.get) then return .done { expr := e }
        let some k ← firstDepth? q e | return .continue
        let q ← instantiateMVars q
        let mut k := k
        if let some n := occ? then
          let ks ← findDepths #[] { head := q } e
          if ks.isEmpty then return .continue
          let before ← seen.get
          seen.set (before + ks.size)
          if before + ks.size < n then return .done { expr := e }
          k := ks[n - 1 - before]!
          if k == 0 then
            throwError "pmf_hoist: sample {n} of{indentExpr q}\nis already at the front of its \
              chain"
        if k == 0 then return .continue
        let (e', pf) ← hoistAt #[] { head := q } e k
        hoisted.set true
        let r : Simp.Result := { expr := e', proof? := some pf }
        return if occ?.isSome then .done r else .visit r }
    let ctx ← Simp.mkContext
      { zeta := false, iota := false, proj := false, memoize := occ?.isNone }
    let run (e : Expr) : MetaM Simp.Result := do
      hoisted.set false
      seen.set 0
      let (r, _) ← Simp.main e ctx (methods := methods)
      unless ← hoisted.get do
        let q ← instantiateMVars q
        if let some n := occ? then
          throwError "pmf_hoist: there is no sample {n} of{indentExpr q}\n\
            the chains draw it independently {← seen.get} times"
        throwError "pmf_hoist: no sample of{indentExpr q}\ncan move toward the front of its chain"
      return r
    withLocation (expandOptLocation (mkOptionalNode loc))
      (atLocal := fun h => do
        let goal ← getMainGoal
        let r ← run (← instantiateMVars (← h.getType))
        match ← applySimpResultToLocalDecl goal h r false with
        | none => replaceMainGoal []
        | some (_, g) => replaceMainGoal [g])
      (atTarget := do
        let goal ← getMainGoal
        let target ← instantiateMVars (← goal.getType)
        let goal ← applySimpResultToTarget goal target (← run target)
        try withReducible goal.refl; replaceMainGoal []
        catch _ => replaceMainGoal [goal])
      (failed := fun _ => throwError "pmf_hoist: no sample of{indentExpr q}\ncan move")

end Computational.Proofs.Tactics.PMFSwap
