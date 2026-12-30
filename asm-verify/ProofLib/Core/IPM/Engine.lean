/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import ProofLib.Core.IPM.Core
public import ProofLib.Core.Sep.Tree
public meta import ProofLib.Core.Sep.TacticsCore

/-!
# Deterministic IPM Metaprogramming Engine (`ProofLib.IPM.Engine`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, `0` TCB edits).
- **Design**:
  - Multi-logic registry (`IpmOpsNames`, `registerIpmOps`, `findIpmOpsForProp?`) mirroring
    `AtomSep.registerSepOps`, so one shared engine and tactic suite drives `AtomSep.SepProp`
    and any other registered `IpmLogic` carrier with zero duplicated code.
  - `O(log n)` constructive `Env` reflection (`pullEnvBy?`, `splitEnvBy`, `envLeaves`).
  - Iris-style pretty printer (`@[app_delab AtomSep.IPM.EnvsEntails]`) showing named persistent (`□`)
    and spatial hypotheses above `⊢ Q`.
  - Two-tier deterministic framing (`iFrameCore`):
    1. Fast `O(n log n)` named-environment pass matching goal conjuncts against persistent `Δp`
       (duplicating) and spatial `Δs` (consuming) while keeping unmatched named hypotheses intact.
    2. Optional closing / sub-slice carving fallback via `ProofLib.Sep.Tactics.sepFrameCore`
       (inheriting multi-logic `SpatialPlanner`, byte-slice carving/coalescing, and `StackBelow`).
-/

public section

/-- Display syntax categories for clean Iris-style IPM proof states. -/
declare_syntax_cat ipmPersLine
declare_syntax_cat ipmSpatLine
syntax "□ " ident " : " term : ipmPersLine
syntax ident " : " term : ipmSpatLine
syntax (name := ipmGoalView)
  "IPM" (ppLine ipmPersLine)* ppLine "────────────────────────" (ppLine ipmSpatLine)* ppLine "⊢ " term : term

end

public meta section

set_option autoImplicit false

namespace AtomSep.IPM.Engine

open Lean Meta Elab Tactic PrettyPrinter Delaborator SubExpr
open AtomSep.IPM

/-! ## 0. Multi-Logic Registry (`IpmOpsNames` & `IpmCtx`) -/

/-- Constant-name descriptor binding a concrete sealed separation logic (such as `AtomSep.SepProp`
    or another ISA's separation-logic carrier) to the shared deterministic IPM engine and tactic
    language. -/
structure IpmOpsNames where
  propTy             : Name
  ipmInst            : Name
  entails            : Name
  entailsRefl        : Name
  entailsTrans       : Name
  entailsOfEq        : Name
  affineElim         : Name
  emp                : Name
  pure               : Name
  sepConj            : Name
  sepImp             : Name
  sepImpMono         : Name
  sepAnd             : Name
  sepOr              : Name
  pers               : Name
  bupd               : Name
  persistentClass    : Name
  ptsTo              : Name
  ptsToUninit        : Name
  sepExists          : Name
  sepExistsElim      : Name
  sepExistsIntro     : Name
  sepExistsSepConjL  : Name
  sepForall          : Name
  sepForallIntro     : Name
  sepForallElim      : Name
  persEmpSimp        : Name
  persSepConjSimp    : Name
  empSepConjSimp     : Name
  sepConjEmpSimp     : Name
  reaches?           : Option Name := none
  startReaches?      : Option Name := none
  ptsToFocusWand?       : Option Name := none
  ptsToFocusZeroWand?   : Option Name := none
  ptsToFocusRoWand?     : Option Name := none
  ptsToFocusRoZeroWand? : Option Name := none
  ptsToFocusRoPers?     : Option Name := none
  ptsToFocusRoZeroPers? : Option Name := none
  deriving Inhabited

initialize ipmOpsExt : SimplePersistentEnvExtension IpmOpsNames (Array IpmOpsNames) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun as => as.foldl (· ++ ·) #[]
    addEntryFn := fun s e =>
      match s.findIdx? (fun x => x.propTy == e.propTy) with
      | some idx => s.set! idx e
      | none => s.push e
  }

/-- Register an `IpmOpsNames` descriptor for a concrete `IpmLogic` carrier. -/
def registerIpmOps (ops : IpmOpsNames) : CoreM Unit :=
  modifyEnv (ipmOpsExt.addEntry · ops)

/-- Return all registered `IpmOpsNames` descriptors in registration order. -/
def getAllIpmOps : CoreM (Array IpmOpsNames) := do
  return ipmOpsExt.getState (← getEnv)

/-- Look up the `IpmOpsNames` descriptor for a proposition carrier `propTy`. -/
def findIpmOpsForProp? (propTy : Expr) : MetaM (Option IpmOpsNames) := do
  let p := (← instantiateMVars propTy).cleanupAnnotations
  let all ← getAllIpmOps
  for ops in all do
    if p.isConstOf ops.propTy then
      return some ops
  let pWhnf ← withReducible <| whnf p
  if pWhnf != p then
    for ops in all do
      if pWhnf.isConstOf ops.propTy then
        return some ops
  let pFull ← whnf pWhnf
  if pFull != pWhnf then
    for ops in all do
      if pFull.isConstOf ops.propTy then
        return some ops
  return none

/-- Active logic context for a single `EnvsEntails` goal.
    `ops = some o` uses the registered concrete carrier constants; `ops = none` runs in
    polymorphic `[IpmLogic Prop_]` fallback mode directly over `IpmLogic.*` projections. -/
structure IpmCtx where
  propTy : Expr
  inst   : Expr
  ops    : Option IpmOpsNames := none

/-- Bounded size estimate of `e`, stopping as soon as `limit` nodes are visited. -/
private partial def exprSizeCapped (e : Expr) (limit : Nat) : Nat :=
  let rec visit (e : Expr) (acc : Nat) : Nat :=
    if acc >= limit then acc
    else match e with
    | .app f a => visit a (visit f (acc + 1))
    | .lam _ t b _ => visit b (visit t (acc + 1))
    | .forallE _ t b _ => visit b (visit t (acc + 1))
    | .letE _ t v b _ => visit b (visit v (visit t (acc + 1)))
    | .mdata _ b => visit b (acc + 1)
    | .proj _ _ b => visit b (acc + 1)
    | _ => acc + 1
  visit e 0

/-- Bounded count of occurrences of loose bound variable `idx` in `e`, stopping early at `limit`
    or after `maxSteps` visited nodes (conservatively returning `limit` if `maxSteps` runs out). -/
private partial def countLooseBVarCapped (e : Expr) (idx : Nat) (limit : Nat)
    (maxSteps : Nat := 8192) : Nat :=
  let rec visit (e : Expr) (depth acc fuel : Nat) : Nat × Nat :=
    if acc >= limit || e.looseBVarRange <= depth then (acc, fuel)
    else if fuel == 0 then (limit, 0)
    else
      let fuel := fuel - 1
      match e with
      | .bvar i => (if i == depth then acc + 1 else acc, fuel)
      | .app f a =>
        let (acc, fuel) := visit f depth acc fuel
        visit a depth acc fuel
      | .lam _ t b _ =>
        let (acc, fuel) := visit t depth acc fuel
        visit b (depth + 1) acc fuel
      | .forallE _ t b _ =>
        let (acc, fuel) := visit t depth acc fuel
        visit b (depth + 1) acc fuel
      | .letE _ t v b _ =>
        let (acc, fuel) := visit t depth acc fuel
        let (acc, fuel) := visit v depth acc fuel
        visit b (depth + 1) acc fuel
      | .mdata _ b => visit b depth acc fuel
      | .proj _ _ b => visit b depth acc fuel
      | _ => (acc, fuel)
  (visit e idx 0 maxSteps).1

/-- Strip leading annotations (`mdata`) and `let`/`have` (`Expr.letE`) binders from `e`,
    bounded by `maxDepth` binders and `maxExpansion` duplicated AST nodes so repeated bindings
    of a large value cannot blow up expression size. Preserves definitional equality
    (`letE _ _ v b _ ≡ b[v/#0]`). -/
def stripHeadLets (e : Expr) (maxDepth : Nat := 32) (maxExpansion : Nat := 8192) : Expr :=
  let e0 := e.cleanupAnnotations
  match e0 with
  | .letE .. => go e0 maxDepth maxExpansion
  | _ => e0
where
  go (cur : Expr) : Nat → Nat → Expr
    | 0, _ => cur.cleanupAnnotations
    | depth + 1, budget =>
      let cur := cur.cleanupAnnotations
      match cur with
      | .letE _ _ val body _ =>
        if !body.hasLooseBVar 0 then
          go (body.instantiate1 val) depth budget
        else
          let occ := countLooseBVarCapped body 0 (budget + 2)
          if occ <= 1 then
            go (body.instantiate1 val) depth budget
          else
            let extra := occ - 1
            let vSize := exprSizeCapped val (budget / extra + 1)
            let cost := vSize * extra
            if cost <= budget then
              go (body.instantiate1 val) depth (budget - cost)
            else
              cur
      | _ => cur

/-! ## 1b. Self-Naming Proposition (`named`) AST Helpers -/

/-- Match `AtomSep.IPM.named name P`, returning `(literalName?, body)`. -/
def isNamed? (e : Expr) : Option (Option String × Expr) :=
  match e.cleanupAnnotations.getAppFnArgs with
  | (``AtomSep.IPM.named, #[_, nmExpr, body]) =>
    let nm? := match nmExpr.cleanupAnnotations with
      | .lit (.strVal s) => some s
      | _ => none
    some (nm?, body)
  | _ => none

/-- Peel any leading `AtomSep.IPM.named` wrappers from `e` in `O(1)` (definitionally equal by `rfl`). -/
partial def stripHeadNamed (e : Expr) : Expr :=
  match isNamed? e with
  | some (_, body) => stripHeadNamed body
  | none => e

/-- Fast syntactic check whether `e` contains `AtomSep.IPM.named` anywhere. -/
def containsNamed (e : Expr) : Bool :=
  (e.find? fun sub => sub.isConstOf ``AtomSep.IPM.named).isSome

/-- Parsed tag kind for a `"tag" ∷ P` wrapper. -/
inductive NamedTag where
  | drop
  | pure (name : String)
  | pers (name : String)
  | spatial (name : String)
  | auto (name : String)
  deriving Inhabited, BEq

/-- Parse an embedded hypothesis tag:
    - `"_"` drops the conjunct;
    - `"%h"` explicitly introduces `⌜φ⌝` into Lean `LCtx`;
    - `"#h"` explicitly routes `□`/persistent into `Δp`;
    - `"!h"` forces the leaf to stay in spatial `Δs`;
    - `"h"` auto-routes `⌜φ⌝` → `LCtx`, `□`/persistent → `Δp`, else spatial `Δs`. -/
def parseNamedTag (raw : String) (pfx? : Option String := none) : NamedTag :=
  let withPfx (s : String) : String :=
    if s.isEmpty || s == "_" then s
    else match pfx? with
      | some pf => pf ++ s
      | none => s
  if raw == "_" then .drop
  else if raw.startsWith "%" then .pure (withPfx (raw.drop 1).toString)
  else if raw.startsWith "#" then .pers (withPfx (raw.drop 1).toString)
  else if raw.startsWith "!" then .spatial (withPfx (raw.drop 1).toString)
  else .auto (withPfx raw)

namespace IpmCtx

def ofOps (ops : IpmOpsNames) : IpmCtx where
  propTy := mkConst ops.propTy
  inst   := mkConst ops.ipmInst
  ops    := some ops

def ofPoly (propTy inst : Expr) : IpmCtx where
  propTy := propTy
  inst   := inst
  ops    := none

def mkEnvEmpty (c : IpmCtx) : Expr :=
  mkApp (mkConst ``Env.empty) c.propTy

def mkEnvLeaf (c : IpmCtx) (nameExpr p : Expr) : Expr :=
  mkApp3 (mkConst ``Env.leaf) c.propTy nameExpr p

def mkEnvNode (c : IpmCtx) (l r : Expr) : Expr :=
  mkApp3 (mkConst ``Env.node) c.propTy l r

def mkEnvMkNode (c : IpmCtx) (l r : Expr) : Expr :=
  mkApp3 (mkConst ``Env.mkNode) c.propTy l r

def mkEnvsEntails (c : IpmCtx) (Δp Δs Q : Expr) : Expr :=
  mkAppN (mkConst ``EnvsEntails) #[c.propTy, c.inst, Δp, Δs, Q]

/-- Apply a generic `Env.*` / `EnvsEntails.*` / `IpmLogic.*` declaration whose first two arguments
    are `{Prop_} [IpmLogic Prop_]`. -/
def mkApp (c : IpmCtx) (nm : Name) (args : Array Expr) (us : List Level := []) : Expr :=
  mkAppN (mkConst nm us) (#[c.propTy, c.inst] ++ args)

def mkEntails (c : IpmCtx) (a b : Expr) : Expr :=
  match c.ops with
  | some o => mkApp2 (mkConst o.entails) a b
  | none => c.mkApp ``IpmLogic.Entails #[a, b]

def mkEntailsRefl (c : IpmCtx) (p : Expr) : Expr :=
  match c.ops with
  | some o => Lean.mkApp (mkConst o.entailsRefl) p
  | none => c.mkApp ``IpmLogic.entails_refl #[p]

def mkEntailsTrans (c : IpmCtx) (a b d hab hbd : Expr) : Expr :=
  match c.ops with
  | some o => mkApp5 (mkConst o.entailsTrans) a b d hab hbd
  | none => c.mkApp ``IpmLogic.entails_trans #[a, b, d, hab, hbd]

def mkEntailsOfEq (c : IpmCtx) (a b h : Expr) : Expr :=
  match c.ops with
  | some o => mkApp3 (mkConst o.entailsOfEq) a b h
  | none => c.mkApp ``IpmLogic.entails_of_eq #[a, b, h]

def mkAffineElim (c : IpmCtx) (p : Expr) : Expr :=
  match c.ops with
  | some o => Lean.mkApp (mkConst o.affineElim) p
  | none => c.mkApp ``IpmLogic.affine_elim #[p]

def mkSepImpMono (c : IpmCtx) (p1 p2 q1 q2 hp hq : Expr) : Expr :=
  match c.ops with
  | some o => mkAppN (mkConst o.sepImpMono) #[p1, p2, q1, q2, hp, hq]
  | none => c.mkApp ``IpmLogic.sepImp_mono #[p1, p2, q1, q2, hp, hq]

def mkEmp (c : IpmCtx) : Expr :=
  match c.ops with
  | some o => mkConst o.emp
  | none => c.mkApp ``IpmLogic.emp #[]

def mkPure (c : IpmCtx) (φ : Expr) : Expr :=
  match c.ops with
  | some o => Lean.mkApp (mkConst o.pure) φ
  | none => c.mkApp ``IpmLogic.pure #[φ]

def mkPers (c : IpmCtx) (p : Expr) : Expr :=
  match c.ops with
  | some o => Lean.mkApp (mkConst o.pers) p
  | none => c.mkApp ``IpmLogic.pers #[p]

def mkBupd (c : IpmCtx) (p : Expr) : Expr :=
  match c.ops with
  | some o => Lean.mkApp (mkConst o.bupd) p
  | none => c.mkApp ``IpmLogic.bupd #[p]

def mkSepConj (c : IpmCtx) (a b : Expr) : Expr :=
  match c.ops with
  | some o => mkApp2 (mkConst o.sepConj) a b
  | none => c.mkApp ``IpmLogic.sepConj #[a, b]

def mkSepImp (c : IpmCtx) (a b : Expr) : Expr :=
  match c.ops with
  | some o => mkApp2 (mkConst o.sepImp) a b
  | none => c.mkApp ``IpmLogic.sepImp #[a, b]

def mkSepAnd (c : IpmCtx) (a b : Expr) : Expr :=
  match c.ops with
  | some o => mkApp2 (mkConst o.sepAnd) a b
  | none => c.mkApp ``IpmLogic.sepAnd #[a, b]

def mkSepOr (c : IpmCtx) (a b : Expr) : Expr :=
  match c.ops with
  | some o => mkApp2 (mkConst o.sepOr) a b
  | none => c.mkApp ``IpmLogic.sepOr #[a, b]

def mkPtsToFn (c : IpmCtx) : Expr :=
  match c.ops with
  | some o => mkConst o.ptsTo
  | none => c.mkApp ``IpmLogic.ptsTo #[]

def mkPtsTo (c : IpmCtx) (a dq bs : Expr) : Expr :=
  match c.ops with
  | some o => mkApp3 (mkConst o.ptsTo) a dq bs
  | none => c.mkApp ``IpmLogic.ptsTo #[a, dq, bs]

def mkPtsToUninit (c : IpmCtx) (a n : Expr) : Expr :=
  match c.ops with
  | some o => mkApp2 (mkConst o.ptsToUninit) a n
  | none => c.mkApp ``IpmLogic.ptsToUninit #[a, n]

def mkSepExistsElimArgs (c : IpmCtx) (u : Level) (α : Expr) : Expr × Expr × Expr :=
  match c.ops with
  | some o =>
    (Lean.mkApp (mkConst o.sepExists [u]) α,
     Lean.mkApp (mkConst o.sepExistsElim [u]) α,
     Lean.mkApp (mkConst o.sepExistsSepConjL [u]) α)
  | none =>
    (c.mkApp ``IpmLogic.sepExistsT #[α],
     c.mkApp ``IpmLogic.sepExistsT_elim #[α],
     c.mkApp ``IpmLogic.sepExistsT_sepConj_left #[α])

def mkSepExistsIntroArgs (c : IpmCtx) (u : Level) (α : Expr) : Expr × Expr :=
  match c.ops with
  | some o =>
    (Lean.mkApp (mkConst o.sepExists [u]) α,
     Lean.mkApp (mkConst o.sepExistsIntro [u]) α)
  | none =>
    (c.mkApp ``IpmLogic.sepExistsT #[α],
     c.mkApp ``IpmLogic.sepExistsT_intro #[α])

def mkSepForallIntroArgs (c : IpmCtx) (u : Level) (α : Expr) : Expr × Expr :=
  match c.ops with
  | some o =>
    (Lean.mkApp (mkConst o.sepForall [u]) α,
     Lean.mkApp (mkConst o.sepForallIntro [u]) α)
  | none =>
    (c.mkApp ``IpmLogic.sepForallT #[α],
     c.mkApp ``IpmLogic.sepForallT_intro #[α])

def mkSepForallElimArgs (c : IpmCtx) (u : Level) (α : Expr) : Expr × Expr :=
  match c.ops with
  | some o =>
    (Lean.mkApp (mkConst o.sepForall [u]) α,
     Lean.mkApp (mkConst o.sepForallElim [u]) α)
  | none =>
    (c.mkApp ``IpmLogic.sepForallT #[α],
     c.mkApp ``IpmLogic.sepForallT_elim #[α])

def mkSepForallElim (c : IpmCtx) (u : Level) (α Φ t : Expr) : Expr :=
  match c.ops with
  | some o => mkAppN (mkConst o.sepForallElim [u]) #[α, Φ, t]
  | none => c.mkApp ``IpmLogic.sepForallT_elim #[α, Φ, t]

private def isIpmProj (e : Expr) (idx : Nat) : Bool :=
  match e.cleanupAnnotations with
  | .proj ``IpmLogic i _ => i == idx
  | _ => false

def isEmp (c : IpmCtx) (e : Expr) : Bool :=
  let e := stripHeadLets e
  (match c.ops with | some o => e.isAppOfArity o.emp 0 | none => false) ||
  e.isAppOfArity ``IpmLogic.emp 2 ||
  isIpmProj e 1

def isPure? (c : IpmCtx) (e : Expr) : Option Expr :=
  let e := stripHeadLets e
  if isIpmProj e.getAppFn 2 && e.getAppNumArgs == 1 then some (e.getArg! 0)
  else match e.getAppFnArgs with
  | (``IpmLogic.pure, #[_, _, φ]) => some φ
  | (nm, #[φ]) => match c.ops with | some o => if nm == o.pure then some φ else none | none => none
  | _ => none

def isPers? (c : IpmCtx) (e : Expr) : Option Expr :=
  let e := stripHeadLets e
  if isIpmProj e.getAppFn 7 && e.getAppNumArgs == 1 then some (e.getArg! 0)
  else match e.getAppFnArgs with
  | (``IpmLogic.pers, #[_, _, p]) => some p
  | (nm, #[p]) => match c.ops with | some o => if nm == o.pers then some p else none | none => none
  | _ => none

def isBupd? (c : IpmCtx) (e : Expr) : Option Expr :=
  let e := stripHeadLets e
  if isIpmProj e.getAppFn 8 && e.getAppNumArgs == 1 then some (e.getArg! 0)
  else match e.getAppFnArgs with
  | (``IpmLogic.bupd, #[_, _, p]) => some p
  | (nm, #[p]) => match c.ops with | some o => if nm == o.bupd then some p else none | none => none
  | _ => none

def isSepConj? (c : IpmCtx) (e : Expr) : Option (Expr × Expr) :=
  let e := stripHeadLets e
  if isIpmProj e.getAppFn 3 && e.getAppNumArgs == 2 then some (e.getArg! 0, e.getArg! 1)
  else match e.getAppFnArgs with
  | (``IpmLogic.sepConj, #[_, _, a, b]) => some (a, b)
  | (nm, #[a, b]) => match c.ops with | some o => if nm == o.sepConj then some (a, b) else none | none => none
  | _ => none

def isSepImp? (c : IpmCtx) (e : Expr) : Option (Expr × Expr) :=
  let e := stripHeadLets e
  if isIpmProj e.getAppFn 4 && e.getAppNumArgs == 2 then some (e.getArg! 0, e.getArg! 1)
  else match e.getAppFnArgs with
  | (``IpmLogic.sepImp, #[_, _, a, b]) => some (a, b)
  | (nm, #[a, b]) => match c.ops with | some o => if nm == o.sepImp then some (a, b) else none | none => none
  | _ => none

def isSepAnd? (c : IpmCtx) (e : Expr) : Option (Expr × Expr) :=
  let e := stripHeadLets e
  if isIpmProj e.getAppFn 5 && e.getAppNumArgs == 2 then some (e.getArg! 0, e.getArg! 1)
  else match e.getAppFnArgs with
  | (``IpmLogic.sepAnd, #[_, _, a, b]) => some (a, b)
  | (nm, #[a, b]) => match c.ops with | some o => if nm == o.sepAnd then some (a, b) else none | none => none
  | _ => none

def isSepOr? (c : IpmCtx) (e : Expr) : Option (Expr × Expr) :=
  let e := stripHeadLets e
  if isIpmProj e.getAppFn 6 && e.getAppNumArgs == 2 then some (e.getArg! 0, e.getArg! 1)
  else match e.getAppFnArgs with
  | (``IpmLogic.sepOr, #[_, _, a, b]) => some (a, b)
  | (nm, #[a, b]) => match c.ops with | some o => if nm == o.sepOr then some (a, b) else none | none => none
  | _ => none

def isPtsTo? (c : IpmCtx) (e : Expr) : Option (Expr × Expr × Expr) :=
  let e := stripHeadLets e
  if isIpmProj e.getAppFn 12 && e.getAppNumArgs == 3 then some (e.getArg! 0, e.getArg! 1, e.getArg! 2)
  else match e.getAppFnArgs with
  | (``IpmLogic.ptsTo, #[_, _, a, dq, bs]) => some (a, dq, bs)
  | (nm, #[a, dq, bs]) => match c.ops with | some o => if nm == o.ptsTo then some (a, dq, bs) else none | none => none
  | _ => none

def isPtsToUninit? (c : IpmCtx) (e : Expr) : Option (Expr × Expr) :=
  let e := stripHeadLets e
  if isIpmProj e.getAppFn 13 && e.getAppNumArgs == 2 then some (e.getArg! 0, e.getArg! 1)
  else match e.getAppFnArgs with
  | (``IpmLogic.ptsToUninit, #[_, _, a, len]) => some (a, len)
  | (nm, #[a, len]) => match c.ops with | some o => if nm == o.ptsToUninit then some (a, len) else none | none => none
  | _ => none

def isSepExists? (c : IpmCtx) (e : Expr) : Option (Level × Expr × Expr) :=
  let e := stripHeadLets e
  if isIpmProj e.getAppFn 9 && e.getAppNumArgs == 2 then some (Level.one, e.getArg! 0, e.getArg! 1)
  else match e.getAppFnArgs with
  | (``IpmLogic.sepExistsT, #[_, _, α, Φ]) => some (Level.one, α, Φ)
  | (nm, #[α, Φ]) =>
    match c.ops with
    | some o =>
      if nm == o.sepExists then
        let u := match e.getAppFn with | .const _ (u :: _) => u | _ => Level.zero
        some (u, α, Φ)
      else none
    | none => none
  | _ => none

def isSepForall? (c : IpmCtx) (e : Expr) : Option (Level × Expr × Expr) :=
  let e := stripHeadLets e
  if isIpmProj e.getAppFn 10 && e.getAppNumArgs == 2 then some (Level.one, e.getArg! 0, e.getArg! 1)
  else match e.getAppFnArgs with
  | (``IpmLogic.sepForallT, #[_, _, α, Φ]) => some (Level.one, α, Φ)
  | (nm, #[α, Φ]) =>
    match c.ops with
    | some o =>
      if nm == o.sepForall then
        let u := match e.getAppFn with | .const _ (u :: _) => u | _ => Level.zero
        some (u, α, Φ)
      else none
    | none => none
  | _ => none

def isEntails? (c : IpmCtx) (e : Expr) : Option (Expr × Expr) :=
  let e := stripHeadLets e
  if isIpmProj e.getAppFn 0 && e.getAppNumArgs == 2 then some (e.getArg! 0, e.getArg! 1)
  else match e.getAppFnArgs with
  | (``IpmLogic.Entails, #[_, _, a, b]) => some (a, b)
  | (nm, #[a, b]) => match c.ops with | some o => if nm == o.entails then some (a, b) else none | none => none
  | _ => none

end IpmCtx

/-- True when `e` exposes at least one `named` wrapper through top-level `∗` / `∃ₛ` / `let` nodes. -/
partial def hasTopNamed (ctx : IpmCtx) (e : Expr) : Bool :=
  let e := stripHeadLets e
  if (isNamed? e).isSome then true
  else if let some (a, b) := ctx.isSepConj? e then
    hasTopNamed ctx a || hasTopNamed ctx b
  else if let some (_, _, Φ) := ctx.isSepExists? e then
    match Φ.cleanupAnnotations with
    | .lam _ _ body _ => hasTopNamed ctx body
    | _ => false
  else false

/-- Strip `named` wrappers across the top-level separating-conjunction / connective tree of a goal
    `Q` without descending into `-∗` premises (preserving definitional equality via `rfl`). -/
partial def stripSepTreeNamed (ctx : IpmCtx) (e : Expr) : Expr :=
  if !containsNamed e then e
  else
    let e0 := stripHeadNamed e
    if let some (a, b) := ctx.isSepConj? e0 then
      let a' := stripSepTreeNamed ctx a
      let b' := stripSepTreeNamed ctx b
      if a' == a && b' == b then e0 else ctx.mkSepConj a' b'
    else if let some (a, b) := ctx.isSepAnd? e0 then
      let a' := stripSepTreeNamed ctx a
      let b' := stripSepTreeNamed ctx b
      if a' == a && b' == b then e0 else ctx.mkSepAnd a' b'
    else if let some (a, b) := ctx.isSepOr? e0 then
      let a' := stripSepTreeNamed ctx a
      let b' := stripSepTreeNamed ctx b
      if a' == a && b' == b then e0 else ctx.mkSepOr a' b'
    else if let some inner := ctx.isPers? e0 then
      let inner' := stripSepTreeNamed ctx inner
      if inner' == inner then e0 else ctx.mkPers inner'
    else if let some inner := ctx.isBupd? e0 then
      let inner' := stripSepTreeNamed ctx inner
      if inner' == inner then e0 else ctx.mkBupd inner'
    else
      e0

/-! ## 1. `Env` Reflection & `O(log n)` Proof Builders -/

/-- Find an `IpmLogic propTy` instance via typeclass search, local hypotheses, or local
    `V2Arch propTy` / `CAbiArch propTy` architecture descriptors. -/
def findIpmLogicInst? (propTy : Expr) : MetaM (Option Expr) := do
  let instTy := Lean.mkApp (mkConst ``IpmLogic) propTy
  if let some inst ← try synthInstance? instTy catch _ => Pure.pure none then
    return some inst
  let lctx ← getLCtx
  for ldecl in lctx do
    if !ldecl.isImplementationDetail then
      let dty := (← instantiateMVars ldecl.type).cleanupAnnotations
      if ← withReducible <| isDefEq dty instTy then
        return some ldecl.toExpr
      match dty.getAppFnArgs with
      | (`VDec.V2.V2Arch, #[p]) =>
        if ← withReducible <| isDefEq p propTy then
          return some (mkApp2 (mkConst `VDec.V2.V2Arch.logic) propTy ldecl.toExpr)
      | (`AtomSep.ABI.V2.CAbiArch, #[p]) =>
        if ← withReducible <| isDefEq p propTy then
          let v2 := mkApp2 (mkConst `AtomSep.ABI.V2.CAbiArch.toV2Arch) propTy ldecl.toExpr
          return some (mkApp2 (mkConst `VDec.V2.V2Arch.logic) propTy v2)
      | _ => Pure.pure ()
  return none

/-- Infer `IpmCtx` from an `Env Prop_` expression (falling back to polymorphic `[IpmLogic Prop_]`). -/
def ctxOfEnv (env : Expr) : MetaM IpmCtx := do
  let ty ← whnfR (← inferType env)
  match ty.getAppFnArgs with
  | (``Env, #[propTy]) =>
    if let some ops ← findIpmOpsForProp? propTy then
      return { propTy, inst := mkConst ops.ipmInst, ops := some ops }
    let some inst ← findIpmLogicInst? propTy
      | throwError "IPM: no `IpmLogic` instance found for `{propTy}`"
    return { propTy, inst, ops := none }
  | _ => throwError "IPM: expected `Env Prop_`, got `{ty}`"

/-- Collect all `(name, prop)` leaves from an `Env` expression in left-to-right order. -/
partial def envLeaves (env : Expr) : MetaM (Array (String × Expr)) := do
  let env ← whnfR env
  match env.getAppFnArgs with
  | (``Env.empty, #[_]) => return #[]
  | (``Env.leaf, #[_, nameExpr, p]) =>
    let name := match nameExpr with
      | .lit (.strVal s) => s
      | _ => "?"
    return #[(name, p)]
  | (``Env.node, #[_, l, r]) =>
    return (← envLeaves l) ++ (← envLeaves r)
  | (``Env.mkNode, #[_, l, r]) =>
    return (← envLeaves l) ++ (← envLeaves r)
  | _ => return #[]

/-- Generate a fresh hypothesis name not present in `Δp` or `Δs`. -/
def freshName (Δp Δs : Expr) (base : String := "H") : MetaM String := do
  let used := (← envLeaves Δp).map Prod.fst ++ (← envLeaves Δs).map Prod.fst
  if !used.contains base then return base
  for i in [1:2048] do
    let cand := s!"{base}{i}"
    if !used.contains cand then return cand
  return s!"{base}_fresh"

/-- Check if `env` reduces to `Env.empty`. -/
def isEnvEmpty (env : Expr) : MetaM Bool := do
  let env ← whnfR env
  return env.isAppOfArity ``Env.empty 1

/-- Smart `Env.node` builder using an explicit `IpmCtx` and pure syntactic `.empty` checks
    (zero `whnfR` / `ctxOfEnv` / `inferType` calls; expects `whnfR`-normalized children). -/
def mkEnvNodeCtx (ctx : IpmCtx) (l r : Expr) : Expr :=
  if l.isAppOfArity ``Env.empty 1 then r
  else if r.isAppOfArity ``Env.empty 1 then l
  else ctx.mkEnvNode l r

/-- Smart `Env.mkNode` expression builder avoiding redundant `.empty` children. -/
def mkEnvNode (l r : Expr) : MetaM Expr := do
  if ← isEnvEmpty l then return r
  if ← isEnvEmpty r then return l
  let ctx ← ctxOfEnv l
  return ctx.mkEnvNode l r

/-- Rewrite `IpmLogic.*` class projections for `ctx.propTy` back to the concrete carrier constants
    in `ctx.ops` (no-op in polymorphic `ops = none` mode). Preserves definitional equality while
    preventing unfolded `IpmLogic.*` terms from leaking into concrete carrier hypotheses or goals. -/
partial def unfoldIpmProj (ctx : IpmCtx) (e : Expr) : Expr :=
  match ctx.ops with
  | none => e
  | some o =>
    e.replace fun sub =>
      match sub.getAppFnArgs with
      | (``IpmLogic.Entails, #[propTy, _, a, b]) =>
        if propTy == ctx.propTy then
          some (mkApp2 (mkConst o.entails) (unfoldIpmProj ctx a) (unfoldIpmProj ctx b))
        else none
      | (``IpmLogic.emp, #[propTy, _]) =>
        if propTy == ctx.propTy then some ctx.mkEmp else none
      | (``IpmLogic.pure, #[propTy, _, φ]) =>
        if propTy == ctx.propTy then some (ctx.mkPure φ) else none
      | (``IpmLogic.sepConj, #[propTy, _, a, b]) =>
        if propTy == ctx.propTy then
          some (ctx.mkSepConj (unfoldIpmProj ctx a) (unfoldIpmProj ctx b))
        else none
      | (``IpmLogic.sepImp, #[propTy, _, a, b]) =>
        if propTy == ctx.propTy then
          some (ctx.mkSepImp (unfoldIpmProj ctx a) (unfoldIpmProj ctx b))
        else none
      | (``IpmLogic.sepAnd, #[propTy, _, a, b]) =>
        if propTy == ctx.propTy then
          some (mkApp2 (mkConst o.sepAnd) (unfoldIpmProj ctx a) (unfoldIpmProj ctx b))
        else none
      | (``IpmLogic.sepOr, #[propTy, _, a, b]) =>
        if propTy == ctx.propTy then
          some (mkApp2 (mkConst o.sepOr) (unfoldIpmProj ctx a) (unfoldIpmProj ctx b))
        else none
      | (``IpmLogic.pers, #[propTy, _, p]) =>
        if propTy == ctx.propTy then some (ctx.mkPers (unfoldIpmProj ctx p)) else none
      | (``IpmLogic.bupd, #[propTy, _, p]) =>
        if propTy == ctx.propTy then some (ctx.mkBupd (unfoldIpmProj ctx p)) else none
      | (``IpmLogic.ptsTo, #[propTy, _, a, dq, bs]) =>
        if propTy == ctx.propTy then some (mkApp3 (mkConst o.ptsTo) a dq bs) else none
      | (``IpmLogic.ptsToUninit, #[propTy, _, a, n]) =>
        if propTy == ctx.propTy then some (mkApp2 (mkConst o.ptsToUninit) a n) else none
      | _ => none

/-- Normalize any `Env.mkNode` applications and `IpmLogic.*` projections inside an `Env`. -/
partial def normEnvExprCtx (ctx : IpmCtx) (env : Expr) : MetaM Expr := do
  let env ← whnfR env
  match env.getAppFnArgs with
  | (``Env.leaf, #[_, nameExpr, p]) =>
    let p' := unfoldIpmProj ctx p
    if p' == p then return env
    return ctx.mkEnvLeaf nameExpr p'
  | (``Env.mkNode, #[_, l, r]) =>
    let l' ← normEnvExprCtx ctx l
    let r' ← normEnvExprCtx ctx r
    return mkEnvNodeCtx ctx l' r'
  | (``Env.node, #[_, l, r]) =>
    let l' ← normEnvExprCtx ctx l
    let r' ← normEnvExprCtx ctx r
    if l' == l && r' == r &&
        !l'.isAppOfArity ``Env.empty 1 && !r'.isAppOfArity ``Env.empty 1 then
      return env
    return mkEnvNodeCtx ctx l' r'
  | _ => return env

/-- Normalize any `Env.mkNode` applications and `IpmLogic.*` projections at top level of an `Env`. -/
partial def normEnvExpr (env : Expr) : MetaM Expr := do
  let ctx ← ctxOfEnv env
  normEnvExprCtx ctx env

/-- Interpret an `Env` expression directly using the concrete carrier ops in `ctx.ops`
    (definitionally equal to `Env.interp env`, with zero `Env.interp` or `IpmLogic.*` wrappers). -/
partial def interpEnvConcrete (ctx : IpmCtx) (env : Expr) : MetaM Expr := do
  let env ← whnfR env
  match env.getAppFnArgs with
  | (``Env.empty, #[_]) => return ctx.mkEmp
  | (``Env.leaf, #[_, _, p]) => return unfoldIpmProj ctx p
  | (``Env.node, #[_, l, r]) =>
    return ctx.mkSepConj (← interpEnvConcrete ctx l) (← interpEnvConcrete ctx r)
  | (``Env.mkNode, #[_, l, r]) =>
    return ctx.mkSepConj (← interpEnvConcrete ctx l) (← interpEnvConcrete ctx r)
  | _ => return unfoldIpmProj ctx (ctx.mkApp ``Env.interp #[env])

/-- True when `e` is syntactically a concrete `Env` constructor (`empty`, `leaf`, or `node`). -/
def isConcreteEnvHead (e : Expr) : Bool :=
  let c := e.cleanupAnnotations
  c.isAppOfArity ``Env.empty 1 || c.isAppOfArity ``Env.leaf 3 || c.isAppOfArity ``Env.node 3

/-- True when every node in `e` is syntactically a concrete `Env` constructor (`empty`/`leaf`/`node`). -/
partial def isAllConcreteEnv (e : Expr) : Bool :=
  let c := e.cleanupAnnotations
  if c.isAppOfArity ``Env.empty 1 || c.isAppOfArity ``Env.leaf 3 then true
  else if c.isAppOfArity ``Env.node 3 then
    isAllConcreteEnv (c.getArg! 1) && isAllConcreteEnv (c.getArg! 2)
  else false

/-- Count syntactic `Env.leaf` nodes in a concrete `Env` expression. -/
partial def countEnvLeaves (e : Expr) : Nat :=
  let c := e.cleanupAnnotations
  if c.isAppOfArity ``Env.leaf 3 then 1
  else if c.isAppOfArity ``Env.node 3 then
    countEnvLeaves (c.getArg! 1) + countEnvLeaves (c.getArg! 2)
  else 0

/-- Encode a root-to-leaf boolean path (`false` = `.l`, `true` = `.r`) as an `EnvPath` expression. -/
def mkEnvPathExpr : List Bool → Expr
  | [] => mkConst ``EnvPath.here
  | false :: rest => mkApp (mkConst ``EnvPath.l) (mkEnvPathExpr rest)
  | true :: rest => mkApp (mkConst ``EnvPath.r) (mkEnvPathExpr rest)

/-- Mirror `EnvPath.replace` on a concrete `Env` expression along a root-to-leaf boolean path,
    producing an `Env` expression definitionally equal to `EnvPath.replace path name R env`. -/
def replaceEnvAtPathMeta (ctx : IpmCtx) (nameExpr rExpr : Expr) : Expr → List Bool → Expr
  | _, [] => ctx.mkEnvLeaf nameExpr rExpr
  | env, dir :: rest =>
    let c := env.cleanupAnnotations
    if c.isAppOfArity ``Env.node 3 then
      let l := c.getArg! 1
      let r := c.getArg! 2
      if !dir then ctx.mkEnvNode (replaceEnvAtPathMeta ctx nameExpr rExpr l rest) r
      else ctx.mkEnvNode l (replaceEnvAtPathMeta ctx nameExpr rExpr r rest)
    else
      ctx.mkEnvNode (ctx.mkEnvLeaf nameExpr rExpr) env

private def addBinMeta (ctx : IpmCtx) : Expr → List (Option Expr) → List (Option Expr)
  | x, [] => [some x]
  | x, none :: tl => some x :: tl
  | x, some y :: tl => none :: addBinMeta ctx (ctx.mkEnvNode y x) tl

private partial def foldBinMeta (ctx : IpmCtx) (e : Expr) (bins : List (Option Expr)) :
    List (Option Expr) :=
  let c := e.cleanupAnnotations
  if c.isAppOfArity ``Env.empty 1 then bins
  else if c.isAppOfArity ``Env.leaf 3 then addBinMeta ctx c bins
  else if c.isAppOfArity ``Env.node 3 then
    foldBinMeta ctx (c.getArg! 2) (foldBinMeta ctx (c.getArg! 1) bins)
  else addBinMeta ctx c bins

private def mergeBinMeta (ctx : IpmCtx) : List (Option Expr) → Expr → Expr
  | [], acc => acc
  | none :: tl, acc => mergeBinMeta ctx tl acc
  | some y :: tl, acc => mergeBinMeta ctx tl (mkEnvNodeCtx ctx y acc)

/-- Mirror `Env.flattenBalanced` on concrete `Env` expressions (defeq to `Env.flattenBalanced acc e`). -/
def flattenBalancedMeta (ctx : IpmCtx) (acc e : Expr) : Expr :=
  mergeBinMeta ctx (foldBinMeta ctx e (foldBinMeta ctx acc [])) ctx.mkEnvEmpty

/-- True when `e` is already a concrete left-associated spine (`empty`, `leaf`, or `node l (leaf _ _)`). -/
partial def isLeftSpineEnv (e : Expr) : Bool :=
  let c := e.cleanupAnnotations
  if c.isAppOfArity ``Env.empty 1 || c.isAppOfArity ``Env.leaf 3 then true
  else if c.isAppOfArity ``Env.node 3 then
    (c.getArg! 2).cleanupAnnotations.isAppOfArity ``Env.leaf 3 && isLeftSpineEnv (c.getArg! 1)
  else false

/-- Mirror `Env.flattenLeft` on concrete `Env` expressions so the resulting subgoal has a
    strictly left-associated concrete `Env` spine definitionally equal to `Env.flattenLeft acc env`. -/
partial def flattenLeftMeta (ctx : IpmCtx) (acc env : Expr) : Expr :=
  let c := env.cleanupAnnotations
  if c.isAppOfArity ``Env.empty 1 then acc
  else if c.isAppOfArity ``Env.leaf 3 then mkEnvNodeCtx ctx acc c
  else if c.isAppOfArity ``Env.node 3 then
    flattenLeftMeta ctx (flattenLeftMeta ctx acc (c.getArg! 1)) (c.getArg! 2)
  else mkEnvNodeCtx ctx acc c

/-- Legacy recursive `Env.pull_node_*` fallback used only when opaque `Env` subtrees prevent
    definitional reduction of `EnvPath.remove`. -/
private partial def pullEnvCtxByLegacy? (ctx : IpmCtx) (env : Expr)
    (pred : String → Expr → MetaM Bool) :
    MetaM (Option (String × Expr × Expr × Expr)) := do
  let env ← whnfR env
  match env.getAppFnArgs with
  | (``Env.empty, #[_]) => return none
  | (``Env.leaf, #[_, nameExpr, p]) =>
    let name := match nameExpr with
      | .lit (.strVal s) => s
      | _ => "?"
    if ← pred name p then
      let empEnv := ctx.mkEnvEmpty
      let prf := ctx.mkApp ``Env.pull_leaf #[nameExpr, p]
      return some (name, p, empEnv, prf)
    else
      return none
  | (``Env.node, #[_, l, r]) =>
    if let some (name, p, l', hl) ← pullEnvCtxByLegacy? ctx l pred then
      if l'.isAppOfArity ``Env.empty 1 then
        let prf := ctx.mkApp ``Env.pull_node_left_empty #[l, r, p, hl]
        return some (name, p, r, prf)
      else
        let env' := ctx.mkEnvNode l' r
        let prf := ctx.mkApp ``Env.pull_node_left #[l, l', r, p, hl]
        return some (name, p, env', prf)
    else if let some (name, p, r', hr) ← pullEnvCtxByLegacy? ctx r pred then
      if r'.isAppOfArity ``Env.empty 1 then
        let prf := ctx.mkApp ``Env.pull_node_right_empty #[l, r, p, hr]
        return some (name, p, l, prf)
      else
        let env' := ctx.mkEnvNode l r'
        let prf := ctx.mkApp ``Env.pull_node_right #[l, r, r', p, hr]
        return some (name, p, env', prf)
    else
      return none
  | _ => return none

/-- Path-tracking pull returning `(name, P, env', pathBits, remConcrete, pathOk)`. -/
private partial def pullEnvPathAux? (ctx : IpmCtx) (env : Expr)
    (pred : String → Expr → MetaM Bool) :
    MetaM (Option (String × Expr × Expr × List Bool × Bool × Bool)) := do
  let env ← whnfR env
  match env.getAppFnArgs with
  | (``Env.empty, #[_]) => return none
  | (``Env.leaf, #[_, nameExpr, p]) =>
    let name := match nameExpr with
      | .lit (.strVal s) => s
      | _ => "?"
    if ← pred name p then
      return some (name, p, ctx.mkEnvEmpty, [], true, true)
    else
      return none
  | (``Env.node, #[_, l, r]) =>
    if let some (name, p, l', path, lConc, lOk) ← pullEnvPathAux? ctx l pred then
      if l'.isAppOfArity ``Env.empty 1 then
        return some (name, p, r, false :: path, isConcreteEnvHead r, lOk && lConc)
      else
        return some (name, p, ctx.mkEnvNode l' r, false :: path, true, lOk && lConc)
    else if let some (name, p, r', path, rConc, rOk) ← pullEnvPathAux? ctx r pred then
      if r'.isAppOfArity ``Env.empty 1 then
        return some (name, p, l, true :: path, isConcreteEnvHead l, rOk && rConc)
      else
        return some (name, p, ctx.mkEnvNode l r', true :: path, true, rOk && rConc)
    else
      return none
  | _ => return none

/-- `O(log n)` pull of the first leaf matching `pred (name, P)` under `ctx`.
    Emits a single reflected `Env.pull_path` proof term (zero `pull_node_*` chains),
    falling back to `pullEnvCtxByLegacy?` only if opaque `Env` subtrees prevent reduction. -/
def pullEnvCtxBy? (ctx : IpmCtx) (env : Expr) (pred : String → Expr → MetaM Bool) :
    MetaM (Option (String × Expr × Expr × Expr)) := do
  match ← pullEnvPathAux? ctx env pred with
  | none => return none
  | some (name, p, rem, path, _, pathOk) =>
    if pathOk then
      let prf := ctx.mkApp ``Env.pull_path #[env, mkEnvPathExpr path]
      return some (name, p, rem, prf)
    else
      pullEnvCtxByLegacy? ctx env pred

/-- `O(log n)` pull of the first leaf matching `pred (name, P)`. -/
def pullEnvBy? (env : Expr) (pred : String → Expr → MetaM Bool) :
    MetaM (Option (String × Expr × Expr × Expr)) := do
  let ctx ← ctxOfEnv env
  pullEnvCtxBy? ctx env pred

/-- Pull a hypothesis by exact name from `env` under explicit `ctx`. -/
def pullEnvNameCtx? (ctx : IpmCtx) (env : Expr) (target : String) :
    MetaM (Option (Expr × Expr × Expr)) := do
  match ← pullEnvCtxBy? ctx env (fun n _ => return (n == target)) with
  | some (_, p, env', prf) => return some (p, env', prf)
  | none => return none

/-- Pull a hypothesis by exact name from `env`. -/
def pullEnvName? (env : Expr) (target : String) :
    MetaM (Option (Expr × Expr × Expr)) := do
  match ← pullEnvBy? env (fun n _ => return (n == target)) with
  | some (_, p, env', prf) => return some (p, env', prf)
  | none => return none

/-- Join two clean `Env` expressions directly into `Env.empty`/`Env.node` without `Env.mkNode`,
    returning `(joinedEnv, proof : joinedEnv.interp = l.interp ∗ r.interp)`. -/
private def joinEnvClean (ctx : IpmCtx) (l r : Expr) : Expr × Expr :=
  if l.isAppOfArity ``Env.empty 1 then
    (r, ctx.mkApp ``Env.join_empty_left #[r])
  else if r.isAppOfArity ``Env.empty 1 then
    (l, ctx.mkApp ``Env.join_empty_right #[l])
  else
    (ctx.mkEnvNode l r, ctx.mkApp ``Env.join_node #[l, r])

private structure SplitMaskPlan where
  lEnv : Expr
  rEnv : Expr
  mask : Expr
  allL : Bool
  allR : Bool
  ok : Bool
  lConc : Bool
  rConc : Bool

private def combineSplitMaskPlan (ctx : IpmCtx) (env l r : Expr)
    (pl pr : SplitMaskPlan) : SplitMaskPlan :=
  if pl.allL && pr.allL then
    { lEnv := env, rEnv := ctx.mkEnvEmpty, mask := mkConst ``EnvMask.allL,
      allL := true, allR := false, ok := true, lConc := true, rConc := true }
  else if pl.allR && pr.allR then
    { lEnv := ctx.mkEnvEmpty, rEnv := env, mask := mkConst ``EnvMask.allR,
      allL := false, allR := true, ok := true, lConc := true, rConc := true }
  else if pl.allL && pr.allR then
    { lEnv := l, rEnv := r, mask := mkApp (mkConst ``EnvMask.lL) (mkConst ``EnvMask.allR),
      allL := false, allR := false, ok := true,
      lConc := isConcreteEnvHead l, rConc := isConcreteEnvHead r }
  else if pl.allR && pr.allL then
    { lEnv := r, rEnv := l, mask := mkApp (mkConst ``EnvMask.lR) (mkConst ``EnvMask.allL),
      allL := false, allR := false, ok := true,
      lConc := isConcreteEnvHead r, rConc := isConcreteEnvHead l }
  else if pl.allR then
    let (rEnv, rConc) :=
      if pr.rEnv.isAppOfArity ``Env.empty 1 then (l, isConcreteEnvHead l)
      else (ctx.mkEnvNode l pr.rEnv, true)
    { lEnv := pr.lEnv, rEnv, mask := mkApp (mkConst ``EnvMask.lR) pr.mask,
      allL := false, allR := false, ok := pr.ok && pr.rConc,
      lConc := pr.lConc, rConc }
  else if pl.allL then
    let (lEnv, lConc) :=
      if pr.lEnv.isAppOfArity ``Env.empty 1 then (l, isConcreteEnvHead l)
      else (ctx.mkEnvNode l pr.lEnv, true)
    { lEnv, rEnv := pr.rEnv, mask := mkApp (mkConst ``EnvMask.lL) pr.mask,
      allL := false, allR := false, ok := pr.ok && pr.lConc,
      lConc, rConc := pr.rConc }
  else if pr.allR then
    let (rEnv, rConc) :=
      if pl.rEnv.isAppOfArity ``Env.empty 1 then (r, isConcreteEnvHead r)
      else (ctx.mkEnvNode pl.rEnv r, true)
    { lEnv := pl.lEnv, rEnv, mask := mkApp (mkConst ``EnvMask.rR) pl.mask,
      allL := false, allR := false, ok := pl.ok && pl.rConc,
      lConc := pl.lConc, rConc }
  else if pr.allL then
    let (lEnv, lConc) :=
      if pl.lEnv.isAppOfArity ``Env.empty 1 then (r, isConcreteEnvHead r)
      else (ctx.mkEnvNode pl.lEnv r, true)
    { lEnv, rEnv := pl.rEnv, mask := mkApp (mkConst ``EnvMask.rL) pl.mask,
      allL := false, allR := false, ok := pl.ok && pl.lConc,
      lConc, rConc := pl.rConc }
  else
    let l1Empty := pl.lEnv.isAppOfArity ``Env.empty 1
    let r1Empty := pr.lEnv.isAppOfArity ``Env.empty 1
    let (lEnv, lConc, okL) :=
      if l1Empty then (pr.lEnv, pr.lConc, pl.lConc)
      else if r1Empty then (pl.lEnv, pl.lConc, pl.lConc && pr.lConc)
      else (ctx.mkEnvNode pl.lEnv pr.lEnv, true, pl.lConc && pr.lConc)
    let l2Empty := pl.rEnv.isAppOfArity ``Env.empty 1
    let r2Empty := pr.rEnv.isAppOfArity ``Env.empty 1
    let (rEnv, rConc, okR) :=
      if l2Empty then (pr.rEnv, pr.rConc, pl.rConc)
      else if r2Empty then (pl.rEnv, pl.rConc, pl.rConc && pr.rConc)
      else (ctx.mkEnvNode pl.rEnv pr.rEnv, true, pl.rConc && pr.rConc)
    { lEnv, rEnv, mask := mkApp2 (mkConst ``EnvMask.node) pl.mask pr.mask,
      allL := false, allR := false, ok := pl.ok && pr.ok && okL && okR,
      lConc, rConc }

private partial def splitEnvPlanBy (ctx : IpmCtx) (env : Expr) (inLeft : String → Bool) :
    MetaM SplitMaskPlan := do
  let env ← whnfR env
  match env.getAppFnArgs with
  | (``Env.empty, #[_]) =>
    let e := ctx.mkEnvEmpty
    return ⟨e, e, mkConst ``EnvMask.allL, true, true, true, true, true⟩
  | (``Env.leaf, #[_, nameExpr, _]) =>
    let name := match nameExpr with
      | .lit (.strVal s) => s
      | _ => "?"
    let e := ctx.mkEnvEmpty
    if inLeft name then
      return ⟨env, e, mkConst ``EnvMask.allL, true, false, true, true, true⟩
    else
      return ⟨e, env, mkConst ``EnvMask.allR, false, true, true, true, true⟩
  | (``Env.node, #[_, l, r]) =>
    let pl ← splitEnvPlanBy ctx l inLeft
    let pr ← splitEnvPlanBy ctx r inLeft
    return combineSplitMaskPlan ctx env l r pl pr
  | _ =>
    let e := ctx.mkEnvEmpty
    return ⟨env, e, mkConst ``EnvMask.allL, true, false, true, false, true⟩

/-- Legacy `Env.split_node_clean` fallback used only when opaque `Env` subtrees prevent
    definitional reduction of `EnvMask.filter{L,R}`. -/
private partial def splitEnvCtxByLegacy (ctx : IpmCtx) (env : Expr) (inLeft : String → Bool) :
    MetaM (Expr × Expr × Expr) := do
  let env ← whnfR env
  match env.getAppFnArgs with
  | (``Env.empty, #[_]) =>
    let e := ctx.mkEnvEmpty
    return (e, e, ctx.mkApp ``Env.split_empty #[])
  | (``Env.leaf, #[_, nameExpr, p]) =>
    let name := match nameExpr with
      | .lit (.strVal s) => s
      | _ => "?"
    let e := ctx.mkEnvEmpty
    if inLeft name then
      return (env, e, ctx.mkApp ``Env.split_leaf_left #[nameExpr, p])
    else
      return (e, env, ctx.mkApp ``Env.split_leaf_right #[nameExpr, p])
  | (``Env.node, #[_, l, r]) =>
    let (l1, l2, hl) ← splitEnvCtxByLegacy ctx l inLeft
    let (r1, r2, hr) ← splitEnvCtxByLegacy ctx r inLeft
    let (leftEnv, h1) := joinEnvClean ctx l1 r1
    let (rightEnv, h2) := joinEnvClean ctx l2 r2
    let prf := ctx.mkApp ``Env.split_node_clean
      #[l, l1, l2, r, r1, r2, leftEnv, rightEnv, hl, hr, h1, h2]
    return (leftEnv, rightEnv, prf)
  | _ =>
    let e := ctx.mkEnvEmpty
    return (env, e, ctx.mkApp ``Env.join_empty_right #[env])

/-- Partition `env` into `(env1, env2, proof : env.interp = env1.interp ∗ env2.interp)`
    according to predicate `inLeft name`. Emits a single reflected `Env.split_mask` proof term
    with concrete `Env.empty`/`Env.node` outputs (zero `Env.mkNode` and zero `split_node_clean`
    chains), falling back to `splitEnvCtxByLegacy` only if opaque `Env` subtrees prevent reduction. -/
def splitEnvCtxBy (ctx : IpmCtx) (env : Expr) (inLeft : String → Bool) :
    MetaM (Expr × Expr × Expr) := do
  let plan ← splitEnvPlanBy ctx env inLeft
  if plan.allL then
    return (env, ctx.mkEnvEmpty, ctx.mkApp ``Env.join_empty_right #[env])
  if plan.allR then
    return (ctx.mkEnvEmpty, env, ctx.mkApp ``Env.join_empty_left #[env])
  if plan.ok then
    return (plan.lEnv, plan.rEnv, ctx.mkApp ``Env.split_mask #[env, plan.mask])
  splitEnvCtxByLegacy ctx env inLeft

/-- Partition `env` into `(env1, env2, proof)` according to `inLeft`. -/
def splitEnvBy (env : Expr) (inLeft : String → Bool) :
    MetaM (Expr × Expr × Expr) := do
  let ctx ← ctxOfEnv env
  splitEnvCtxBy ctx env inLeft

/-! ## 2. Goal Decomposition & Persistent Detection -/

/-- Parse `EnvsEntails Δp Δs Q` together with its `IpmCtx` (falling back to polymorphic
    `[IpmLogic Prop_]` when `propTy` is not a concretely registered carrier). -/
def parseEnvsEntailsCtx? (ty : Expr) : MetaM (Option (IpmCtx × Expr × Expr × Expr)) := do
  let ty := (← instantiateMVars ty).consumeMData
  match ty.getAppFnArgs with
  | (``EnvsEntails, #[propTy, inst, Δp, Δs, Q]) =>
    let ops? ← findIpmOpsForProp? propTy
    return some ({ propTy, inst, ops := ops? }, Δp, Δs, Q)
  | _ => return none

/-- Parse `EnvsEntails Δp Δs Q` from a goal type. -/
def parseEnvsEntails? (ty : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  match ← parseEnvsEntailsCtx? ty with
  | some (_, Δp, Δs, Q) => return some (Δp, Δs, Q)
  | none => return none

/-- Temporarily expose `ctx.inst : IpmLogic ctx.propTy` as a local typeclass instance while
    synthesizing a polymorphic typeclass (`IsPersistent`, `ElimBupd`, `ElimUninit`, `ElimModal`,
    `CombineSepAs`, `HasPersAndSep`) when no `[IpmLogic Prop_]` binder is in scope (e.g., under
    `(A : CAbiArch Prop_)`). Substitutes `ctx.inst` back for the temporary `let` fvar before
    returning so no stray fvars escape. -/
def withCtxIpmLogicExpr (ctx : IpmCtx) (k : MetaM (Option Expr)) : MetaM (Option Expr) := do
  if let some res ← k then
    return some res
  match ctx.ops with
  | some _ => return none
  | none =>
    let instTy := Lean.mkApp (mkConst ``IpmLogic) ctx.propTy
    withLetDecl (← mkFreshUserName `_ipmLogicInst) instTy ctx.inst fun fvar =>
      withNewLocalInstances #[fvar] 0 do
        match ← k with
        | some res => return some ((← instantiateMVars res).replaceFVar fvar ctx.inst)
        | none => return none

/-- Variant of `withCtxIpmLogicExpr` for synthesis helpers returning `(outExpr, instExpr)`. -/
def withCtxIpmLogicPair (ctx : IpmCtx) (k : MetaM (Option (Expr × Expr))) :
    MetaM (Option (Expr × Expr)) := do
  if let some res ← k then
    return some res
  match ctx.ops with
  | some _ => return none
  | none =>
    let instTy := Lean.mkApp (mkConst ``IpmLogic) ctx.propTy
    withLetDecl (← mkFreshUserName `_ipmLogicInst) instTy ctx.inst fun fvar =>
      withNewLocalInstances #[fvar] 0 do
        match ← k with
        | some (a, b) =>
          let a' := (← instantiateMVars a).replaceFVar fvar ctx.inst
          let b' := (← instantiateMVars b).replaceFVar fvar ctx.inst
          return some (a', b')
        | none => return none

/-- Synthesize `L.Persistent P` for the active logic `ctx`.
    In concrete registered mode, synthesizes `o.persistentClass P`; in polymorphic `[IpmLogic Prop_]`
    mode, tries `IsPersistent P`, direct `synthInstance? (L.Persistent P)`, and local hypotheses. -/
def trySynthPersistentCtx? (ctx : IpmCtx) (p : Expr) : MetaM (Option Expr) := do
  match ctx.ops with
  | some o =>
    let goalTy := mkApp (mkConst o.persistentClass) p
    try
      synthInstance? goalTy
    catch _ =>
      return none
  | none =>
    withCtxIpmLogicExpr ctx do
      let isPersTy := ctx.mkApp ``AtomSep.IPM.IsPersistent #[p]
      if let some inst ← try synthInstance? isPersTy catch _ => Pure.pure none then
        return some (ctx.mkApp ``AtomSep.IPM.IsPersistent.persistent #[p, inst])
      let goalTy := ctx.mkApp ``IpmLogic.Persistent #[p]
      if let some prf ← try synthInstance? goalTy catch _ => Pure.pure none then
        return some prf
      let lctx ← getLCtx
      for ldecl in lctx do
        if !ldecl.isImplementationDetail then
          if ← withReducible <| isDefEq ldecl.type goalTy then
            return some ldecl.toExpr
      return none

/-- Declarative `.olean`-persisted registration for automatic `ElimBupd` synthesis on
    `wpBlockTerm` / `wpFnTerm` goals over opaque `V4Fn` definitions. -/
structure WpBlockElimBupdNames where
  wpBlockTermName : Name
  wpFnTermName : Name
  progArchName : Name
  progArchNName : Name
  erasedName : Name
  valTyName : Name
  hasSyscallFrameName : Name
  blockAbsorbsBupdName : Name
  wpBlockTermBupdName : Name
  wpBlockTermBupdNName : Name
  wpBlockTermBupdFalseName : Name
  wpBlockTermBupdNFalseName : Name
deriving Inhabited

initialize wpBlockElimBupdExt :
    SimplePersistentEnvExtension WpBlockElimBupdNames (Array WpBlockElimBupdNames) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun arr e =>
      if arr.any (fun x => x.wpBlockTermName == e.wpBlockTermName && x.progArchName == e.progArchName)
      then arr else arr.push e
    addImportedFn := fun arrs => arrs.foldl (init := #[]) fun acc a =>
      a.foldl (init := acc) fun s e =>
        if s.any (fun x => x.wpBlockTermName == e.wpBlockTermName && x.progArchName == e.progArchName)
        then s else s.push e
  }

/-- Register a `wpBlockTerm` `ElimBupd` descriptor in the `.olean` environment extension so
    `ipm update` eliminates `|==>` directly on opaque `wpBlockTerm` / `wpFnTerm` goals. -/
def registerWpBlockElimBupd (cfg : WpBlockElimBupdNames) : CoreM Unit :=
  modifyEnv (wpBlockElimBupdExt.addEntry · cfg)

/-- Synthesize `ElimBupd q` for a registered `wpBlockTerm` / `wpFnTerm` goal by kernel-reducing
    `blockAbsorbsBupd fn 16 blkId postBupd`. -/
private def trySynthWpBlockElimBupd? (ctx : IpmCtx) (q : Expr) (cfg : WpBlockElimBupdNames) :
    MetaM (Option Expr) := do
  let mut qW ← whnfR q
  if qW.isAppOfArity cfg.wpFnTermName 11 then
    if let some qU ← unfoldDefinition? qW then
      qW ← whnfR qU
  if !qW.isAppOfArity cfg.wpBlockTermName 12 then return none
  let ba := qW.getAppArgs
  if !(← whnfR ba[2]!).isConstOf cfg.erasedName then return none
  let archW ← whnfR ba[1]!
  let (isN, baseArch, P, ext, callCfg, onExit, dOpt) ←
    if archW.isAppOfArity cfg.progArchName 7 then
      let pa := archW.getAppArgs
      if !(← whnfR pa[2]!).isConstOf cfg.erasedName then return none
      pure (false, pa[1]!, pa[3]!, pa[4]!, pa[5]!, pa[6]!, none)
    else if archW.isAppOfArity cfg.progArchNName 8 then
      let pa := archW.getAppArgs
      if !(← whnfR pa[2]!).isConstOf cfg.erasedName then return none
      pure (true, pa[1]!, pa[3]!, pa[4]!, pa[5]!, pa[6]!, some pa[7]!)
    else return none
  let (fn, ab, post, tailPost, blkId, args) := (ba[5]!, ba[6]!, ba[7]!, ba[8]!, ba[10]!, ba[11]!)
  let sysTy ← mkAppOptM cfg.hasSyscallFrameName
    #[some ctx.propTy, some baseArch, some (mkConst cfg.erasedName)]
  let some sysInst ← synthInstance? sysTy | return none
  let valListTy := mkApp (mkConst ``List [Level.zero]) (mkConst cfg.valTyName)
  let tryWithPost (postBupd : Bool) : MetaM (Option Expr) := do
    let bConst := mkConst (if postBupd then ``Bool.true else ``Bool.false)
    let checkExpr := mkApp4 (mkConst cfg.blockAbsorbsBupdName) fn (mkNatLit 16) blkId bConst
    let reduced ← withTransparency .default <| whnf checkExpr
    if !reduced.isConstOf ``Bool.true then return none
    let hOk := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) (mkConst ``Bool) (mkConst ``Bool.true)
    let hOkTy ← mkEq checkExpr (mkConst ``Bool.true)
    if !(← isDefEq (← inferType hOk) hOkTy) then return none
    let elimPf ← if postBupd then
      let allElimTy ← withLocalDeclD `vs valListTy fun vs =>
        mkForallFVars #[vs] (mkApp3 (mkConst ``AtomSep.IPM.ElimBupd) ctx.propTy ctx.inst (Expr.beta post #[vs]))
      let some postInst ← withCtxIpmLogicExpr ctx (synthInstance? allElimTy) | return none
      let hPost ← withLocalDeclD `hTrue (← mkEq (mkConst ``Bool.true) (mkConst ``Bool.true)) fun hTrue =>
        withLocalDeclD `vs valListTy fun vs => do
          let eInst := mkApp postInst vs
          let pf := mkApp4 (mkConst ``AtomSep.IPM.ElimBupd.elim_bupd) ctx.propTy ctx.inst (Expr.beta post #[vs]) eInst
          mkLambdaFVars #[hTrue, vs] pf
      if isN then
        mkAppOptM cfg.wpBlockTermBupdNName
          #[some ctx.propTy, some baseArch, some P, some ext, some callCfg, some fn, some ab,
            some post, some tailPost, some onExit, dOpt, some sysInst,
            some (mkNatLit 16), some blkId, some args, some bConst, some hPost, some hOk]
      else
        mkAppOptM cfg.wpBlockTermBupdName
          #[some ctx.propTy, some baseArch, some P, some ext, some callCfg, some fn, some ab,
            some post, some tailPost, some onExit, some sysInst,
            some (mkNatLit 16), some blkId, some args, some bConst, some hPost, some hOk]
    else
      if isN then
        mkAppOptM cfg.wpBlockTermBupdNFalseName
          #[some ctx.propTy, some baseArch, some P, some ext, some callCfg, some fn, some ab,
            some post, some tailPost, some onExit, dOpt, some sysInst,
            some (mkNatLit 16), some blkId, some args, some hOk]
      else
        mkAppOptM cfg.wpBlockTermBupdFalseName
          #[some ctx.propTy, some baseArch, some P, some ext, some callCfg, some fn, some ab,
            some post, some tailPost, some onExit, some sysInst,
            some (mkNatLit 16), some blkId, some args, some hOk]
    let instPf ← mkAppOptM ``AtomSep.IPM.ElimBupd.mk #[some ctx.propTy, some ctx.inst, some qW, some elimPf]
    return some instPf
  if let some pf ← tryWithPost false then return some pf
  tryWithPost true

/-- Synthesize `ElimBupd Q` for the active logic `ctx`. -/
def trySynthElimBupdCtx? (ctx : IpmCtx) (q : Expr) : MetaM (Option Expr) := do
  let goalTy := mkAppN (mkConst ``AtomSep.IPM.ElimBupd) #[ctx.propTy, ctx.inst, q]
  let direct? ← withCtxIpmLogicExpr ctx do
    try
      synthInstance? goalTy
    catch _ =>
      return none
  if direct?.isSome then return direct?
  for cfg in wpBlockElimBupdExt.getState (← getEnv) do
    if let some pf ← (try trySynthWpBlockElimBupd? ctx q cfg catch _ => pure none) then
      if ← isDefEq (← inferType pf) goalTy then
        return some pf
  return none

/-- Synthesize `ElimUninit Q` for the active logic `ctx`. -/
def trySynthElimUninitCtx? (ctx : IpmCtx) (q : Expr) : MetaM (Option Expr) := do
  let goalTy := mkAppN (mkConst ``AtomSep.IPM.ElimUninit) #[ctx.propTy, ctx.inst, q]
  withCtxIpmLogicExpr ctx do
    try
      synthInstance? goalTy
    catch _ =>
      return none

/-- Convert a goal `P ⊢ Q` or `Reaches ...` (in any registered or polymorphic `IpmLogic`) into
    `EnvsEntails` if not already in IPM mode. Returns the new `MVarId` and whether a fresh spatial
    hypothesis `"H"` was created. -/
def ensureIpmGoal (mvarId : MVarId) : MetaM (MVarId × Option String) := mvarId.withContext do
  let ty := (← instantiateMVars (← mvarId.getType)).consumeMData
  if (← parseEnvsEntailsCtx? ty).isSome then
    return (mvarId, none)
  let all ← getAllIpmOps
  -- Try direct syntactic match first, then reducible WHNF.
  let tryWithTy (t : Expr) : MetaM (Option (MVarId × Option String)) := do
    -- Generic or concrete `IpmLogic.Entails propTy inst p q`
    match t.getAppFnArgs with
    | (``IpmLogic.Entails, #[propTy, inst, p, q]) =>
      let ops? ← findIpmOpsForProp? propTy
      let ctx : IpmCtx := { propTy, inst, ops := ops? }
      if ctx.isEmp p then
        let [g] ← mvarId.apply (ctx.mkApp ``EnvsEntails.start_entails_emp #[q])
          | throwError "iStart: unexpected subgoals for emp ⊢ Q"
        return some (g, none)
      else
        let hName := "H"
        let lem := ctx.mkApp ``EnvsEntails.start_entails #[p, q, mkStrLit hName]
        let [g] ← mvarId.apply lem
          | throwError "iStart: unexpected subgoals for P ⊢ Q"
        return some (g, some hName)
    | _ => Pure.pure ()
    for ops in all do
      let ctx := IpmCtx.ofOps ops
      match t.getAppFnArgs with
      | (nm, #[p, q]) =>
        if nm == ops.entails then
          if ctx.isEmp p then
            let [g] ← mvarId.apply (ctx.mkApp ``EnvsEntails.start_entails_emp #[q])
              | throwError "iStart: unexpected subgoals for emp ⊢ Q"
            return some (g, none)
          else
            let hName := "H"
            let lem := ctx.mkApp ``EnvsEntails.start_entails #[p, q, mkStrLit hName]
            let [g] ← mvarId.apply lem
              | throwError "iStart: unexpected subgoals for P ⊢ Q"
            return some (g, some hName)
      | (nm, #[a0, a1, p, post]) =>
        match ops.reaches?, ops.startReaches? with
        | some rNm, some startNm =>
          if nm == rNm then
            let hName := "H"
            let lem := mkApp5 (mkConst startNm) a0 a1 p post (mkStrLit hName)
            let [g] ← mvarId.apply lem
              | throwError "iStart: unexpected subgoals for Reaches"
            return some (g, some hName)
        | _, _ => Pure.pure ()
      | _ => Pure.pure ()
    return none
  if let some res ← tryWithTy ty then
    return res
  let tyWhnf ← withReducible <| whnf ty
  if tyWhnf != ty then
    if let some res ← tryWithTy tyWhnf then
      return res
  throwError "iStart: goal is not an `EnvsEntails`, `Entails` (`⊢`), or `Reaches` judgment:\n{ty}"

/-- Normalize `Env.mkNode` applications and `IpmLogic.*` projections inside an `EnvsEntails Δp Δs Q`
    goal (definitionally!). -/
def normIpmGoal (mvarId : MVarId) : MetaM MVarId := mvarId.withContext do
  let ty ← instantiateMVars (← mvarId.getType)
  let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? ty | return mvarId
  let Δp' ← normEnvExprCtx ctx Δp
  let Δs' ← normEnvExprCtx ctx Δs
  let Q' := unfoldIpmProj ctx Q
  if Δp' == Δp && Δs' == Δs && Q' == Q then
    return mvarId
  let newTy := ctx.mkEnvsEntails Δp' Δs' Q'
  mvarId.change newTy

private inductive AutoSplitRes where
  | drop
  | refl (env : Expr)
  | entails (env dst prf : Expr)

private structure AutoSplitState where
  used : Std.HashSet String
  persNames : Array String := #[]

private def freshAutoNameFrom (used : Std.HashSet String) (base : String) : String := Id.run do
  if !used.contains base then
    return base
  for i in [1:2048] do
    let cand := s!"{base}{i}"
    if !used.contains cand then return cand
  return s!"{base}_fresh"

/-- Mirror the exact recursive `freshName` allocation order of `autoSplitSpatial` while compiling
    the entire `∗`-tree into a single `EnvsEntails.elim_spatial_env` step. -/
private partial def compileAutoSplit (ctx : IpmCtx) (curName : String) (p : Expr)
    (st : AutoSplitState) : MetaM (AutoSplitRes × AutoSplitState) := do
  let p ← instantiateMVars p
  if ctx.isEmp p then
    return (.drop, st)
  if let some (a, b) := ctx.isSepConj? p then
    let n1 := freshAutoNameFrom st.used curName
    let used1 := st.used.insert n1
    let n2 := freshAutoNameFrom used1 curName
    let used2 := used1.insert n2
    let (resL, stL) ← compileAutoSplit ctx n1 a { st with used := used2.erase n1 }
    let (resR, stR) ← compileAutoSplit ctx n2 b { stL with used := stL.used.erase n2 }
    let combined : AutoSplitRes :=
      match resL, resR with
      | .drop, .drop => .drop
      | .refl envL, .drop =>
        .entails envL a (ctx.mkApp ``IpmLogic.sepConj_elim_left #[a, b])
      | .entails envL dstL prfL, .drop =>
        .entails envL dstL (ctx.mkApp ``IpmLogic.entails_trans #[p, a, dstL,
          ctx.mkApp ``IpmLogic.sepConj_elim_left #[a, b], prfL])
      | .drop, .refl envR =>
        .entails envR b (ctx.mkApp ``IpmLogic.sepConj_elim_right #[a, b])
      | .drop, .entails envR dstR prfR =>
        .entails envR dstR (ctx.mkApp ``IpmLogic.entails_trans #[p, b, dstR,
          ctx.mkApp ``IpmLogic.sepConj_elim_right #[a, b], prfR])
      | .refl envL, .refl envR =>
        .refl (ctx.mkEnvNode envL envR)
      | .refl envL, .entails envR dstR prfR =>
        .entails (ctx.mkEnvNode envL envR) (ctx.mkSepConj a dstR)
          (ctx.mkApp ``IpmLogic.sepConj_mono_right #[a, b, dstR, prfR])
      | .entails envL dstL prfL, .refl envR =>
        .entails (ctx.mkEnvNode envL envR) (ctx.mkSepConj dstL b)
          (ctx.mkApp ``IpmLogic.sepConj_mono_left #[a, dstL, b, prfL])
      | .entails envL dstL prfL, .entails envR dstR prfR =>
        .entails (ctx.mkEnvNode envL envR) (ctx.mkSepConj dstL dstR)
          (ctx.mkApp ``IpmLogic.sepConj_mono #[a, dstL, b, dstR, prfL, prfR])
    return (combined, stR)
  let st := { st with used := st.used.insert curName }
  let isPersLeaf ←
    if (ctx.isPers? p).isSome then Pure.pure true
    else Pure.pure (← trySynthPersistentCtx? ctx p).isSome
  let st := if isPersLeaf then { st with persNames := st.persNames.push curName } else st
  return (.refl (ctx.mkEnvLeaf (mkStrLit curName) p), st)

/-- Auto-unpack a newly introduced `Env.leaf hName P` when `P` is a flat `∗`-conjunction or `emp`
    (used by `iStart` to split initial preconditions cleanly into named hypotheses). -/
partial def autoSplitSpatial (mvarId : MVarId) (hName : String) : MetaM MVarId := do
  let mvarId ← normIpmGoal mvarId
  mvarId.withContext do
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← mvarId.getType) | return mvarId
    let some (p, Δs', hpull) ← pullEnvNameCtx? ctx Δs hName | return mvarId
    let p ← instantiateMVars p
    if ctx.isEmp p then
      let prf := ctx.mkApp ``EnvsEntails.elim_spatial_emp #[Δp, Δs, Δs', Q, hpull]
      let [g] ← mvarId.apply prf | return mvarId
      normIpmGoal g
    else if let some inner := ctx.isPers? p then
      let prf := ctx.mkApp ``EnvsEntails.elim_spatial_box
        #[mkStrLit hName, Δp, Δs, Δs', inner, Q, hpull]
      let [g] ← mvarId.apply prf | return mvarId
      normIpmGoal g
    else if (ctx.isSepConj? p).isSome then
      let mut used : Std.HashSet String := {}
      for (nm, _) in (← envLeaves Δp) do used := used.insert nm
      for (nm, _) in (← envLeaves Δs') do used := used.insert nm
      let (res, st) ← compileAutoSplit ctx hName p { used }
      let tag ← mvarId.getTag
      let gNew ← match res with
        | .drop =>
          let mNew ← mkFreshExprSyntheticOpaqueMVar (ctx.mkEnvsEntails Δp Δs' Q) tag
          mvarId.assign (ctx.mkApp ``EnvsEntails.elim_spatial_clear
            #[Δp, Δs, Δs', p, Q, hpull, mNew])
          Pure.pure mNew.mvarId!
        | .refl env =>
          let useBal := isAllConcreteEnv Δs' && isAllConcreteEnv env &&
            (countEnvLeaves Δs' + countEnvLeaves env ≥ 8)
          let balExpr := mkConst (if useBal then ``Bool.true else ``Bool.false)
          let ΔsNext :=
            if useBal then flattenBalancedMeta ctx Δs' env
            else if isConcreteEnvHead Δs' then flattenLeftMeta ctx Δs' env
            else mkApp3 (mkConst ``Env.flattenLeft) ctx.propTy Δs' env
          let mNew ← mkFreshExprSyntheticOpaqueMVar (ctx.mkEnvsEntails Δp ΔsNext Q) tag
          let he := ctx.mkEntailsRefl p
          mvarId.assign (ctx.mkApp ``EnvsEntails.elim_spatial_env
            #[Δp, Δs, Δs', env, p, Q, balExpr, hpull, he, mNew])
          Pure.pure mNew.mvarId!
        | .entails env _ prf =>
          let useBal := isAllConcreteEnv Δs' && isAllConcreteEnv env &&
            (countEnvLeaves Δs' + countEnvLeaves env ≥ 8)
          let balExpr := mkConst (if useBal then ``Bool.true else ``Bool.false)
          let ΔsNext :=
            if useBal then flattenBalancedMeta ctx Δs' env
            else if isConcreteEnvHead Δs' then flattenLeftMeta ctx Δs' env
            else mkApp3 (mkConst ``Env.flattenLeft) ctx.propTy Δs' env
          let mNew ← mkFreshExprSyntheticOpaqueMVar (ctx.mkEnvsEntails Δp ΔsNext Q) tag
          mvarId.assign (ctx.mkApp ``EnvsEntails.elim_spatial_env
            #[Δp, Δs, Δs', env, p, Q, balExpr, hpull, prf, mNew])
          Pure.pure mNew.mvarId!
      let mut cur := gNew
      for nm in st.persNames do
        cur ← autoSplitSpatial cur nm
      return cur
    else
      if let some inst ← trySynthPersistentCtx? ctx p then
        let prf := ctx.mkApp ``EnvsEntails.elim_spatial_persistentG
          #[mkStrLit hName, Δp, Δs, Δs', p, Q, inst, hpull]
        let [g] ← mvarId.apply prf | return mvarId
        normIpmGoal g
      else
        return mvarId

/-! ## 3. Deterministic Framing Engine (`iFrame` / `iFrame!`) -/

/-! ## 3b. Safe Head Reduction, Large-Blob Guard, & Pruned Pure-Obligation Helpers -/

/-- Reduce an expression at reducible transparency while unfolding local `let` free variables
    (never unfolding global definitions like `IRFn`, `FnMachCFG`, or object-atom blobs). -/
def whnfRZeta (e : Expr) : MetaM Expr :=
  withConfig (fun cfg => { cfg with zetaDelta := true }) <| whnfR e

/-- Check whether `info` is a large IR/CFG/WP/object-atom constant that default-transparency
    `isDefEq` must never unfold. -/
def isLargeBlobConst (info : ConstantInfo) : Bool :=
  match info with
  | .defnInfo d =>
    let retTy := d.type.getForallBody.getAppFn.constName?.getD .anonymous
    retTy == `VDec.IR.IRFn || retTy == `VDec.Lift.FnMachCFG ||
    retTy == `VDec.Lift.FnHints ||
    retTy == `AtomSep.ObjLink.CodeAtom ||
    retTy == `AtomSep.ObjLink.ObjDataAtom ||
    retTy == `AtomSep.ObjLink.ObjUnit ||
    retTy == `AtomSep.ObjLink.LinkPlacement ||
    retTy == `AtomSep.ObjLink.CodeAtomFor ||
    retTy == `AtomSep.ObjLink.ObjDataAtomFor ||
    retTy == `AtomSep.ObjLink.ObjUnitFor ||
    retTy == `X86.ObjLink.CodeAtom ||
    retTy == `X86.ObjLink.ObjDataAtom ||
    retTy == `X86.ObjLink.ObjUnit ||
    retTy == `X86.ObjLink.LinkPlacement ||
    info.name == `VDec.V2.wpBlockG || info.name == `VDec.V2.wpOpsG ||
    info.name == `VDec.V2.wpTermG || info.name == `VDec.V2.wpSwitchG
  | _ => false

/-- Check whether an expression references any large IR/CFG/WP/object-atom constant. -/
def exprHasLargeBlob (env : Environment) (e : Expr) : Bool :=
  e.getUsedConstants.any fun nm =>
    match env.find? nm with
    | some info => isLargeBlobConst info
    | none => false

private def thinWpWrapperNames : Array Name := #[
  `VDec.V2.wpBlock, `VDec.V2.wpOps, `VDec.V2.wpTerm, `VDec.V2.wpSwitch,
  `VDec.V2.CallCfg.ofFn, `VDec.V2.CallCfg.ofFnWith
]

def whnfRZetaThin (e : Expr) : MetaM Expr := do
  let mut cur ← whnfRZeta e
  for _ in [0:3] do
    match cur.getAppFn.constName? with
    | some nm =>
      if thinWpWrapperNames.contains nm then
        if let some next ← unfoldDefinition? cur then
          cur ← whnfRZeta next
          continue
      break
    | none => break
  return cur

def isDefEqCapped (maxHB : Nat) (a b : Expr) : MetaM Bool := do
  let saved ← saveState
  let curr ← IO.getNumHeartbeats
  let ctx0 ← readThe Core.Context
  let outerMax := ctx0.toCold.maxHeartbeats
  let outerInit := ctx0.toCold.initHeartbeats
  if outerMax > 0 && curr - outerInit ≥ outerMax then return false
  let localLim := maxHB * 1000
  let rem := if outerMax == 0 then localLim else outerMax - (curr - outerInit)
  let cap := Nat.min rem localLim
  if cap == 0 then return false
  let ok ← MonadRuntimeException.tryCatchRuntimeEx
    (withTheReader Core.Context
      (fun ctx => { ctx with toCold := { ctx.toCold with initHeartbeats := curr, maxHeartbeats := cap } }) do
      try
        withConfig (fun cfg => { cfg with zetaDelta := true }) <| isDefEq a b
      catch _ => return false)
    (fun _ => return false)
  if !ok then
    restoreState saved
  return ok

/-- `isDefEq` that short-circuits on syntactic equality, tries reducible+`zetaDelta` first,
    and guards default-transparency fallback against unfolding huge `IRFn`/`FnMachCFG`/
    `FnHints`/`CodeAtom`/`ObjDataAtom`/`ObjUnit`/`LinkPlacement`/`wp*G` constants. -/
partial def isDefEqSafe (a b : Expr) : MetaM Bool := do
  if a == b then return true
  if ← withConfig (fun cfg => { cfg with zetaDelta := true }) <|
      withTransparency .reducible (isDefEq a b) then
    return true
  let env ← getEnv
  if !exprHasLargeBlob env a && !exprHasLargeBlob env b then
    return ← isDefEq a b
  let aR ← whnfRZetaThin a
  let bR ← whnfRZetaThin b
  let (fnA, argsA) := aR.getAppFnArgs
  let (fnB, argsB) := bR.getAppFnArgs
  if fnA != .anonymous && fnA == fnB && argsA.size == argsB.size then
    let saved ← saveState
    let mut allOk := true
    for i in [0:argsA.size] do
      let ai ← whnfRZetaThin argsA[i]!
      let bi ← whnfRZetaThin argsB[i]!
      if exprHasLargeBlob env ai || exprHasLargeBlob env bi then
        if !(← withConfig (fun cfg => { cfg with zetaDelta := true }) <|
            withTransparency .reducible (isDefEq ai bi)) then
          if !(← isDefEqCapped 20000 ai bi) then
            allOk := false
            break
      else
        if !(← isDefEqSafe ai bi) then
          allOk := false
          break
    if allOk then
      return true
    restoreState saved
  isDefEqCapped 20000 aR bR

/-- Run a `TacticM` action under a tight local heartbeat cap (`maxOptHeartbeats` in `maxHeartbeats`
    option units), rolling back `TacticM` state on failure or local cap hit while propagating
    interrupts and exhausted outer limits. -/
def withCappedHeartbeatsTactic? {α : Type} (maxOptHeartbeats : Nat) (act : TacticM (Option α)) :
    TacticM (Option α) := do
  let saved ← saveState
  let curr ← IO.getNumHeartbeats
  let ctx0 ← readThe Core.Context
  let outerMax := ctx0.toCold.maxHeartbeats
  let outerInit := ctx0.toCold.initHeartbeats
  if outerMax > 0 && curr - outerInit ≥ outerMax then
    return none
  let localLim := maxOptHeartbeats * 1000
  let rem := if outerMax == 0 then localLim else outerMax - (curr - outerInit)
  let cappedLocally := outerMax == 0 || localLim < rem
  let cap := Nat.min rem localLim
  if cap == 0 then
    return none
  MonadRuntimeException.tryCatchRuntimeEx
    (do
      let res? ← withTheReader Core.Context
        (fun ctx => { ctx with toCold := { ctx.toCold with initHeartbeats := curr, maxHeartbeats := cap } })
        (try act catch _ => return none)
      match res? with
      | some v => return some v
      | none =>
        restoreState saved
        return none)
    (fun ex => do
      restoreState saved
      if ex.isInterrupt then
        throw ex
      if ex.isMaxHeartbeat && !cappedLocally then
        throw ex
      return none)

private def isSpatialOrProgramPropHead (nm : Name) : Bool :=
  nm == ``EnvsEntails ||
  nm == `AtomSep.Entails || nm == `AtomSep.Reaches ||
  nm == `AtomSep.AbiCallOk || nm == `AtomSep.ABI.V2.FnSpecAt ||
  nm == `AtomSep.ABI.V2.GenericFnSpecAt ||
  nm == `AtomSep.SepPersistent || nm == `AtomSep.IPM.IsPersistent ||
  nm == `AtomSep.ObjLink.CodeAtomLoaded || nm == `AtomSep.ObjLink.RODataAtomLoaded ||
  nm == `AtomSep.ObjLink.RWDataAtomInit || nm == `AtomSep.ObjLink.BssDataAtomInit ||
  nm == `AtomSep.ObjLink.GotSlotFrozen ||
  nm == `VDec.V2.V2Arch.checkCall || nm == `VDec.V2.V2Arch.checkTailCall

private def incompatiblePurePropHeads (gh th : Name) : Bool :=
  let isRigid (nm : Name) : Bool :=
    nm == ``Eq || nm == ``LE.le || nm == ``LT.lt || nm == ``GE.ge || nm == ``GT.gt ||
    nm == ``Ne || nm == ``Not || nm == ``And || nm == ``Or || nm == ``Exists || nm == ``Iff
  if !isRigid gh || !isRigid th || gh == th then false
  else
    let sameFamily :=
      ((gh == ``LE.le || gh == ``GE.ge) && (th == ``LE.le || th == ``GE.ge)) ||
      ((gh == ``LT.lt || gh == ``GT.gt) && (th == ``LT.lt || th == ``GT.gt)) ||
      ((gh == ``Not || gh == ``Ne) && (th == ``Not || th == ``Ne))
    !sameFamily

private def incompatiblePureEqShapes (goalClean ty : Expr) : Bool :=
  match goalClean.eq?, ty.eq? with
  | some (gEqTy, _, gRhs), some (tEqTy, _, tRhs) =>
    let gTyHead? := gEqTy.cleanupAnnotations.getAppFn.constName?
    let tTyHead? := tEqTy.cleanupAnnotations.getAppFn.constName?
    let tyMismatch := match gTyHead?, tTyHead? with
      | some gn, some tn =>
        gn != tn &&
        (gn == ``Bool || tn == ``Bool || gn == ``Nat || tn == ``Nat ||
         gn == ``BitVec || tn == ``BitVec || gn == ``List || tn == ``List ||
         gn == `AtomSep.SepProp || tn == `AtomSep.SepProp)
      | _, _ => false
    let boolRhsMismatch :=
      (gRhs.cleanupAnnotations.isConstOf ``Bool.true && tRhs.cleanupAnnotations.isConstOf ``Bool.false) ||
      (gRhs.cleanupAnnotations.isConstOf ``Bool.false && tRhs.cleanupAnnotations.isConstOf ``Bool.true)
    tyMismatch || boolRhsMismatch
  | _, _ => false

/-- Fast reducible-transparency `rfl` check (syntactic `lhs == rhs` before `isDefEq`). -/
def tryReflReducible (g : MVarId) (goalClean : Expr) : MetaM Bool := do
  match goalClean.eq? with
  | some (_, lhs, rhs) =>
    if lhs == rhs then
      try g.refl; return true catch _ => return false
    if ← withTransparency .reducible (isDefEq lhs rhs) then
      try g.refl; return true catch _ => return false
    return false
  | none => return false

/-- Fast reducible-transparency `assumption` scan skipping spatial/program hypotheses and checking
    syntactic equality first (newest hypotheses first). -/
def tryAssumptionReducible (g : MVarId) (goalClean : Expr) : MetaM Bool := do
  g.withContext do
    let lctx ← getLCtx
    let mut decls : Array LocalDecl := #[]
    for decl in lctx do
      if !decl.isImplementationDetail then
        decls := decls.push decl
    for decl in decls.reverse do
      let ty := (← instantiateMVars decl.type).cleanupAnnotations
      if ty == goalClean then
        g.assign decl.toExpr
        return true
    let goalHead? := goalClean.getAppFn.constName?
    for decl in decls.reverse do
      let ty := (← instantiateMVars decl.type).cleanupAnnotations
      if let some nm := ty.getAppFn.constName? then
        if isSpatialOrProgramPropHead nm then continue
        if let some gh := goalHead? then
          if incompatiblePurePropHeads gh nm then continue
      if incompatiblePureEqShapes goalClean ty then continue
      if ← withTransparency .reducible (isDefEq ty goalClean) then
        g.assign decl.toExpr
        return true
    return false

/-- Fast `O(1)` solver for trivial propositional tautologies (`True`, `P ∧ Q` whose leaves close
    via `True.intro` or reducible `rfl`) without invoking `simp`/`decide` or unexpectedly
    consuming non-trivial local assumptions inside multi-conjunct preconditions. -/
def tryTrivialAndProp (g : MVarId) (goalClean : Expr) (fuel : Nat := 8) : MetaM Bool := do
  match fuel with
  | 0 => return false
  | fuel' + 1 =>
    if goalClean.isConstOf ``True then
      g.assign (mkConst ``True.intro)
      return true
    match goalClean.and? with
    | some (p, q) =>
      let saved ← saveState
      let ok ← g.withContext do
        let mp ← mkFreshExprMVar p .syntheticOpaque
        let mq ← mkFreshExprMVar q .syntheticOpaque
        let pClean := (← instantiateMVars p).cleanupAnnotations
        let okP := (← tryReflReducible mp.mvarId! pClean) ||
          (← tryTrivialAndProp mp.mvarId! pClean fuel')
        if !okP then return false
        let qClean := (← instantiateMVars q).cleanupAnnotations
        let okQ := (← tryReflReducible mq.mvarId! qClean) ||
          (← tryTrivialAndProp mq.mvarId! qClean fuel')
        if !okQ then return false
        g.assign (mkApp4 (mkConst ``And.intro) p q (← instantiateMVars mp) (← instantiateMVars mq))
        return true
      if !ok then
        restoreState saved
      return ok
    | none => return false

private def isNonPropDataTypeHead (nm : Name) : Bool :=
  nm == ``Nat || nm == ``Int || nm == ``Bool || nm == ``String || nm == ``Char ||
  nm == ``BitVec || nm == ``UInt8 || nm == ``UInt16 || nm == ``UInt32 || nm == ``UInt64 ||
  nm == ``USize || nm == ``List || nm == ``Array || nm == ``Option || nm == ``ByteArray ||
  nm == ``Prod || nm == ``Fin || nm == ``Unit ||
  nm == `AtomSep.SepProp || nm == `AtomSep.ObjLink.CodeAtom ||
  nm == `AtomSep.ObjLink.ObjDataAtom || nm == `AtomSep.ObjLink.LinkPlacement ||
  nm == `AtomSep.ObjLink.ObjUnit || nm == `AtomSep.ObjLink.AtomId

/-- Select a compact cone (`≤ 48`) of pure `Prop` local hypotheses relevant to `goalClean`,
    stripping spatial/program hypotheses, oversized terms, and unrelated `let`/record noise. -/
def selectRelevantPureHyps (goalClean : Expr) : MetaM FVarIdSet := do
  let lctx ← getLCtx
  let seedFVars ← AtomSep.BV.Addr.collectClosedFVars lctx #[goalClean]
  let mut keep : FVarIdSet := {}
  let mut cands : Array (FVarId × Expr × Array FVarId) := #[]
  let mut fvarFreq : Std.HashMap FVarId Nat := {}
  for decl in lctx do
    if decl.isImplementationDetail then continue
    if decl.isLet then continue
    let ty := (← instantiateMVars decl.type).cleanupAnnotations
    if let some nm := ty.getAppFn.constName? then
      if isNonPropDataTypeHead nm || isSpatialOrProgramPropHead nm then continue
    if AtomSep.SepTacImpl.exprSizeBounded ty 1200 > 1200 then continue
    if !(← isProp ty) then continue
    if ty.isConstOf ``True then continue
    if ty.isConstOf ``False then
      keep := keep.insert decl.fvarId
      continue
    let fvs := (Lean.collectFVars {} ty).fvarIds
    for fv in fvs do
      fvarFreq := fvarFreq.insert fv (fvarFreq.getD fv 0 + 1)
    cands := cands.push (decl.fvarId, ty, fvs)
  let candsRev := cands.reverse
  let mut active := seedFVars
  let mut keptCount := keep.size
  let maxKept := 48
  let seedSubsetCap := 28
  let goalConsts := goalClean.getUsedConstantsAsSet
  -- Priority 1a: ground (`0`-fvar) hypotheses sharing a non-generic constant with `goalClean`
  -- (e.g. `hlenRo : myTableAtom.bytes.length = 78` for `... ≤ myTableAtom.bytes.length`).
  for (fid, ty, fvs) in candsRev do
    if keptCount ≥ seedSubsetCap then break
    if !keep.contains fid && fvs.isEmpty &&
        ty.getUsedConstants.any (fun c =>
          c != ``Eq && c != ``LE.le && c != ``LT.lt && c != ``Nat && c != ``BitVec &&
          c != ``HAdd.hAdd && c != ``HSub.hSub && c != ``HMul.hMul && c != ``OfNat.ofNat &&
          c != ``List.length && goalConsts.contains c) then
      keep := keep.insert fid
      keptCount := keptCount + 1
  -- Priority 1b: hypotheses whose FVars are all already in `seedFVars`.
  for (fid, _, fvs) in candsRev do
    if keptCount ≥ seedSubsetCap then break
    if !keep.contains fid && !fvs.isEmpty && fvs.all (fun fv => active.contains fv) then
      keep := keep.insert fid
      keptCount := keptCount + 1
  if !active.isEmpty then
    for _ in [:3] do
      if keptCount ≥ maxKept then break
      let mut added := false
      let mut nextActive := active
      for (fid, _, fvs) in candsRev do
        if keptCount ≥ maxKept then break
        if keep.contains fid || fvs.isEmpty then continue
        let allIn := fvs.all (fun fv => active.contains fv)
        let sharesNonHub := fvs.any (fun fv => active.contains fv && fvarFreq.getD fv 0 ≤ 12)
        if allIn || sharesNonHub then
          keep := keep.insert fid
          keptCount := keptCount + 1
          added := true
          for fv in fvs do
            nextActive := nextActive.insert fv
      active := nextActive
      if !added then break
  for (fid, _, fvs) in candsRev do
    if keptCount ≥ maxKept then break
    if !keep.contains fid && fvs.isEmpty then
      keep := keep.insert fid
      keptCount := keptCount + 1
  return keep

/-- Collect non-implementation `Prop` `FVarId`s in an already-pruned goal's local context. -/
def prunedPropFVarIds (g : MVarId) : MetaM (Array FVarId) := do
  g.withContext do
    let lctx ← getLCtx
    let mut out : Array FVarId := #[]
    for decl in lctx do
      if !decl.isImplementationDetail then
        if ← isProp decl.type then
          out := out.push decl.fvarId
    return out

/-- Run `omega` directly in `MetaM` using only the selected `Prop` hypotheses (`keepProps?`)
    plus the negated goal, avoiding `O(N²)` `tryClearMany` on large local contexts. -/
def tryOmegaPruned (g : MVarId) (maxHB : Nat := 15000) (keepProps? : Option FVarIdSet := none) :
    MetaM Bool := do
  let lctxBefore ← g.withContext getLCtx
  let res? ← AtomSep.SepTacImpl.withCappedHeartbeats? maxHB do
    match ← g.falseOrByContra with
    | none => return some ()
    | some gFalse =>
      gFalse.withContext do
        let lctx ← getLCtx
        let mut facts : Array Expr := #[]
        for decl in lctx do
          if !decl.isImplementationDetail then
            let isNew := !lctxBefore.contains decl.fvarId
            let allowed := isNew || match keepProps? with
              | none => true
              | some ks => ks.contains decl.fvarId
            if allowed then
              if isNew || keepProps?.isSome || (← isProp decl.type) then
                facts := facts.push decl.toExpr
        Lean.Elab.Tactic.Omega.omega facts.toList gFalse
        if ← gFalse.isAssigned then
          return some ()
        return none
  return res?.isSome

/-- Bounded default-transparency `assumption` restricted to `keepProps?` (or full pruned ctx). -/
def tryAssumptionDefaultPruned (g : MVarId) (keepProps? : Option FVarIdSet := none) : MetaM Bool := do
  g.withContext do
    let env ← getEnv
    let goalClean := (← instantiateMVars (← g.getType)).cleanupAnnotations
    let goalHead? := goalClean.getAppFn.constName?
    let lctx ← getLCtx
    let mut decls : Array LocalDecl := #[]
    for decl in lctx do
      if !decl.isImplementationDetail then
        let allowed := match keepProps? with
          | none => true
          | some ks => ks.contains decl.fvarId
        if allowed then
          decls := decls.push decl
    let mut checked : Nat := 0
    for decl in decls.reverse do
      if checked ≥ 24 then break
      let ty := (← instantiateMVars decl.type).cleanupAnnotations
      if let some nm := ty.getAppFn.constName? then
        if isSpatialOrProgramPropHead nm then continue
        if let some gh := goalHead? then
          if incompatiblePurePropHeads gh nm then continue
      if incompatiblePureEqShapes goalClean ty then continue
      if exprHasLargeBlob env ty then continue
      if keepProps?.isSome || (← isProp ty) then
        checked := checked + 1
        let ok? ← AtomSep.SepTacImpl.withCappedHeartbeats? 15000 do
          if ← isDefEq ty goalClean then
            g.assign decl.toExpr
            return some ()
          return none
        if ok?.isSome then return true
    return false

/-- Ground-only `decide` under a tight heartbeat cap (never runs on FVars, MVars, or blobs). -/
def tryDecideGroundCapped (g : MVarId) (goalClean : Expr) (maxHB : Nat := 5000) : TacticM Bool := do
  if goalClean.hasFVar || goalClean.hasExprMVar then return false
  let env ← getEnv
  if exprHasLargeBlob env goalClean || AtomSep.SepTacImpl.exprSizeBounded goalClean 600 > 600 then
    return false
  let ok? ← withCappedHeartbeatsTactic? maxHB do
    let rest ← evalTacticAt (← `(tactic| decide)) g
    if rest.isEmpty then return some () else return none
  return ok?.isSome

private initialize pureLenSimpCache : IO.Ref (Option Lean.Meta.SimpTheorems) ← IO.mkRef none

/-- Cached `SimpTheorems` for `List.length` and little-endian byte-length side obligations. -/
def getCachedPureLenSimpTheorems : MetaM Lean.Meta.SimpTheorems := do
  if let some st ← pureLenSimpCache.get then
    return st
  let env ← getEnv
  let mut st : Lean.Meta.SimpTheorems := {}
  for nm in #[
    ``List.length_take, ``List.length_drop, ``List.length_append, ``List.length_set,
    ``List.length_map, ``List.length_cons, ``List.length_nil, ``List.length_replicate,
    ``List.length_singleton,
    ``AtomSep.byteLen_leBytes16, ``AtomSep.byteLen_leBytes32,
    ``AtomSep.byteLen_leBytes64, ``AtomSep.byteLen_leBytes128
  ] do
    st ← AtomSep.SepTacImpl.addConstIfPresent env st nm
  pureLenSimpCache.set (some st)
  return st

/-- Quick syntactic key for `O(1)` bucket matching of `SepProp` atoms before `isDefEq`. -/
def atomBucketKey (e : Expr) : Name :=
  (stripHeadNamed e).getAppFn.constName?.getD Name.anonymous

/-- True when the head of `e` is an `IpmLogic.*` class projection (which may reduce to concrete
    carrier ops under `isDefEq`). -/
private def isIpmLogicProj (e : Expr) : Bool :=
  match e.getAppFn with
  | .proj ``IpmLogic _ _ => true
  | .const nm _ =>
    nm == ``IpmLogic.Entails || nm == ``IpmLogic.emp || nm == ``IpmLogic.pure ||
    nm == ``IpmLogic.sepConj || nm == ``IpmLogic.sepImp || nm == ``IpmLogic.sepAnd ||
    nm == ``IpmLogic.sepOr || nm == ``IpmLogic.pers || nm == ``IpmLogic.bupd ||
    nm == ``IpmLogic.sepExistsT || nm == ``IpmLogic.sepForallT ||
    nm == ``IpmLogic.ptsTo || nm == ``IpmLogic.ptsToUninit
  | _ => false

/-- Check if two `SepProp` atoms match via `isDefEq` (short-circuiting on syntactic equality
    and using `reducible` transparency so sealed `SepProp` and opaque struct packers are never
    unfolded). -/
def atomsMatch (a b : Expr) : MetaM Bool := do
  let a := stripHeadNamed (stripHeadLets a)
  let b := stripHeadNamed (stripHeadLets b)
  if a == b then return true
  if atomBucketKey a != atomBucketKey b then
    let aR ← whnfR a
    let bR ← whnfR b
    if aR == bR then return true
    if atomBucketKey aR != atomBucketKey bR then
      -- Allow matching when either side has a metavariable/local fvar head or `IpmLogic.*` projection
      let aFn := aR.getAppFn
      let bFn := bR.getAppFn
      if !aFn.isMVar && !bFn.isMVar && !aFn.isFVar && !bFn.isFVar &&
          !isIpmLogicProj aR && !isIpmLogicProj bR then
        return false
  withTransparency .reducible do
    isDefEq a b

/-- Try to pull a hypothesis matching `target` from `Δp` (persistent) or `Δs` (spatial) under an
    explicit `IpmCtx` (zero `ctxOfEnv`/`inferType` overhead).
    If `onlyNames?` is `some ns`, restricts candidate names to `ns` via an `O(1)` `HashSet`.
    Returns `(isPers, matchedP, remEnv, pullProof)`. -/
def findMatchingHypCtx? (ctx : IpmCtx) (Δp Δs target : Expr) (onlyNames? : Option (Array String)) :
    MetaM (Option (Bool × Expr × Expr × Expr)) := do
  let onlySet? : Option (Std.HashSet String) :=
    onlyNames?.map fun ns => ns.foldl (init := {}) fun s n => s.insert n
  let allowed (n : String) : Bool :=
    match onlySet? with
    | none => true
    | some s => s.contains n
  -- Check persistent context first (duplicating is free!).
  if let some (_, p, rem, hpull) ← pullEnvCtxBy? ctx Δp (fun n p => do
      if !allowed n then return false
      atomsMatch p target) then
    return some (true, p, rem, hpull)
  -- Check spatial context next.
  if let some (_, p, rem, hpull) ← pullEnvCtxBy? ctx Δs (fun n p => do
      if !allowed n then return false
      atomsMatch p target) then
    return some (false, p, rem, hpull)
  return none

/-- Try to pull a hypothesis matching `target` from `Δp` (persistent) or `Δs` (spatial). -/
def findMatchingHyp? (Δp Δs target : Expr) (onlyNames? : Option (Array String)) :
    MetaM (Option (Bool × Expr × Expr × Expr)) := do
  let ctx ← ctxOfEnv Δs
  findMatchingHypCtx? ctx Δp Δs target onlyNames?

/-- Return `true` iff `env` has at least one leaf whose head could match a `∗`-conjunction
    (an explicit `sepConj` leaf, a reducible alias to `sepConj`, a metavariable/local fvar head,
    or an `IpmLogic.*` projection). Checked once per `iFrameCore` to avoid `O(N^2)` whole-conjunction
    scans when every hypothesis leaf is an atomic predicate. -/
private partial def envMayMatchSepConj (ctx : IpmCtx) (env : Expr) : MetaM Bool := do
  match env.getAppFnArgs with
  | (``Env.empty, #[_]) => return false
  | (``Env.leaf, #[_, _, p]) =>
    let p := (← instantiateMVars p).cleanupAnnotations
    if (ctx.isSepConj? p).isSome then return true
    let pR ← whnfR p
    if (ctx.isSepConj? pR).isSome then return true
    let lctx ← getLCtx
    let fn := pR.getAppFn
    let isLetFVar := match fn with
      | .fvar fid => (lctx.find? fid).bind (·.value?) |>.isSome
      | _ => false
    return fn.isMVar || isLetFVar || isIpmLogicProj pR
  | (``Env.node, #[_, l, r]) | (``Env.mkNode, #[_, l, r]) =>
    if ← envMayMatchSepConj ctx l then return true
    envMayMatchSepConj ctx r
  | _ => return true

/-- Try to discharge a pure Lean proposition `φ` quickly (for `iFrame!`, `iFocus`), using
    reducible fast paths, ground-only `decide`, and a pruned context for `omega` / length `simp`. -/
def trySolvePureGoal (mvarId : MVarId) : TacticM Bool := do
  let saved ← saveState
  try
    let goalClean ← mvarId.withContext do
      return (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
    -- Stage 0: `O(1)` reducible `assumption`, `rfl`, and trivial `True`/`And` tautologies.
    if ← tryAssumptionReducible mvarId goalClean then return true
    if ← tryReflReducible mvarId goalClean then return true
    if ← tryTrivialAndProp mvarId goalClean then return true
    -- Stage 1: ground-only `decide` under tight heartbeat cap.
    if ← tryDecideGroundCapped mvarId goalClean 5000 then return true
    if goalClean.hasExprMVar then
      restoreState saved
      return false
    -- Stage 2: select relevant pure hyps (without `O(N²)` `tryClearMany`), then run `omega` + length `simp`.
    let keepProps ← mvarId.withContext do selectRelevantPureHyps goalClean
    if ← tryOmegaPruned mvarId 15000 (some keepProps) then return true
    if (goalClean.find? fun e => e.isConstOf ``List.length).isSome then
      let lenSt ← getCachedPureLenSimpTheorems
      let congrThms ← Lean.Meta.getSimpCongrTheorems
      let lenCtx ← Lean.Meta.Simp.mkContext
        { failIfUnchanged := false, implicitDefEqProofs := false, maxSteps := 1000 }
        #[lenSt] congrThms
      let okLen? ← AtomSep.SepTacImpl.withCappedHeartbeats? 8000 do
        let (res?, _) ← Lean.Meta.simpGoal mvarId lenCtx (simplifyTarget := true)
        match res? with
        | none => return some ()
        | some (_, g') =>
          let tgt' ← g'.withContext do return (← instantiateMVars (← g'.getType)).cleanupAnnotations
          if ← tryAssumptionReducible g' tgt' then return some ()
          if ← tryReflReducible g' tgt' then return some ()
          if ← tryOmegaPruned g' 10000 (some keepProps) then return some ()
          return none
      if okLen?.isSome then return true
    -- Stage 3: bounded default-transparency `assumption` / `rfl` on selected hyps.
    -- Note: `withCappedHeartbeats? 4000` already protects `mvarId.refl` from expensive blob
    -- unfolding, while allowing fast `rfl` on small projections such as `cfg.symSigs[0]? = ...`.
    if ← tryAssumptionDefaultPruned mvarId (some keepProps) then return true
    if goalClean.eq?.isSome && AtomSep.SepTacImpl.exprSizeBounded goalClean 600 ≤ 600 then
      let okRfl? ← AtomSep.SepTacImpl.withCappedHeartbeats? 4000 do
        try mvarId.refl; return some () catch _ => return none
      if okRfl?.isSome then return true
    restoreState saved
    return false
  catch _ =>
    restoreState saved
    return false

/-! ## 3c. Single-Shot `O(N + G)` / `O(N + K log K)` Batch Framing Engine -/

private structure EnvLeafIndex where
  leaves : Array (String × Expr)
  byExpr : Std.HashMap Expr (Array Nat)
  byKey : Std.HashMap Name (Array Nat)
  byFVar : Std.HashMap FVarId (Array Nat)
  wild : Array Nat

private def isWildHead (lctx : LocalContext) (e : Expr) : Bool :=
  let fn := e.getAppFn
  fn.isMVar || isIpmLogicProj e ||
  match fn with
  | .fvar fid => (lctx.find? fid).bind (·.value?) |>.isSome
  | _ => false

private partial def collectEnvLeavesStrict (env : Expr) (acc : Array (String × Expr)) :
    MetaM (Option (Array (String × Expr))) := do
  let env ← whnfR env
  match env.getAppFnArgs with
  | (``Env.empty, #[_]) => return some acc
  | (``Env.leaf, #[_, nameExpr, p]) =>
    let name := match nameExpr with
      | .lit (.strVal s) => s
      | _ => "?"
    return some (acc.push (name, p))
  | (``Env.node, #[_, l, r]) =>
    let some acc1 ← collectEnvLeavesStrict l acc | return none
    collectEnvLeavesStrict r acc1
  | _ => return none

private def buildEnvLeafIndex (env : Expr) (onlySet? : Option (Std.HashSet String)) :
    MetaM (Option EnvLeafIndex) := do
  let some leaves ← collectEnvLeavesStrict env #[] | return none
  let lctx ← getLCtx
  let mut byExpr : Std.HashMap Expr (Array Nat) := {}
  let mut byKey : Std.HashMap Name (Array Nat) := {}
  let mut byFVar : Std.HashMap FVarId (Array Nat) := {}
  let mut wild : Array Nat := #[]
  for i in [0:leaves.size] do
    let (name, p) := leaves[i]!
    let allowed := match onlySet? with
      | none => true
      | some s => s.contains name
    if !allowed then continue
    let pClean := stripHeadLets (← instantiateMVars p)
    byExpr := byExpr.insert pClean ((byExpr.getD pClean #[]).push i)
    if isWildHead lctx pClean then
      wild := wild.push i
    else
      match pClean.getAppFn with
      | .fvar fid =>
        byFVar := byFVar.insert fid ((byFVar.getD fid #[]).push i)
      | .const k _ =>
        byKey := byKey.insert k ((byKey.getD k #[]).push i)
        let pR ← whnfR pClean
        if isWildHead lctx pR then
          wild := wild.push i
        else
          match pR.getAppFn with
          | .fvar fid => byFVar := byFVar.insert fid ((byFVar.getD fid #[]).push i)
          | .const kR _ =>
            if kR != k then
              byKey := byKey.insert kR ((byKey.getD kR #[]).push i)
          | _ => wild := wild.push i
      | _ => wild := wild.push i
  return some { leaves, byExpr, byKey, byFVar, wild }

private def lookupEnvIndex (idx : EnvLeafIndex) (used? : Option (Array Bool)) (target : Expr) :
    MetaM (Option (Nat × Expr)) := do
  let isFree (i : Nat) : Bool :=
    match used? with
    | none => true
    | some u => !(u.getD i false)
  let t := stripHeadLets (← instantiateMVars target)
  -- 1. `O(1)` exact syntactic lookup (handles 150-leaf identical-head `ptsTo`/`P i` tables in `O(1)`!).
  if let some cands := idx.byExpr.get? t then
    for i in cands do
      if isFree i then
        return some (i, idx.leaves[i]!.2)
  let tryCands (cands : Array Nat) : MetaM (Option (Nat × Expr)) := do
    for i in cands do
      if isFree i then
        let p := idx.leaves[i]!.2
        if ← atomsMatch p t then
          return some (i, p)
    return none
  let lctx ← getLCtx
  -- 2. `O(1)` head-key lookup (constant or rigid non-`let` FVar head).
  match t.getAppFn with
  | .fvar fid =>
    if !isWildHead lctx t then
      if let some cands := idx.byFVar.get? fid then
        if let some hit ← tryCands cands then return some hit
      if !idx.wild.isEmpty then
        if let some hit ← tryCands idx.wild then return some hit
      return none
  | .const tK _ =>
    if let some cands := idx.byKey.get? tK then
      if let some hit ← tryCands cands then return some hit
  | _ => pure ()
  -- 3. `whnfR` bucket lookup + wildcard / MVar target fallback.
  let tR ← whnfR t
  if isWildHead lctx tR then
    for i in [0:idx.leaves.size] do
      if isFree i then
        let p := idx.leaves[i]!.2
        if ← atomsMatch p t then
          return some (i, p)
    return none
  match tR.getAppFn with
  | .fvar fid =>
    if let some cands := idx.byFVar.get? fid then
      if let some hit ← tryCands cands then return some hit
  | .const tKR _ =>
    if tKR != atomBucketKey t then
      if let some cands := idx.byKey.get? tKR then
        if let some hit ← tryCands cands then return some hit
  | _ => pure ()
  if !idx.wild.isEmpty then
    if let some hit ← tryCands idx.wild then return some hit
  return none

private inductive LeafMatch where
  | unmatched (e : Expr)
  | emp (e : Expr)
  | pure (e : Expr) (φ : Expr) (prf : Expr)
  | pers (e : Expr) (pIdx : Nat) (pExpr : Expr)
  | persBox (e : Expr) (pIdx : Nat) (pExpr : Expr)
  | spatial (e : Expr) (sIdx : Nat) (pExpr : Expr)

private inductive QPlan where
  | leaf (m : LeafMatch)
  | node (orig lExpr rExpr : Expr) (l r : QPlan)

private def QPlan.expr : QPlan → Expr
  | .leaf (.unmatched e) => e
  | .leaf (.emp e) => e
  | .leaf (.pure e _ _) => e
  | .leaf (.pers e _ _) => e
  | .leaf (.persBox e _ _) => e
  | .leaf (.spatial e _ _) => e
  | .node orig _ _ _ _ => orig

private def QPlan.isMatchedLeaf : LeafMatch → Bool
  | .unmatched _ => false
  | _ => true

private def QPlan.isSpatLeaf : LeafMatch → Bool
  | .spatial .. => true
  | _ => false

private def mkPropEqRefl (ctx : IpmCtx) (a : Expr) : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.one]) ctx.propTy a

private def mkPropEqSymm (ctx : IpmCtx) (a b h : Expr) : Expr :=
  mkApp4 (mkConst ``Eq.symm [Level.one]) ctx.propTy a b h

private def mkPropEqTrans (ctx : IpmCtx) (a b c h1 h2 : Expr) : Expr :=
  mkApp6 (mkConst ``Eq.trans [Level.one]) ctx.propTy a b c h1 h2

/-- Bottom-up `O(N)` partition plan of `env` by a boolean leaf-index mask `used`. -/
private partial def splitEnvPlanByMaskAux (ctx : IpmCtx) (env : Expr) (used : Array Bool) :
    StateT Nat MetaM SplitMaskPlan := do
  let env ← whnfR env
  match env.getAppFnArgs with
  | (``Env.empty, #[_]) =>
    let e := ctx.mkEnvEmpty
    return ⟨e, e, mkConst ``EnvMask.allL, true, true, true, true, true⟩
  | (``Env.leaf, #[_, _, _]) =>
    let i ← get
    set (i + 1)
    let e := ctx.mkEnvEmpty
    if used.getD i false then
      return ⟨env, e, mkConst ``EnvMask.allL, true, false, true, true, true⟩
    else
      return ⟨e, env, mkConst ``EnvMask.allR, false, true, true, true, true⟩
  | (``Env.node, #[_, l, r]) =>
    let pl ← splitEnvPlanByMaskAux ctx l used
    let pr ← splitEnvPlanByMaskAux ctx r used
    return combineSplitMaskPlan ctx env l r pl pr
  | _ =>
    let e := ctx.mkEnvEmpty
    return ⟨env, e, mkConst ``EnvMask.allL, true, false, true, false, true⟩

/-- Legacy `Env.split_node_clean` fallback for `splitEnvCtxByMask`. -/
private partial def splitEnvMaskAuxLegacy (ctx : IpmCtx) (env : Expr) (used : Array Bool) :
    StateT Nat MetaM (Expr × Expr × Expr × Bool × Bool) := do
  let env ← whnfR env
  match env.getAppFnArgs with
  | (``Env.empty, #[_]) =>
    let e := ctx.mkEnvEmpty
    return (e, e, ctx.mkApp ``Env.split_empty #[], true, true)
  | (``Env.leaf, #[_, nameExpr, p]) =>
    let i ← get
    set (i + 1)
    let e := ctx.mkEnvEmpty
    if used.getD i false then
      return (env, e, ctx.mkApp ``Env.split_leaf_left #[nameExpr, p], true, false)
    else
      return (e, env, ctx.mkApp ``Env.split_leaf_right #[nameExpr, p], false, true)
  | (``Env.node, #[_, l, r]) =>
    let (l1, l2, hl, lAllL, lAllR) ← splitEnvMaskAuxLegacy ctx l used
    let (r1, r2, hr, rAllL, rAllR) ← splitEnvMaskAuxLegacy ctx r used
    if lAllL && rAllL then
      let e := ctx.mkEnvEmpty
      return (env, e, ctx.mkApp ``Env.join_empty_right #[env], true, false)
    if lAllR && rAllR then
      let e := ctx.mkEnvEmpty
      return (e, env, ctx.mkApp ``Env.join_empty_left #[env], false, true)
    let (leftEnv, h1) := joinEnvClean ctx l1 r1
    let (rightEnv, h2) := joinEnvClean ctx l2 r2
    let prf := ctx.mkApp ``Env.split_node_clean
      #[l, l1, l2, r, r1, r2, leftEnv, rightEnv, hl, hr, h1, h2]
    return (leftEnv, rightEnv, prf, false, false)
  | _ =>
    let e := ctx.mkEnvEmpty
    return (env, e, ctx.mkApp ``Env.join_empty_right #[env], true, false)

private def splitEnvCtxByMask (ctx : IpmCtx) (env : Expr) (used : Array Bool) :
    MetaM (Expr × Expr × Expr) := do
  let (plan, _) ← (splitEnvPlanByMaskAux ctx env used).run 0
  if plan.allL then
    return (env, ctx.mkEnvEmpty, ctx.mkApp ``Env.join_empty_right #[env])
  if plan.allR then
    return (ctx.mkEnvEmpty, env, ctx.mkApp ``Env.join_empty_left #[env])
  if plan.ok then
    return (plan.lEnv, plan.rEnv, ctx.mkApp ``Env.split_mask #[env, plan.mask])
  let ((l, r, prf, _, _), _) ← (splitEnvMaskAuxLegacy ctx env used).run 0
  return (l, r, prf)

private inductive SplitPlanRes where
  | allLeft (p : QPlan)
  | allRight (p : QPlan)
  | both (lPlan rPlan : QPlan) (hEq : Expr)

/-- Partition a `QPlan` into `(left, right, h : plan.expr = left.expr ∗ right.expr)` by `isLeft`,
    preserving exact left-to-right order of leaves in both `left` and `right` in `O(|Q|)` nodes
    (`O(1)` on any all-left or all-right subtree). -/
private def splitQPlan (ctx : IpmCtx) (isLeft : LeafMatch → Bool) : QPlan → SplitPlanRes
  | .leaf m =>
    if isLeft m then .allLeft (.leaf m) else .allRight (.leaf m)
  | .node orig lExpr rExpr l r =>
    match splitQPlan ctx isLeft l, splitQPlan ctx isLeft r with
    | .allLeft l', .allLeft r' => .allLeft (.node orig lExpr rExpr l' r')
    | .allRight l', .allRight r' => .allRight (.node orig lExpr rExpr l' r')
    | .allLeft l', .allRight r' => .both l' r' (mkPropEqRefl ctx orig)
    | .allRight l', .allLeft r' =>
      .both r' l' (ctx.mkApp ``IpmLogic.sepConj_comm #[lExpr, rExpr])
    | .both lM lR hl, .allRight r' =>
      let rNew := QPlan.node (ctx.mkSepConj lR.expr r'.expr) lR.expr r'.expr lR r'
      let h := ctx.mkApp ``EnvsEntails.sep_split_lr #[lExpr, rExpr, lM.expr, lR.expr, hl]
      .both lM rNew h
    | .allRight l', .both rM rR hr =>
      let rNew := QPlan.node (ctx.mkSepConj l'.expr rR.expr) l'.expr rR.expr l' rR
      let h := ctx.mkApp ``EnvsEntails.sep_split_rl #[lExpr, rExpr, rM.expr, rR.expr, hr]
      .both rM rNew h
    | .allLeft l', .both rM rR hr =>
      let lNew := QPlan.node (ctx.mkSepConj l'.expr rM.expr) l'.expr rM.expr l' rM
      let h := ctx.mkApp ``EnvsEntails.sep_split_all_split #[lExpr, rExpr, rM.expr, rR.expr, hr]
      .both lNew rR h
    | .both lM lR hl, .allLeft r' =>
      let lNew := QPlan.node (ctx.mkSepConj lM.expr r'.expr) lM.expr r'.expr lM r'
      let h := ctx.mkApp ``EnvsEntails.sep_split_split_all #[lExpr, rExpr, lM.expr, lR.expr, hl]
      .both lNew lR h
    | .both lM lR hl, .both rM rR hr =>
      let lNew := QPlan.node (ctx.mkSepConj lM.expr rM.expr) lM.expr rM.expr lM rM
      let rNew := QPlan.node (ctx.mkSepConj lR.expr rR.expr) lR.expr rR.expr lR rR
      let h := ctx.mkApp ``EnvsEntails.sep_split_both
        #[lExpr, rExpr, lM.expr, lR.expr, rM.expr, rR.expr, hl, hr]
      .both lNew rNew h

/-- Flatten a non-empty `Env` into a right-associated `L.sepConj` chain in `O(K)` nodes. -/
private partial def flattenEnvRight (ctx : IpmCtx) (env : Expr) (acc? : Option Expr) :
    MetaM (Expr × Expr) := do
  let env ← whnfR env
  match env.getAppFnArgs with
  | (``Env.leaf, #[_, nameExpr, p]) =>
    match acc? with
    | some acc =>
      return (ctx.mkSepConj p acc, ctx.mkApp ``EnvsEntails.env_flat_leaf #[nameExpr, p, acc])
    | none =>
      return (p, ctx.mkApp ``EnvsEntails.env_flat_leaf_last #[nameExpr, p])
  | (``Env.node, #[_, l, r]) =>
    match acc? with
    | some acc =>
      let (mid, hr) ← flattenEnvRight ctx r (some acc)
      let (out, hl) ← flattenEnvRight ctx l (some mid)
      let prf := ctx.mkApp ``EnvsEntails.env_flat_node #[l, r, acc, mid, out, hr, hl]
      return (out, prf)
    | none =>
      let lW ← whnfR l
      match lW.getAppFnArgs with
      | (``Env.leaf, #[_, nameExpr, p]) =>
        let (mid, hr) ← flattenEnvRight ctx r none
        let out := ctx.mkSepConj p mid
        let prf := ctx.mkApp ``EnvsEntails.env_flat_cons #[nameExpr, p, r, mid, hr]
        return (out, prf)
      | _ =>
        let (mid, hr) ← flattenEnvRight ctx r none
        let (out, hl) ← flattenEnvRight ctx l (some mid)
        let prf := ctx.mkApp ``EnvsEntails.env_flat_node_last #[l, r, mid, out, hr, hl]
        return (out, prf)
  | _ =>
    let interp := ctx.mkApp ``Env.interp #[env]
    match acc? with
    | some acc =>
      let e := ctx.mkSepConj interp acc
      return (e, mkPropEqRefl ctx e)
    | none =>
      return (interp, mkPropEqRefl ctx interp)

private def isRightAssocQPlan : QPlan → Bool
  | .leaf _ => true
  | .node _ _ _ (.leaf _) r => isRightAssocQPlan r
  | .node _ _ _ _ _ => false

/-- Flatten a `QPlan` into a right-associated `L.sepConj` chain in `O(K)` nodes (`O(1)` when
    already right-associated). -/
private def flattenQPlanRightAux (ctx : IpmCtx) (p : QPlan) (acc? : Option Expr) : Expr × Expr :=
  match p with
  | .leaf _ =>
    let e := p.expr
    match acc? with
    | some acc =>
      let out := ctx.mkSepConj e acc
      (out, mkPropEqRefl ctx out)
    | none => (e, mkPropEqRefl ctx e)
  | .node _ lExpr rExpr l r =>
    match acc? with
    | some acc =>
      let (mid, hb) := flattenQPlanRightAux ctx r (some acc)
      let (out, ha) := flattenQPlanRightAux ctx l (some mid)
      let prf := ctx.mkApp ``EnvsEntails.sep_flat_node #[lExpr, rExpr, acc, mid, out, hb, ha]
      (out, prf)
    | none =>
      let (mid, hb) := flattenQPlanRightAux ctx r none
      let (out, ha) := flattenQPlanRightAux ctx l (some mid)
      let prf := ctx.mkApp ``EnvsEntails.sep_flat_node_last #[lExpr, rExpr, mid, out, hb, ha]
      (out, prf)

private def flattenQPlanRight (ctx : IpmCtx) (p : QPlan) : Expr × Option Expr :=
  if isRightAssocQPlan p then (p.expr, none)
  else
    let (out, h) := flattenQPlanRightAux ctx p none
    (out, some h)

/-- Right-associate only the leading left spine `((A ∗ B) ∗ C) ↦ A ∗ (B ∗ C)` of a `QPlan`,
    leaving nested `∗` groupings inside right subtrees untouched (matching `frameStep`'s
    `goal_assoc_r` behavior). -/
private partial def flattenLeadingLeftQPlanAux (ctx : IpmCtx) (p : QPlan) (acc? : Option Expr) :
    Expr × Expr :=
  match p with
  | .node _ lExpr rExpr l _ =>
    match acc? with
    | some acc =>
      let mid := ctx.mkSepConj rExpr acc
      let (out, ha) := flattenLeadingLeftQPlanAux ctx l (some mid)
      let prf := ctx.mkApp ``EnvsEntails.sep_flat_node
        #[lExpr, rExpr, acc, mid, out, mkPropEqRefl ctx mid, ha]
      (out, prf)
    | none =>
      let (out, ha) := flattenLeadingLeftQPlanAux ctx l (some rExpr)
      let prf := ctx.mkApp ``EnvsEntails.sep_flat_node_last
        #[lExpr, rExpr, rExpr, out, mkPropEqRefl ctx rExpr, ha]
      (out, prf)
  | .leaf _ =>
    let e := p.expr
    match acc? with
    | some acc =>
      let out := ctx.mkSepConj e acc
      (out, mkPropEqRefl ctx out)
    | none => (e, mkPropEqRefl ctx e)

private def flattenLeadingLeftQPlan (ctx : IpmCtx) (p : QPlan) : Expr × Option Expr :=
  match p with
  | .node _ _ _ (.node _ _ _ _ _) _ =>
    let (out, h) := flattenLeadingLeftQPlanAux ctx p none
    (out, some h)
  | _ => (p.expr, none)

private inductive BalTree where
  | leaf (pos : Nat) (p : Expr)
  | node (l r : BalTree) (expr : Expr) (splitPos : Nat)
  deriving Inhabited

private def BalTree.expr : BalTree → Expr
  | .leaf _ p => p
  | .node _ _ e _ => e

/-- Build a balanced binary `L.sepConj` tree from `leaves[lo..hi)` together with an `O(K)`
    equality proof from the right-associated chain `leaves[lo] ∗ ... ∗ leaves[hi-1] (∗ tail?)`. -/
private partial def buildBalAcc (ctx : IpmCtx) (leaves : Array Expr) (lo hi : Nat)
    (tail? : Option Expr) : BalTree × Expr × Expr :=
  if lo + 1 ≥ hi then
    let p := leaves[lo]!
    let t := BalTree.leaf lo p
    let inE := match tail? with
      | some tl => ctx.mkSepConj p tl
      | none => p
    (t, inE, mkPropEqRefl ctx inE)
  else
    let mid := (lo + hi) / 2
    let (tR, midE, hR) := buildBalAcc ctx leaves mid hi tail?
    let (tL, inE, hL) := buildBalAcc ctx leaves lo mid (some midE)
    let treeExpr := ctx.mkSepConj tL.expr tR.expr
    let t := BalTree.node tL tR treeExpr (mid - 1)
    let h := match tail? with
      | some tl => ctx.mkApp ``EnvsEntails.bal_acc_join #[inE, midE, tl, tL.expr, tR.expr, hL, hR]
      | none => ctx.mkApp ``EnvsEntails.bal_acc_join_last #[inE, midE, tL.expr, tR.expr, hL, hR]
    (t, inE, h)

/-- Pull leaf `targetPos` from a balanced `BalTree` in `O(log K)` steps (binary search on
    `splitPos`, zero `Env.interp` unfolding). -/
private partial def pullFromBalTree (ctx : IpmCtx) (t : BalTree) (targetPos : Nat) :
    Option (Expr × Option BalTree × Expr) :=
  match t with
  | .leaf pos p =>
    if pos == targetPos then some (p, none, mkPropEqRefl ctx p) else none
  | .node l r expr splitPos =>
    if targetPos ≤ splitPos then
      match l with
      | .leaf pos p =>
        if pos == targetPos then some (p, some r, mkPropEqRefl ctx expr) else none
      | .node .. =>
        match pullFromBalTree ctx l targetPos with
        | some (p, some l', hl) =>
          let newExpr := ctx.mkSepConj l'.expr r.expr
          let h := ctx.mkApp ``EnvsEntails.bal_pull_l #[l.expr, l'.expr, r.expr, p, hl]
          some (p, some (.node l' r newExpr splitPos), h)
        | _ => none
    else
      match r with
      | .leaf pos p =>
        if pos == targetPos then
          some (p, some l, ctx.mkApp ``IpmLogic.sepConj_comm #[l.expr, p])
        else none
      | .node .. =>
        match pullFromBalTree ctx r targetPos with
        | some (p, some r', hr) =>
          let newExpr := ctx.mkSepConj l.expr r'.expr
          let h := ctx.mkApp ``EnvsEntails.bal_pull_r #[l.expr, r.expr, r'.expr, p, hr]
          some (p, some (.node l r' newExpr splitPos), h)
        | _ => none

/-- Prove `□ t.expr ⊢ □ targetLeaf` (and return `targetLeaf`) in `O(log M)` steps. -/
private partial def projBalPersWithLeaf (ctx : IpmCtx) (t : BalTree) (targetPos : Nat) :
    Option (Expr × Expr) := do
  match t with
  | .leaf pos p =>
    if pos == targetPos then return (p, ctx.mkApp ``EnvsEntails.pers_entails_box_self #[p]) else none
  | .node l r _ splitPos =>
    if targetPos ≤ splitPos then
      let (leafP, sub) ← projBalPersWithLeaf ctx l targetPos
      let step := ctx.mkApp ``EnvsEntails.pers_entails_proj_l #[l.expr, r.expr]
      let prf := ctx.mkApp ``IpmLogic.entails_trans
        #[ctx.mkPers t.expr, ctx.mkPers l.expr, ctx.mkPers leafP, step, sub]
      return (leafP, prf)
    else
      let (leafP, sub) ← projBalPersWithLeaf ctx r targetPos
      let step := ctx.mkApp ``EnvsEntails.pers_entails_proj_r #[l.expr, r.expr]
      let prf := ctx.mkApp ``IpmLogic.entails_trans
        #[ctx.mkPers t.expr, ctx.mkPers r.expr, ctx.mkPers leafP, step, sub]
      return (leafP, prf)

private def collectSpatOrder (p : QPlan) (acc : Array (Nat × Expr × Expr)) :
    Array (Nat × Expr × Expr) :=
  match p with
  | .leaf (.spatial qE sIdx pE) => acc.push (sIdx, pE, qE)
  | .leaf _ => acc
  | .node _ _ _ l r => collectSpatOrder r (collectSpatOrder l acc)

/-- Prove `ΔsMatched.interp ⊢ spatPlan.expr` in `O(K)` (in-order) or `O(K log K)` (arbitrary
    permutation via balanced `BalTree`). -/
private def proveSpatialPlan (ctx : IpmCtx) (ΔsMatched : Expr) (sLeaves : Array Expr)
    (origToCompact : Std.HashMap Nat Nat) (spatPlan : QPlan) : MetaM (Option Expr) := do
  let qLeaves := collectSpatOrder spatPlan #[]
  if qLeaves.size != sLeaves.size || sLeaves.isEmpty then return none
  let (flatS, hFlatS) ← flattenEnvRight ctx ΔsMatched none
  let (flatQ, hFlatQ?) := flattenQPlanRight ctx spatPlan
  -- Map `qLeaves` to compact `0..K-1` positions in `ΔsMatched`.
  let mut compactOrder : Array Nat := Array.mkEmpty qLeaves.size
  let mut inOrder := true
  for j in [0:qLeaves.size] do
    let (sIdx, _, _) := qLeaves[j]!
    let some cPos := origToCompact.get? sIdx | return none
    compactOrder := compactOrder.push cPos
    if cPos != j then inOrder := false
  let hFlatSToQ? : Option Expr :=
    if inOrder then
      -- `flatS` and `flatQ` have leaves in the exact same order (each leaf is defeq!).
      some (mkPropEqRefl ctx flatS)
    else
      -- General permutation: convert `flatS` -> balanced `BalTree` in `O(K)`, pull in `O(K log K)`.
      let (t0, _, hToBal) := buildBalAcc ctx sLeaves 0 sLeaves.size none
      let rec pullLoop (j : Nat) (curTree : BalTree) : Option (Expr × Expr) :=
        if j + 1 ≥ compactOrder.size then
          let targetPos := compactOrder[j]!
          match curTree with
          | .leaf pos p =>
            if pos == targetPos then some (p, mkPropEqRefl ctx p) else none
          | _ => none
        else
          let targetPos := compactOrder[j]!
          match pullFromBalTree ctx curTree targetPos with
          | some (p, some restTree, hPull) =>
            match pullLoop (j + 1) restTree with
            | some (restExpr, hRest) =>
              let outExpr := ctx.mkSepConj p restExpr
              let hStep := ctx.mkApp ``EnvsEntails.bal_step_cons
                #[curTree.expr, restTree.expr, p, restExpr, hPull, hRest]
              some (outExpr, hStep)
            | none => none
          | _ => none
      match pullLoop 0 t0 with
      | some (outExpr, hUnbal) =>
        some (mkPropEqTrans ctx flatS t0.expr outExpr hToBal hUnbal)
      | none => none
  let some hPerm := hFlatSToQ? | return none
  let hInterp := ctx.mkApp ``Env.interp #[ΔsMatched]
  let hS := if inOrder then hFlatS else mkPropEqTrans ctx hInterp flatS flatQ hFlatS hPerm
  let hEq := match hFlatQ? with
    | none => hS
    | some hFlatQ => mkPropEqTrans ctx hInterp flatQ spatPlan.expr hS
        (mkPropEqSymm ctx spatPlan.expr flatQ hFlatQ)
  return some (ctx.mkApp ``IpmLogic.entails_of_eq #[hInterp, spatPlan.expr, hEq])

/-- Prove `□ Δp.interp ⊢ nonSpatPlan.expr` in `O(P + M log M_uniq)` steps. -/
private def proveNonSpatPlan (ctx : IpmCtx) (Δp : Expr) (pLeavesAll : Array (String × Expr))
    (usedP : Array Bool) (nonSpatPlan : QPlan) : MetaM (Option Expr) := do
  -- Collect the distinct `Δp` leaves actually referenced.
  let mut pUsedLeaves : Array Expr := #[]
  let mut origToCompact : Std.HashMap Nat Nat := {}
  for i in [0:pLeavesAll.size] do
    if usedP.getD i false then
      origToCompact := origToCompact.insert i pUsedLeaves.size
      pUsedLeaves := pUsedLeaves.push pLeavesAll[i]!.2
  if pUsedLeaves.isEmpty then
    -- Only `.emp` and `.pure` leaves!
    let ΔpInterp := ctx.mkApp ``Env.interp #[Δp]
    let rec provePureOnly : QPlan → Option Expr
      | .leaf (.emp _) => some (ctx.mkApp ``EnvsEntails.pers_entails_emp #[ΔpInterp])
      | .leaf (.pure _ φ hφ) => some (ctx.mkApp ``EnvsEntails.pers_entails_pure #[ΔpInterp, φ, hφ])
      | .node _ lExpr rExpr l r => do
        let hl ← provePureOnly l
        let hr ← provePureOnly r
        return ctx.mkApp ``EnvsEntails.pers_entails_sepConj #[ΔpInterp, lExpr, rExpr, hl, hr]
      | _ => none
    return provePureOnly nonSpatPlan
  -- Split `Δp` ONCE into `(ΔpUsed, ΔpUnused)`, flatten `ΔpUsed`, and build balanced `BalTree`.
  let (ΔpUsed, ΔpUnused, hSplitP) ← splitEnvCtxByMask ctx Δp usedP
  let (flatP, hFlatP) ← flattenEnvRight ctx ΔpUsed none
  let (tP, _, hToBal) := buildBalAcc ctx pUsedLeaves 0 pUsedLeaves.size none
  let ΔpUsedInterp := ctx.mkApp ``Env.interp #[ΔpUsed]
  let hEqP := mkPropEqTrans ctx ΔpUsedInterp flatP tP.expr hFlatP hToBal
  let rec proveUnderBal : QPlan → Option Expr
    | .leaf (.emp _) => some (ctx.mkApp ``EnvsEntails.pers_entails_emp #[tP.expr])
    | .leaf (.pure _ φ hφ) => some (ctx.mkApp ``EnvsEntails.pers_entails_pure #[tP.expr, φ, hφ])
    | .leaf (.persBox _ pIdx _) => do
      let cPos ← origToCompact.get? pIdx
      let (_, hBox) ← projBalPersWithLeaf ctx tP cPos
      return hBox
    | .leaf (.pers _ pIdx _) => do
      let cPos ← origToCompact.get? pIdx
      let (leafP, hBox) ← projBalPersWithLeaf ctx tP cPos
      let hElim := ctx.mkApp ``EnvsEntails.pers_entails_self #[leafP]
      return ctx.mkApp ``IpmLogic.entails_trans #[ctx.mkPers tP.expr, ctx.mkPers leafP, leafP, hBox, hElim]
    | .node _ lExpr rExpr l r => do
      let hl ← proveUnderBal l
      let hr ← proveUnderBal r
      return ctx.mkApp ``EnvsEntails.pers_entails_sepConj #[tP.expr, lExpr, rExpr, hl, hr]
    | _ => none
  let some hBal := proveUnderBal nonSpatPlan | return none
  let hUsed := ctx.mkApp ``EnvsEntails.pers_entails_of_eq
    #[ΔpUsedInterp, tP.expr, nonSpatPlan.expr, hEqP, hBal]
  return some (ctx.mkApp ``EnvsEntails.pers_entails_of_split
    #[Δp, ΔpUsed, ΔpUnused, nonSpatPlan.expr, hSplitP, hUsed])

private partial def planQAux (ctx : IpmCtx) (mayMatchSepConj : Bool)
    (tryMatchLeaf : Expr → TacticM (Option LeafMatch)) (e : Expr) : TacticM QPlan := do
  let e ← instantiateMVars e
  if let some (a, b) := ctx.isSepConj? e then
    if mayMatchSepConj then
      if let some m ← tryMatchLeaf e then
        return .leaf m
    let pl ← planQAux ctx mayMatchSepConj tryMatchLeaf a
    let pr ← planQAux ctx mayMatchSepConj tryMatchLeaf b
    return .node e pl.expr pr.expr pl pr
  else
    match ← tryMatchLeaf e with
    | some m => return .leaf m
    | none => return .leaf (.unmatched e)

/-- Single-shot `O(N + G)` / `O(N + K log K)` batch framer for `EnvsEntails Δp Δs Q`.
    Pre-indexes `Δp` and `Δs` by exact `Expr` + `atomBucketKey` with an `O(1)` `HashSet` for
    `onlyNames?`, matches all goal leaves left-to-right in one pass, splits `Δs` and `Q` once
    (preserving exact left-to-right order of unmatched goal conjuncts), and assigns `mvarId`
    in a single shot with zero per-step `mvarId.apply` or `O(N²)` `Env.pull_node_*` chains.
    Returns `none` only if `Δp`/`Δs` contain non-canonical `Env` terms so callers can fall back. -/
private partial def frameBatch (mvarId : MVarId) (onlyNames? : Option (Array String))
    (bang : Bool) (mayMatchSepConj : Bool) : TacticM (Option (List MVarId × Bool)) := do
  mvarId.withContext do
    let some (ctx, Δp, Δs, Q0) ← parseEnvsEntailsCtx? (← mvarId.getType)
      | return some ([mvarId], false)
    let Q ← instantiateMVars Q0
    -- Fast path 0: goal is `emp`.
    if ctx.isEmp Q then
      mvarId.assign (ctx.mkApp ``EnvsEntails.emp_intro #[Δp, Δs])
      return some ([], true)
    -- Fast path 1: goal is `⌜φ⌝` in `bang` mode.
    if let some φ := ctx.isPure? Q then
      if bang then
        let saved ← saveState
        let mv ← mkFreshExprMVar φ .syntheticOpaque `hpure
        if ← trySolvePureGoal mv.mvarId! then
          mvarId.assign (ctx.mkApp ``EnvsEntails.pure_intro #[Δp, Δs, φ, ← instantiateMVars mv])
          return some ([], true)
        restoreState saved
      return some ([mvarId], false)
    let onlySet? : Option (Std.HashSet String) :=
      onlyNames?.map fun ns => ns.foldl (init := {}) fun s n => s.insert n
    let some pIdx ← buildEnvLeafIndex Δp onlySet? | return none
    let some sIdx ← buildEnvLeafIndex Δs onlySet? | return none
    let usedP ← IO.mkRef (Array.replicate pIdx.leaves.size false)
    let usedS ← IO.mkRef (Array.replicate sIdx.leaves.size false)
    let hasMatch ← IO.mkRef false
    let hasSpat ← IO.mkRef false
    let hasNonSpat ← IO.mkRef false
    let tryMatchLeaf (atom : Expr) : TacticM (Option LeafMatch) := do
      let atom ← instantiateMVars atom
      if ctx.isEmp atom then
        hasMatch.set true; hasNonSpat.set true
        return some (.emp atom)
      if bang then
        if let some φ := ctx.isPure? atom then
          let saved ← saveState
          let mv ← mkFreshExprMVar φ .syntheticOpaque `hpure
          if ← trySolvePureGoal mv.mvarId! then
            hasMatch.set true; hasNonSpat.set true
            return some (.pure atom φ (← instantiateMVars mv))
          restoreState saved
      if let some inner := ctx.isPers? atom then
        if let some (pi, pE) ← lookupEnvIndex pIdx none inner then
          usedP.modify fun u => u.set! pi true
          hasMatch.set true; hasNonSpat.set true
          return some (.persBox atom pi pE)
      if let some (pi, pE) ← lookupEnvIndex pIdx none atom then
        usedP.modify fun u => u.set! pi true
        hasMatch.set true; hasNonSpat.set true
        return some (.pers atom pi pE)
      let curUsedS ← usedS.get
      if let some (si, pE) ← lookupEnvIndex sIdx (some curUsedS) atom then
        usedS.modify fun u => u.set! si true
        hasMatch.set true; hasSpat.set true
        return some (.spatial atom si pE)
      return none
    let plan ← planQAux ctx mayMatchSepConj tryMatchLeaf Q
    if !(← hasMatch.get) then
      let (qFlat, hqFlat?) := flattenLeadingLeftQPlan ctx plan
      match hqFlat? with
      | none => return some ([mvarId], false)
      | some hqFlat =>
        let rTy := ctx.mkApp ``EnvsEntails #[Δp, Δs, qFlat]
        let mv ← mkFreshExprMVar rTy .syntheticOpaque (← mvarId.getTag)
        mvarId.assign (ctx.mkApp ``EnvsEntails.goal_eq_of_eq #[Δp, Δs, Q, qFlat, hqFlat, mv])
        return some ([mv.mvarId!], false)
    let uP ← usedP.get
    let uS ← usedS.get
    let didSpat ← hasSpat.get
    let didNonSpat ← hasNonSpat.get
    -- Split `Q` into `(matchedPlan, remPlan?, hSplitQ?)` and right-associate only the leading
    -- left spine of the residual goal (preserving nested `∗` groupings in right subtrees).
    let (mPlan, remExpr?, hSplitQ?) ← match splitQPlan ctx QPlan.isMatchedLeaf plan with
      | .allLeft mp => pure (mp, none, none)
      | .allRight _ => return some ([mvarId], false)
      | .both mp rp hq =>
        let (rFlat, hrFlat?) := flattenLeadingLeftQPlan ctx rp
        let hq' := match hrFlat? with
          | none => hq
          | some hr =>
            ctx.mkApp ``EnvsEntails.sep_split_rhs_eq #[Q, mp.expr, rp.expr, rFlat, hq, hr]
        pure (mp, some rFlat, some hq')
    -- Prepare `Δs` split if any spatial leaf was matched.
    let mut ΔsMatched := ctx.mkEnvEmpty
    let mut ΔsRem := Δs
    let mut hSplitS := mkPropEqRefl ctx (ctx.mkApp ``Env.interp #[Δs])
    let mut sLeavesUsed : Array Expr := #[]
    let mut sOrigToCompact : Std.HashMap Nat Nat := {}
    if didSpat then
      let (sm, sr, hs) ← splitEnvCtxByMask ctx Δs uS
      ΔsMatched := sm; ΔsRem := sr; hSplitS := hs
      for i in [0:sIdx.leaves.size] do
        if uS.getD i false then
          sOrigToCompact := sOrigToCompact.insert i sLeavesUsed.size
          sLeavesUsed := sLeavesUsed.push sIdx.leaves[i]!.2
    -- Build residual goal metavariable (at most 1) if `remExpr?` is `some`.
    let (remMV?, outGoals) ← match remExpr? with
      | none => pure (none, [])
      | some rE =>
        let rTy := ctx.mkApp ``EnvsEntails #[Δp, ΔsRem, rE]
        let mv ← mkFreshExprMVar rTy .syntheticOpaque (← mvarId.getTag)
        pure (some mv, [mv.mvarId!])
    -- Build the single-shot proof term for `mvarId`.
    let prf? : Option Expr ←
      if didSpat && !didNonSpat then
        let some hSpat ← proveSpatialPlan ctx ΔsMatched sLeavesUsed sOrigToCompact mPlan | pure none
        match remExpr?, hSplitQ?, remMV? with
        | none, _, _ =>
          pure (some (ctx.mkApp ``EnvsEntails.batch_frame_spat_only_all
            #[Δp, Δs, ΔsMatched, ΔsRem, Q, hSplitS, hSpat]))
        | some rE, some hSq, some mv =>
          pure (some (ctx.mkApp ``EnvsEntails.batch_frame_spat_only
            #[Δp, Δs, ΔsMatched, ΔsRem, Q, mPlan.expr, rE, hSplitS, hSq, hSpat, mv]))
        | _, _, _ => pure none
      else if !didSpat && didNonSpat then
        let some hPers ← proveNonSpatPlan ctx Δp pIdx.leaves uP mPlan | pure none
        match remExpr?, hSplitQ?, remMV? with
        | none, _, _ =>
          pure (some (ctx.mkApp ``EnvsEntails.batch_frame_pers_only_all #[Δp, Δs, Q, hPers]))
        | some rE, some hSq, some mv =>
          pure (some (ctx.mkApp ``EnvsEntails.batch_frame_pers_only
            #[Δp, Δs, Q, mPlan.expr, rE, hSq, hPers, mv]))
        | _, _, _ => pure none
      else
        -- Both spatial and non-spatial matched leaves: split `mPlan` into `(nonSpat, spat)`.
        match splitQPlan ctx (fun m => !QPlan.isSpatLeaf m) mPlan with
        | .both nsPlan spPlan hSplitM =>
          let some hPers ← proveNonSpatPlan ctx Δp pIdx.leaves uP nsPlan | pure none
          let some hSpat ← proveSpatialPlan ctx ΔsMatched sLeavesUsed sOrigToCompact spPlan | pure none
          let ΔpInterp := ctx.mkApp ``Env.interp #[Δp]
          let ΔsMInterp := ctx.mkApp ``Env.interp #[ΔsMatched]
          let hComb0 := ctx.mkApp ``EnvsEntails.pers_and_spat_entails
            #[ΔpInterp, ΔsMInterp, nsPlan.expr, spPlan.expr, hPers, hSpat]
          let hComb := ctx.mkApp ``EnvsEntails.sep_entails_of_eq
            #[ctx.mkSepConj (ctx.mkPers ΔpInterp) ΔsMInterp, mPlan.expr,
              ctx.mkSepConj nsPlan.expr spPlan.expr, hSplitM, hComb0]
          match remExpr?, hSplitQ?, remMV? with
          | none, _, _ =>
            pure (some (ctx.mkApp ``EnvsEntails.batch_frame_all
              #[Δp, Δs, ΔsMatched, ΔsRem, Q, hSplitS, hComb]))
          | some rE, some hSq, some mv =>
            pure (some (ctx.mkApp ``EnvsEntails.batch_frame
              #[Δp, Δs, ΔsMatched, ΔsRem, Q, mPlan.expr, rE, hSplitS, hSq, hComb, mv]))
          | _, _, _ => pure none
        | _ => pure none
    let some prf := prf? | return none
    mvarId.assign prf
    -- When `Δp`/`Δs` contain compound `∗`-conjunction hypotheses, framing out inner atoms can
    -- expose a residual goal that now matches a compound hypothesis verbatim; re-run once.
    if mayMatchSepConj then
      if let [gRem] := outGoals then
        if let some (gs2, _) ← frameBatch gRem onlyNames? bang true then
          return some (gs2, true)
    return some (outGoals, true)

/-- Count right-associated `∗`-conjuncts in `Q` (used to bound fallback rotation passes). -/
private partial def countSepConj (ctx : IpmCtx) (e : Expr) : Nat :=
  match ctx.isSepConj? e with
  | some (a, b) => countSepConj ctx a + countSepConj ctx b
  | none => 1

/-- Walk a `∗`-tree `Q` left-to-right to pull the first frameable leaf conjunct `T` to the front
    while preserving the exact left-to-right order of all remaining conjuncts `R`, returning
    `(T, R, h : Q = T ∗ R)`. -/
private partial def pullFrameableConjunct? (ctx : IpmCtx) (Q : Expr) (canFrame : Expr → TacticM Bool) :
    TacticM (Option (Expr × Expr × Expr)) := do
  let Q ← instantiateMVars Q
  if let some (a, b) := ctx.isSepConj? Q then
    if ← canFrame a then
      return some (a, b, ctx.mkApp ``EnvsEntails.goal_pull_here_l #[a, b])
    if let some (t, r, h) ← pullFrameableConjunct? ctx a canFrame then
      return some (t, ctx.mkSepConj r b,
        ctx.mkApp ``EnvsEntails.goal_pull_in_l #[a, b, t, r, h])
    if ← canFrame b then
      return some (b, a, ctx.mkApp ``EnvsEntails.goal_pull_here_r #[a, b])
    if let some (t, r, h) ← pullFrameableConjunct? ctx b canFrame then
      return some (t, ctx.mkSepConj a r,
        ctx.mkApp ``EnvsEntails.goal_pull_in_r #[a, b, t, r, h])
    return none
  return none

/-- Recursively flatten a right-associated `∗`-goal and cancel every atom matched in `Δp` or `Δs`.
    `rotBudget` bounds deep pull passes so non-matching goals terminate in `O(k)`
    and hand off cleanly to Tier-2 (`sepFrameCore`).
    Returns `(remainingGoals, madeProgress)`. -/
partial def frameStep (mvarId : MVarId) (onlyNames? : Option (Array String))
    (bang : Bool) (rotBudget : Option Nat := none)
    (mayMatchSepConj : Bool := true) (alreadyNorm : Bool := false) :
    TacticM (List MVarId × Bool) := do
  let mvarId ← if alreadyNorm then pure mvarId else normIpmGoal mvarId
  let mvarId ← mvarId.withContext do
    let some (ctx, Δp, Δs, Q0) ← parseEnvsEntailsCtx? (← mvarId.getType)
      | return mvarId
    let Q0 ← instantiateMVars Q0
    let mut Qcur := Q0
    if Qcur.cleanupAnnotations.isLet then
      let Q1 := stripHeadLets Qcur
      if Q1 != Qcur then Qcur := Q1
    if containsNamed Qcur then
      let Q2 := stripSepTreeNamed ctx Qcur
      if Q2 != Qcur then Qcur := Q2
    if Qcur != Q0 then
      return ← mvarId.replaceTargetDefEq (ctx.mkEnvsEntails Δp Δs Qcur)
    return mvarId
  if rotBudget.isNone then
    if let some res ← frameBatch mvarId onlyNames? bang mayMatchSepConj then
      return res
  mvarId.withContext do
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← mvarId.getType)
      | return ([mvarId], false)
    let Q ← instantiateMVars Q
    let budget := rotBudget.getD (countSepConj ctx Q)
    -- 1. Goal is `emp`: close immediately by affinity!
    if ctx.isEmp Q then
      let _ ← mvarId.apply (ctx.mkApp ``EnvsEntails.emp_intro #[])
      return ([], true)
    -- 2. Goal is `⌜φ⌝`: in `bang` mode, try closing directly.
    if (ctx.isPure? Q).isSome then
      if bang then
        let saved ← saveState
        let [gPure] ← mvarId.apply (ctx.mkApp ``EnvsEntails.pure_intro #[])
          | return ([mvarId], false)
        if ← trySolvePureGoal gPure then
          return ([], true)
        else
          restoreState saved
      return ([mvarId], false)
    -- 3. Exact match of the entire goal `Q` against `Δp` or `Δs`!
    --    Skip scanning all leaves when `Q` is a `∗`-conjunction and no leaf in `Δp`/`Δs` can match `∗`.
    if mayMatchSepConj || (ctx.isSepConj? Q).isNone then
      if let some (isPers, p, rem, hpull) ← findMatchingHypCtx? ctx Δp Δs Q onlyNames? then
        let he := ctx.mkEntailsRefl p
        if isPers then
          let prf := ctx.mkApp ``EnvsEntails.elim_pers_exact #[Δp, rem, Δs, p, Q, hpull, he]
          let _ ← mvarId.apply prf
          return ([], true)
        else
          let prf := ctx.mkApp ``EnvsEntails.elim_spatial_exact #[Δp, Δs, rem, p, Q, hpull, he]
          let _ ← mvarId.apply prf
          return ([], true)
    -- 4. Goal is `□ Q1`: check `Δp` for `Q1` directly!
    if let some q1 := ctx.isPers? Q then
      if let some (_, p, rem, hpull) ← pullEnvCtxBy? ctx Δp (fun n p => do
          match onlyNames? with
          | some ns => if !ns.contains n then return false
          | none => return ← atomsMatch p q1
          atomsMatch p q1) then
        let he := ctx.mkEntailsRefl (ctx.mkPers p)
        let prf := ctx.mkApp ``EnvsEntails.elim_pers_exact_box #[Δp, rem, Δs, p, Q, hpull, he]
        let _ ← mvarId.apply prf
        return ([], true)
    -- 5. Goal is `Q1 ∗ Q2`: normalize left-nested `((A ∗ B) ∗ C)` -> `(A ∗ (B ∗ C))`, then try
    --    framing `Q1` (or `Q2` if `Q1` didn't match)!
    if let some (q1, q2) := ctx.isSepConj? Q then
      -- Re-associate `(A ∗ B) ∗ C` to `A ∗ (B ∗ C)` cleanly.
      if (ctx.isSepConj? q1).isSome then
        let [g] ← mvarId.apply (ctx.mkApp ``EnvsEntails.goal_assoc_r #[])
          | return ([mvarId], false)
        return ← frameStep g onlyNames? bang (some budget) mayMatchSepConj true
      -- Drop `emp ∗ Q2` or `Q1 ∗ emp`.
      if ctx.isEmp q1 then
        let [g] ← mvarId.apply (ctx.mkApp ``EnvsEntails.goal_emp_left #[])
          | return ([mvarId], false)
        let (gs, _) ← frameStep g onlyNames? bang none mayMatchSepConj true
        return (gs, true)
      if ctx.isEmp q2 then
        let [g] ← mvarId.apply (ctx.mkApp ``EnvsEntails.goal_emp_right #[])
          | return ([mvarId], false)
        let (gs, _) ← frameStep g onlyNames? bang none mayMatchSepConj true
        return (gs, true)
      -- Pure conjunct `⌜φ⌝ ∗ Q2` in `bang` mode.
      if bang && (ctx.isPure? q1).isSome then
        let saved ← saveState
        let [gPure, gRest] ← mvarId.apply (ctx.mkApp ``EnvsEntails.pure_sepConj_intro #[])
          | return ([mvarId], false)
        if ← trySolvePureGoal gPure then
          let (gs, _) ← frameStep gRest onlyNames? bang none mayMatchSepConj true
          return (gs, true)
        else
          restoreState saved
      -- Try matching `q1` (or `□ q1'` when `q1 = □ q1'`) against `Δp` / `Δs`.
      if let some q1Inner := ctx.isPers? q1 then
        if let some (_, p, rem, hpull) ← pullEnvCtxBy? ctx Δp (fun n p => do
            match onlyNames? with
            | some ns => if !ns.contains n then return false
            | none => return ← atomsMatch p q1Inner
            atomsMatch p q1Inner) then
          let he := ctx.mkEntailsRefl p
          let prf := ctx.mkApp ``EnvsEntails.frame_pers_box_left
            #[Δp, rem, Δs, p, q1Inner, q2, hpull, he]
          let [gRest] ← mvarId.apply prf | return ([mvarId], false)
          let (gs, _) ← frameStep gRest onlyNames? bang none mayMatchSepConj true
          return (gs, true)
      if let some (isPers, p, rem, hpull) ← findMatchingHypCtx? ctx Δp Δs q1 onlyNames? then
        let he := ctx.mkEntailsRefl p
        let prf :=
          if isPers then
            ctx.mkApp ``EnvsEntails.frame_pers_left #[Δp, rem, Δs, p, q1, q2, hpull, he]
          else
            ctx.mkApp ``EnvsEntails.frame_spatial_left #[Δp, Δs, rem, p, q1, q2, hpull, he]
        let [gRest] ← mvarId.apply prf | return ([mvarId], false)
        let (gs, _) ← frameStep gRest onlyNames? bang none mayMatchSepConj true
        return (gs, true)
      -- If `q1` didn't match, try matching `q2` directly (when `q2` is a leaf or whole match).
      if bang && (ctx.isPure? q2).isSome then
        let saved ← saveState
        let [gRest, gPure] ← mvarId.apply (ctx.mkApp ``EnvsEntails.sepConj_pure_intro #[])
          | return ([mvarId], false)
        if ← trySolvePureGoal gPure then
          let (gs, _) ← frameStep gRest onlyNames? bang none mayMatchSepConj true
          return (gs, true)
        else
          restoreState saved
      if let some q2Inner := ctx.isPers? q2 then
        if let some (_, p, rem, hpull) ← pullEnvCtxBy? ctx Δp (fun n p => do
            match onlyNames? with
            | some ns => if !ns.contains n then return false
            | none => return ← atomsMatch p q2Inner
            atomsMatch p q2Inner) then
          let he := ctx.mkEntailsRefl p
          let prf := ctx.mkApp ``EnvsEntails.frame_pers_box_right
            #[Δp, rem, Δs, p, q1, q2Inner, hpull, he]
          let [gRest] ← mvarId.apply prf | return ([mvarId], false)
          let (gs, _) ← frameStep gRest onlyNames? bang none mayMatchSepConj true
          return (gs, true)
      if mayMatchSepConj || (ctx.isSepConj? q2).isNone then
        if let some (isPers, p, rem, hpull) ← findMatchingHypCtx? ctx Δp Δs q2 onlyNames? then
          let he := ctx.mkEntailsRefl p
          let prf :=
            if isPers then
              ctx.mkApp ``EnvsEntails.frame_pers_right #[Δp, rem, Δs, p, q1, q2, hpull, he]
            else
              ctx.mkApp ``EnvsEntails.frame_spatial_right #[Δp, Δs, rem, p, q1, q2, hpull, he]
          let [gRest] ← mvarId.apply prf | return ([mvarId], false)
          let (gs, _) ← frameStep gRest onlyNames? bang none mayMatchSepConj true
          return (gs, true)
      -- Order-preserving deep pull: find the first frameable leaf inside `q2`, pull only that
      -- leaf to the front (`Q = t ∗ (q1 ∗ r)`), and preserve the exact left-to-right order of
      -- every unframed conjunct (`q1` stays ahead of `r`!).
      if budget > 1 && (ctx.isSepConj? q2).isSome then
        let canFrame (atom : Expr) : TacticM Bool := do
          let atom ← instantiateMVars atom
          if (ctx.isSepConj? atom).isSome then
            return false
          if ctx.isEmp atom then
            return true
          let savedCheck ← saveState
          try
            if bang then
              if let some φ := ctx.isPure? atom then
                let mv ← mkFreshExprMVar φ
                let ok ← trySolvePureGoal mv.mvarId!
                return ok
            if let some inner := ctx.isPers? atom then
              if (← pullEnvCtxBy? ctx Δp (fun n p => do
                  match onlyNames? with
                  | some ns => if !ns.contains n then return false
                  | none => return ← atomsMatch p inner
                  atomsMatch p inner)).isSome then
                return true
            return (← findMatchingHypCtx? ctx Δp Δs atom onlyNames?).isSome
          finally
            restoreState savedCheck
        if let some (t, r, hSub) ← pullFrameableConjunct? ctx q2 canFrame then
          let saved ← saveState
          let hAll := ctx.mkApp ``EnvsEntails.goal_pull_in_r #[q1, q2, t, r, hSub]
          let qNew := ctx.mkSepConj t (ctx.mkSepConj q1 r)
          let prf := ctx.mkApp ``EnvsEntails.conseq_goal_eq #[Δp, Δs, Q, qNew, hAll]
          let gPulled :: _ ← mvarId.apply prf | do
            restoreState saved
            return ([mvarId], false)
          let (gs, prog) ← frameStep gPulled onlyNames? bang (some (budget - 1)) mayMatchSepConj true
          if prog then
            return (gs, true)
          else
            restoreState saved
            return ([mvarId], false)
      return ([mvarId], false)
    return ([mvarId], false)

/-- Full deterministic `iFrame` / `iFrame!` entry point:
    1. Normalizes `mvarId` once up front, then runs fast `O(n log n)` named-environment framing (`frameStep`).
    2. If residual goal remains and `onlyNames? = none`, tries `sepFrameCore` fallback
       (which handles `ptsTo`/`ptsToUninit` sub-slice carving, `SpatialPlanner`, `StackBelow`
       shrinking, and `|==>` updates across all registered `SepOpsNames`). -/
def iFrameCore (mvarId : MVarId) (onlyNames? : Option (Array String)) (bang : Bool) :
    TacticM (List MVarId) := do
  let mvarId ← normIpmGoal mvarId
  let mayMatchSepConj ← mvarId.withContext do
    let some (ctx, Δp, Δs, _) ← parseEnvsEntailsCtx? (← mvarId.getType) | return true
    if ← envMayMatchSepConj ctx Δp then return true
    envMayMatchSepConj ctx Δs
  let (gs, _) ← frameStep mvarId onlyNames? bang none mayMatchSepConj true
  let gs ← gs.mapM fun g => (normIpmGoal g : TacticM MVarId)
  if gs.isEmpty || onlyNames?.isSome then
    return gs
  -- Try Tier-2 `sepFrameCore` fallback on each remaining goal when it can make progress / close.
  let mut outGoals : List MVarId := []
  for g in gs do
    let saved ← saveState
    try
      let some (ctx, _, _, _) ← g.withContext do parseEnvsEntailsCtx? (← g.getType)
        | do restoreState saved; outGoals := outGoals ++ [g]; continue
      let some ops := ctx.ops
        | do restoreState saved; outGoals := outGoals ++ [g]; continue
      let [gEnt0] ← g.apply (ctx.mkApp ``EnvsEntails.stop #[])
        | do restoreState saved; outGoals := outGoals ++ [g]; continue
      let s0 := mkIdent ``AtomSep.IPM.Env.interp
      let s1 := mkIdent ops.persEmpSimp
      let s2 := mkIdent ops.persSepConjSimp
      let s3 := mkIdent ops.empSepConjSimp
      let s4 := mkIdent ops.sepConjEmpSimp
      let sInst := mkIdent ops.ipmInst
      let gsEnt ← evalTacticAt
        (← `(tactic| try simp only [AtomSep.IPM.IpmLogic.Entails, AtomSep.IPM.IpmLogic.sepConj,
            AtomSep.IPM.IpmLogic.pers, AtomSep.IPM.IpmLogic.emp, $sInst:ident,
            $s0:ident, $s1:ident, $s2:ident, $s3:ident, $s4:ident]))
        gEnt0
      let [gEnt] := gsEnt
        | do restoreState saved; outGoals := outGoals ++ [g]; continue
      let rem ← AtomSep.sepFrameCore gEnt
      if rem.isEmpty then
        continue
      else if bang then
        -- Try discharging remaining pure side-conditions with `trySolvePureGoal`!
        let mut leftover : List MVarId := []
        for rg in rem do
          if !(← trySolvePureGoal rg) then
            leftover := leftover ++ [rg]
        if leftover.isEmpty then
          continue
        else
          -- Only keep `sepFrameCore` result if every remaining goal is pure `Prop` (not `Entails`)
          let mut allPure := true
          for rg in leftover do
            let rty ← rg.withContext do instantiateMVars (← rg.getType)
            if (ctx.isEntails? rty).isSome then
              allPure := false
          if allPure then
            outGoals := outGoals ++ leftover
            continue
      restoreState saved
      outGoals := outGoals ++ [g]
    catch _ =>
      restoreState saved
      outGoals := outGoals ++ [g]
  return outGoals

/-! ## 4. Iris-Style Pretty Printer for `EnvsEntails` -/

/-- Delaborate an `Env` expression into an array of `(name, Term)` preserving `SubExpr` info. -/
private partial def delabEnvEntries : DelabM (Array (Name × Term)) := do
  let e ← getExpr
  match e.getAppFnArgs with
  | (``Env.empty, #[_]) => return #[]
  | (``Env.leaf, #[_, n, _]) =>
    let nm := match n with | .lit (.strVal s) => Name.mkSimple s | _ => Name.mkSimple "?"
    let pStx ← withAppArg delab
    return #[(nm, pStx)]
  | (``Env.node, #[_, _, _]) =>
    let l ← withAppFn (withAppArg delabEnvEntries)
    let r ← withAppArg delabEnvEntries
    return l ++ r
  | (``Env.mkNode, #[_, _, _]) =>
    let l ← withAppFn (withAppArg delabEnvEntries)
    let r ← withAppArg delabEnvEntries
    return l ++ r
  | _ =>
    let pStx ← delab
    return #[(Name.mkSimple "?", pStx)]

/-- Pretty-print `EnvsEntails Δp Δs Q` in clean Iris proof-mode format for any `IpmLogic`. -/
@[app_delab AtomSep.IPM.EnvsEntails]
def delabEnvsEntails : Delab := do
  let e ← getExpr
  guard <| e.isAppOfArity ``EnvsEntails 5
  let pers ← withNaryArg 2 delabEnvEntries
  let spat ← withNaryArg 3 delabEnvEntries
  let qStx ← withNaryArg 4 delab
  let mut pLines : Array (TSyntax `ipmPersLine) := #[]
  for (nm, pStx) in pers do
    let id := mkIdent nm
    pLines := pLines.push (← `(ipmPersLine| □ $id:ident : $pStx))
  let mut sLines : Array (TSyntax `ipmSpatLine) := #[]
  for (nm, pStx) in spat do
    let id := mkIdent nm
    sLines := sLines.push (← `(ipmSpatLine| $id:ident : $pStx))
  `(term| IPM $pLines* ──────────────────────── $sLines* ⊢ $qStx)

/-- Replace concrete registered `IpmOpsNames` heads (`sepConj`, `emp`, `pure`, `bupd`, `pers`,
    `ptsTo`, `ptsToUninit`) inside `e` with their polymorphic `@IpmLogic.<op> ctx.propTy ctx.inst`
    projections so expected-type unification against polymorphic `[IpmLogic Prop_]` lemmas
    (e.g. `IPM.Memory`) succeeds structurally before running postponed tactic arguments. -/
private partial def liftPropToIpmLogic (ctx : IpmCtx) (e : Expr) : Expr :=
  match ctx.ops with
  | none => e
  | some o =>
    let mkPoly (proj : Name) (args : Array Expr) : Expr :=
      mkAppN (mkConst proj) (#[ctx.propTy, ctx.inst] ++ args)
    e.replace fun sub =>
      match sub.getAppFnArgs with
      | (fn, args) =>
        if fn == o.sepConj && args.size == 2 then
          some (mkPoly ``IpmLogic.sepConj #[liftPropToIpmLogic ctx args[0]!, liftPropToIpmLogic ctx args[1]!])
        else if fn == o.emp && args.size == 0 then
          some (mkPoly ``IpmLogic.emp #[])
        else if fn == o.pure && args.size == 1 then
          some (mkPoly ``IpmLogic.pure #[args[0]!])
        else if fn == o.bupd && args.size == 1 then
          some (mkPoly ``IpmLogic.bupd #[liftPropToIpmLogic ctx args[0]!])
        else if fn == o.pers && args.size == 1 then
          some (mkPoly ``IpmLogic.pers #[liftPropToIpmLogic ctx args[0]!])
        else if fn == o.ptsTo && args.size == 3 then
          some (mkPoly ``IpmLogic.ptsTo args)
        else if fn == o.ptsToUninit && args.size == 2 then
          some (mkPoly ``IpmLogic.ptsToUninit args)
        else
          none

/-- Try elaborating `e` against `expectedTy` and synthesizing postponed tactics; return `none`
    (restoring state and message log cleanly) if elaboration throws or logs any error. -/
private def tryElabTermNoErrors (e : Term) (expectedTy : Option Expr) : TacticM (Option Expr) := do
  let saved ← saveState
  let oldMsgs ← Core.getMessageLog
  Core.resetMessageLog
  try
    let val ← elabTerm e expectedTy
    Term.synthesizeSyntheticMVarsNoPostponing
    let newMsgs ← Core.getMessageLog
    if newMsgs.hasErrors then
      restoreState saved
      Core.setMessageLog oldMsgs
      return none
    Core.setMessageLog (oldMsgs ++ newMsgs)
    return some val
  catch _ =>
    restoreState saved
    Core.setMessageLog oldMsgs
    return none

/-- Elaborate `e` with premise/conclusion-directed expected type `a ⊢ b`, trying both the
    concrete registered `ctx.mkEntails a b` and the polymorphic `@IpmLogic.Entails ctx.propTy
    ctx.inst (liftPropToIpmLogic ctx a) (liftPropToIpmLogic ctx b)` so polymorphic `[IpmLogic Prop_]`
    lemmas (e.g. `IPM.Memory`) receive full metavariable unification before discharging explicit
    proof arguments (`by omega`, `by bv_omega`). -/
def elabTermWithEntails (ctx : IpmCtx) (e : Term) (a b : Expr) : TacticM Expr := do
  if let some val ← tryElabTermNoErrors e (some (ctx.mkEntails a b)) then
    return val
  let polyTy := mkAppN (mkConst ``IpmLogic.Entails)
    #[ctx.propTy, ctx.inst, liftPropToIpmLogic ctx a, liftPropToIpmLogic ctx b]
  if let some val ← tryElabTermNoErrors e (some polyTy) then
    return val
  elabTerm e none

end AtomSep.IPM.Engine
