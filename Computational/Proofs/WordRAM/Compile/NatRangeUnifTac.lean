/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import Computational.Proofs.WordRAM.Compile.NatRangeUnif  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.NatRangeUnfold

/-!
# `unif_close`: closing `NatRange` residuals against uniform shapes

Untrusted proof automation. After `natr_unfold`, an `aComp` obligation over uniform-shape inputs
is a conjunction of `Caps w t s`, `Shp.Le t s (Shp.unif cap B n t)`, `Fits w e` and arithmetic
leaves, where `s` is built from `Shp.max`, `Shp.zero`, `Shp.unif`, `ofB` and tuples.
`unif_close cap hm hCM Bm Nm hL [ids]` closes these goals by a syntax-directed walk:

* `Caps w t s` becomes `Shp.Le t s (Shp.unif cap Bm Nm t)` through `caps_of_le` and `hCM`;
* `Shp.Le t s (unif ..)` is split by the head of `s` (`max_le`, `zero_le_unif`, `unif_mono`,
  `ofB_le_unif`), or else by the head of `whnf t` (the `le_unif_*` lemmas below);
* `Fits w (opFitsK * w * (k + 1))` goes to `hL`;
* every other leaf goes to `omega`, after `simp only [ids, Fits, ..] at *` if needed.

The walk dispatches on the goal head only, never by trial unification, so its cost is linear in
the residual.
-/
open Computational.Proofs.WordRAM.Compile.NatRange (Caps Shp)
open Computational.Proofs.WordRAM.Compile.NatRangeUnif (caps_of_le ofB_le_unif unif_mono zero_le_unif)
open ReductionDsl (Sig Ty)

public section

namespace Computational.Proofs.WordRAM.Compile.NatRangeUnifTac

set_option autoImplicit false

open _root_.ReductionDsl (Sig Ty)

variable {S : Sig} (cap : S.Base → Nat → Nat) {B n : Nat}

theorem le_unif_base {b : S.Base} {a : Shp (.base b)} (h1 : (show Nat × Nat from a).1 ≤ B)
    (h2 : (show Nat × Nat from a).2 ≤ cap b B) : Computational.Proofs.WordRAM.Compile.NatRange.Shp.Le (.base b) a (Computational.Proofs.WordRAM.Compile.NatRangeUnif.Shp.unif cap B n (.base b)) :=
  ⟨h1, h2⟩

theorem le_unif_nat {a : Shp (S := S) .nat} (h : (show Nat from a) ≤ n) :
    Computational.Proofs.WordRAM.Compile.NatRange.Shp.Le .nat a (Computational.Proofs.WordRAM.Compile.NatRangeUnif.Shp.unif cap B n .nat) := h

theorem le_unif_unit {a : Shp (S := S) .unit} : Computational.Proofs.WordRAM.Compile.NatRange.Shp.Le .unit a (Computational.Proofs.WordRAM.Compile.NatRangeUnif.Shp.unif cap B n .unit) := trivial

theorem le_unif_bool {a : Shp (S := S) .bool} : Computational.Proofs.WordRAM.Compile.NatRange.Shp.Le .bool a (Computational.Proofs.WordRAM.Compile.NatRangeUnif.Shp.unif cap B n .bool) := trivial

theorem le_unif_opt {t : Ty S} {a : Shp (.opt t)} (h : Computational.Proofs.WordRAM.Compile.NatRange.Shp.Le t a (Computational.Proofs.WordRAM.Compile.NatRangeUnif.Shp.unif cap B n t)) :
    Computational.Proofs.WordRAM.Compile.NatRange.Shp.Le (.opt t) a (Computational.Proofs.WordRAM.Compile.NatRangeUnif.Shp.unif cap B n (.opt t)) := h

theorem le_unif_tbl {t : Ty S} {a : Shp (.tbl t)} (h : Computational.Proofs.WordRAM.Compile.NatRange.Shp.Le t a (Computational.Proofs.WordRAM.Compile.NatRangeUnif.Shp.unif cap B n t)) :
    Computational.Proofs.WordRAM.Compile.NatRange.Shp.Le (.tbl t) a (Computational.Proofs.WordRAM.Compile.NatRangeUnif.Shp.unif cap B n (.tbl t)) := h

theorem le_unif_prod {t u : Ty S} {a : Shp (.prod t u)}
    (h1 : Computational.Proofs.WordRAM.Compile.NatRange.Shp.Le t (show Shp t × Shp u from a).1 (Computational.Proofs.WordRAM.Compile.NatRangeUnif.Shp.unif cap B n t))
    (h2 : Computational.Proofs.WordRAM.Compile.NatRange.Shp.Le u (show Shp t × Shp u from a).2 (Computational.Proofs.WordRAM.Compile.NatRangeUnif.Shp.unif cap B n u)) :
    Computational.Proofs.WordRAM.Compile.NatRange.Shp.Le (.prod t u) a (Computational.Proofs.WordRAM.Compile.NatRangeUnif.Shp.unif cap B n (.prod t u)) := ⟨h1, h2⟩

theorem le_unif_sum {t u : Ty S} {a : Shp (.sum t u)}
    (h1 : Computational.Proofs.WordRAM.Compile.NatRange.Shp.Le t (show Shp t × Shp u from a).1 (Computational.Proofs.WordRAM.Compile.NatRangeUnif.Shp.unif cap B n t))
    (h2 : Computational.Proofs.WordRAM.Compile.NatRange.Shp.Le u (show Shp t × Shp u from a).2 (Computational.Proofs.WordRAM.Compile.NatRangeUnif.Shp.unif cap B n u)) :
    Computational.Proofs.WordRAM.Compile.NatRange.Shp.Le (.sum t u) a (Computational.Proofs.WordRAM.Compile.NatRangeUnif.Shp.unif cap B n (.sum t u)) := ⟨h1, h2⟩

theorem le_unif_list {t : Ty S} {a : Shp (.list t)}
    (h1 : (show Nat × Shp t from a).1 ≤ n)
    (h2 : Computational.Proofs.WordRAM.Compile.NatRange.Shp.Le t (show Nat × Shp t from a).2 (Computational.Proofs.WordRAM.Compile.NatRangeUnif.Shp.unif cap B n t)) :
    Computational.Proofs.WordRAM.Compile.NatRange.Shp.Le (.list t) a (Computational.Proofs.WordRAM.Compile.NatRangeUnif.Shp.unif cap B n (.list t)) := ⟨h1, h2⟩

theorem caps_via_unif (w : Nat) {Bm Nm : Nat} (hCM : ∀ t : Ty S, Caps w t (Computational.Proofs.WordRAM.Compile.NatRangeUnif.Shp.unif cap Bm Nm t))
    (t : Ty S) (s : Shp t) (h : Computational.Proofs.WordRAM.Compile.NatRange.Shp.Le t s (Computational.Proofs.WordRAM.Compile.NatRangeUnif.Shp.unif cap Bm Nm t)) : Caps w t s :=
  caps_of_le w t s _ h (hCM t)

/-- `caps_via_unif` for a bounded uniform-cap hypothesis (`caps_unif_le`): the type must also
satisfy the width bound `hK`. -/
theorem caps_via_unifW (w : Nat) {Bm Nm : Nat} {bw : S.Base → Nat} {K : Nat}
    (hCM : ∀ t : Ty S, Computational.Proofs.WordRAM.Compile.NatRangeUnif.Ty.maxW bw t ≤ K → Caps w t (Computational.Proofs.WordRAM.Compile.NatRangeUnif.Shp.unif cap Bm Nm t))
    (t : Ty S) (s : Shp t) (hK : Computational.Proofs.WordRAM.Compile.NatRangeUnif.Ty.maxW bw t ≤ K) (h : Computational.Proofs.WordRAM.Compile.NatRange.Shp.Le t s (Computational.Proofs.WordRAM.Compile.NatRangeUnif.Shp.unif cap Bm Nm t)) :
    Caps w t s :=
  caps_of_le w t s _ h (hCM t hK)

theorem unif_mono' (hm : ∀ b B B', B ≤ B' → cap b B ≤ cap b B') {B B' n n' : Nat} (t : Ty S)
    (hB : B ≤ B') (hn : n ≤ n') : Computational.Proofs.WordRAM.Compile.NatRange.Shp.Le t (Computational.Proofs.WordRAM.Compile.NatRangeUnif.Shp.unif cap B n t) (Computational.Proofs.WordRAM.Compile.NatRangeUnif.Shp.unif cap B' n' t) :=
  unif_mono cap hm hB hn t

theorem ofB_le_unif' (hm : ∀ b B B', B ≤ B' → cap b B ≤ cap b B') {B' B n : Nat} (t : Ty S)
    (ht : Computational.Proofs.WordRAM.Compile.NatRangeUnif.Ty.natFree t = true) (hB : B' ≤ B) (hn : B' ≤ n) :
    Computational.Proofs.WordRAM.Compile.NatRange.Shp.Le t (NatRangeHooks.ofB cap B' t) (Computational.Proofs.WordRAM.Compile.NatRangeUnif.Shp.unif cap B n t) :=
  ofB_le_unif cap hm hB hn t ht

theorem cap_le (hm : ∀ b B B', B ≤ B' → cap b B ≤ cap b B') {b : S.Base} {B B' : Nat}
    (h : B ≤ B') : cap b B ≤ cap b B' := hm b B B' h

namespace NatrUnif

open Lean Meta Elab Tactic

/-- Configuration of one `unif_close` run. -/
structure Cfg where
  cap : Expr
  hm : Expr
  hCM : Expr
  /-- `hCM` has the bounded form `∀ t, Ty.maxW bw t ≤ K → Caps ..` (`caps_via_unifW`). -/
  hCMW : Bool := false
  Bm : Expr
  Nm : Expr
  hL : Expr
  simpIds : Array Ident
  /-- Local context (free variables, in order) the caches below are valid in. -/
  fvars : Array FVarId := #[]
  /-- Closed leaf goals of this run: goal type ↦ proof (reused only for syntactically equal types
  in the local context `fvars`). -/
  leafCache : IO.Ref (Std.HashMap Expr Expr)
  /-- `omegaLe a c` results of this run, keyed by `(a, c)` (proofs only over `fvars`). -/
  leCache : IO.Ref (Std.HashMap (Expr × Nat) (Option Expr))

/-- Shape combinators whose projections `normGoal` unfolds one step. -/
@[expose] meta def shapeHeads : List Name :=
  [``Computational.Proofs.WordRAM.Compile.NatRange.Shp.max,
   ``Computational.Proofs.WordRAM.Compile.NatRange.Shp.zero,
   ``Computational.Proofs.WordRAM.Compile.NatRangeUnif.Shp.unif,
   ``Computational.Proofs.WordRAM.Compile.NatRangeHooks.ofB]

/-- Field `i` of a fully applied structure constructor application `x`. -/
@[expose] meta def fieldOfCtor? (x : Expr) (i : Nat) : MetaM (Option Expr) := do
  let .const c _ := x.getAppFn | return none
  let some (.ctorInfo ci) := (← getEnv).find? c | return none
  let args := x.getAppArgs
  if args.size == ci.numParams + ci.numFields && i < ci.numFields then
    return some args[ci.numParams + i]!
  return none

/-- Beta/projection-normalise the explicit arguments of a goal. -/
@[expose] meta def normGoal (g : MVarId) : MetaM MVarId := do
  let ty ← instantiateMVars (← g.getType)
  let ty' ← Meta.transform ty (post := fun e => do
    -- `have x := v; b` (left by `natr_unfold` around record projections): substitute
    if let .letE _ _ v b _ := e then return .visit (b.instantiate1 v)
    -- environment lookups `(AEnv.cons ..).get v` left inside leaves: one unfolding step
    if e.isAppOf ``Computational.Proofs.WordRAM.Compile.NatRange.AEnv.get then
      if let some e1 ← unfoldDefinition? e then
        let e2 ← whnfCore e1
        if e2 != e then return .visit e2
    if let .proj sn i s := e then
      -- raw projection of a non-`Prod` record (e.g. `Setup`): fold back to its projection
      -- function, so `omega` sees the same atom as in the hypotheses
      if sn != ``Prod then
        if let some f := (getStructureFields (← getEnv) sn)[i]? then
          let e' ← mkProjection s f
          if e' != e then return .done e'
    if e.isProj || e.isAppOfArity ``Prod.fst 3 || e.isAppOfArity ``Prod.snd 3 then
      let e' ← whnfR e
      if e' != e then return .visit e'
      -- projection of a shape combinator: unfold the combinator to its constructor form and
      -- take the field. This is not `whnfD` of the projection, which would carry on into the
      -- field and turn `x + 32768` into `Nat.succ (Nat.add x 32767)`. The kernel then has to
      -- check proofs about that form by unfolding `Nat.add` 32767 times, which overflows its
      -- recursion limit.
      let x := if e.isProj then e.projExpr! else e.appArg!
      if shapeHeads.any (x.isAppOf ·) then
        let i := if e.isProj then e.projIdx! else if e.isAppOfArity ``Prod.fst 3 then 0 else 1
        if let some f ← fieldOfCtor? (← whnfD x) i then return .visit f
    return .continue)
  if ty' == ty then return g else g.replaceTargetDefEq ty'

/-- Apply constant `c` (explicit args `args`, rest fresh) to `g`, returning new goals. -/
@[expose] meta def applyC (g : MVarId) (c : Name) (args : Array (Option Expr)) : MetaM (List MVarId) := do
  let f ← mkConstWithFreshMVarLevels c
  let e ← mkAppOptM' f args
  g.apply e (cfg := { allowSynthFailures := true })

/-- A natural-number literal (`OfNat.ofNat ℕ n _` or a raw literal) at least `256`. -/
@[expose] meta def bigLit? (e : Expr) : Bool :=
  match e.nat? with
  | some n => n ≥ 256
  | none => match e with
    | .lit (.natVal n) => n ≥ 256
    | _ => false

/-- A subterm `x + n` or `x * n` of type `ℕ` with `x` a local variable and `n` a big literal (the
walk's levels `B + o`, `j * d`). -/
@[expose] meta def isBigOffset (s : Expr) : Bool :=
  (s.isAppOfArity ``HAdd.hAdd 6 || s.isAppOfArity ``HMul.hMul 6) &&
    (s.getArg! 0).isConstOf ``Nat && (s.getArg! 4).isFVar && bigLit? (s.getArg! 5)

/-- All big-offset subterms of `e` (distinct), visiting every shared subterm once. -/
@[expose] meta partial def bigOffsets (e : Expr) : MetaM (Array Expr) := do
  let rec go (e : Expr) : StateRefT (Std.HashSet Expr × Array Expr) MetaM Unit := do
    if (← get).1.contains e then return
    modify fun (v, r) => (v.insert e, r)
    if isBigOffset e then
      modify fun (v, r) => (v, r.push e)
      return
    match e with
    | .app f a => go f; go a
    | .lam _ t b _ | .forallE _ t b _ => go t; go b
    | .letE _ t v b _ => go t; go v; go b
    | .mdata _ b => go b
    | .proj _ _ b => go b
    | _ => return
  let (_, (_, r)) ← (go e).run ({}, #[])
  return r

/-- Replace every level `x + n` / `x * n` (`x` a local, `n` a literal `≥ 256`) in the target by a
fresh variable `v` with hypothesis `x + n = v`, in one syntactic pass. The kernel then never meets
`x + n` inside shapes, where a definitional unfolding of `Nat.add x n` takes `n` nested steps and
overflows its recursion limit; `omega` uses the hypotheses. (Not `generalize`: its `kabstract`
runs a defeq test against every `_ + _` of a large goal.) -/
@[expose] meta def abstractBig (g : MVarId) : MetaM MVarId := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  -- a goal with metavariables (e.g. `e ≤ ?B`) is left alone: their assignments could not mention
  -- the fresh variables
  if ty.hasExprMVar then return g
  let ss ← bigOffsets ty
  if ss.isEmpty then return g
  let decls ← ss.mapM fun _ => return ((← mkFreshUserName `lv), (fun _ => pure (mkConst ``Nat) :
    Array Expr → MetaM Expr))
  let tNew ← withLocalDeclsD decls fun xs => do
    let m : Std.HashMap Expr Expr := (ss.zip xs).foldl (fun m (s, x) => m.insert s x) {}
    let body := ty.replace fun e => m.get? e
    let hdecls ← (ss.zip xs).mapM fun (s, x) => return ((← mkFreshUserName `hlv),
      (fun _ => mkEq s x : Array Expr → MetaM Expr))
    withLocalDeclsD hdecls fun hs => mkForallFVars (xs ++ hs) body
  let gNew ← mkFreshExprSyntheticOpaqueMVar tNew (← g.getTag)
  g.assign (mkAppN gNew (ss ++ (← ss.mapM mkEqRefl)))
  let (_, g') ← gNew.mvarId!.introN (2 * ss.size)
  return g'

/-- Products `a * X` of type `ℕ` with neither factor a literal (loop-index levels `B + j * d` and
loop-exit levels `B + m * d`, with a symbolic step `d`), visiting every shared subterm once. -/
@[expose] meta partial def idxProducts (e : Expr) : MetaM (Array (Expr × Expr)) := do
  let rec go (e : Expr) : StateRefT (Std.HashSet Expr × Array (Expr × Expr)) MetaM Unit := do
    if (← get).1.contains e then return
    modify fun (v, r) => (v.insert e, r)
    if e.isAppOfArity ``HMul.hMul 6 && (e.getArg! 0).isConstOf ``Nat && (e.getArg! 4).nat?.isNone &&
        !(e.getArg! 4).hasLooseBVars && !(e.getArg! 4).isAppOf ``HMul.hMul &&
        (e.getArg! 5).nat?.isNone then
      modify fun (v, r) => (v, r.push (e.getArg! 4, e.getArg! 5))
    match e with
    | .app f a => go f; go a
    | .mdata _ b => go b
    | _ => return
  let (_, (_, r)) ← (go e).run ({}, #[])
  return r

/-- `omega` proves `a ≤ c` in the context of the current goal. -/
@[expose] meta def omegaLe (a c : Expr) : TacticM (Option Expr) := do
  let hm ← mkFreshExprMVar (← mkAppM ``LE.le #[a, c])
  try
    let gs ← Tactic.run hm.mvarId! (Tactic.withoutRecover (evalTactic (← `(tactic| omega))))
    if gs.isEmpty then return some (← instantiateMVars hm) else return none
  catch _ => return none

/-- Whether `e` mentions only free variables of `fvs`. -/
@[expose] meta def fvarsWithin (fvs : Array FVarId) (e : Expr) : Bool :=
  !e.hasAnyFVar (fun f => !fvs.contains f)

/-- `omegaLe a c`, memoized per run for proofs over the run's local context. -/
@[expose] meta def omegaLeC (cfg : Cfg) (a : Expr) (c : Nat) : TacticM (Option Expr) := do
  let lfv := (← getLCtx).getFVarIds
  let sameCtx := lfv == cfg.fvars
  if sameCtx then
    if let some r := (← cfg.leCache.get).get? (a, c) then return r
  let r ← omegaLe a (mkNatLit c)
  if sameCtx && (r.all (fvarsWithin cfg.fvars ·)) then
    cfg.leCache.modify (·.insert (a, c) r)
  return r

/-- For every product `a * X` in the target (see `idxProducts`):
* if `a = a' + k` with `k` a literal, add `(a' + k) * X = a' * X + k * X` (relates the level of
  loop iteration `j + 1` to that of iteration `j`) and treat `a' * X` below as well;
* find a bound `c ∈ {1, 512, 65536}` (the least that works; at most three `omega` calls, one when
  `a` is unbounded) with `a ≤ c` provable by `omega`, and add `a * X ≤ c * X`.
`omega` treats `a * X` as an atom, so this makes loop-index levels `B + j * d` (with `j` below a
loop bound) and loop-exit levels linear. -/
@[expose] meta def boundIdxProducts (cfg : Cfg) (g : MVarId) : TacticM MVarId := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  if ty.hasExprMVar then return g
  let ps ← idxProducts ty
  let mut g := g
  let mut todo : Array (Expr × Expr) := #[]
  for (a, x) in ps do
    if a.isAppOfArity ``HAdd.hAdd 6 && (a.getArg! 5).nat?.isSome then
      let pf ← mkAppM ``Nat.add_mul #[a.getArg! 4, a.getArg! 5, x]
      let (_, g') ← (← g.assert (← mkFreshUserName `hIdxS) (← inferType pf) pf).intro1P
      g := g'
      todo := todo.push (a.getArg! 4, x)
    todo := todo.push (a, x)
  for (a, x) in todo do
    let r ← g.withContext do
      let some h ← omegaLeC cfg a 65536 | return none
      let mut best := h
      for c in [512, 1] do
        match ← omegaLeC cfg a c with
        | some h' => best := h'
        | none => break
      return some (← mkAppM ``Nat.mul_le_mul_right #[x, best])
    if let some pf := r then
      let (_, g') ← g.withContext do
        (← g.assert (← mkFreshUserName `hIdx) (← inferType pf) pf).intro1P
      g := g'
  return g

@[expose] meta def runLeaf (cfg : Cfg) (g : MVarId) : TacticM Unit := do
  if ← g.isAssigned then return
  -- `e ≤ ?B` with `?B` still open (a bound chosen by a later goal): take `?B := e`
  let ty ← instantiateMVars (← g.getType)
  if ty.isAppOfArity ``LE.le 4 && (ty.getArg! 3).getAppFn.isMVar then
    if (← observing? (g.apply (← mkConstWithFreshMVarLevels ``Nat.le_refl))).isSome then return
  -- a leaf already closed in this run (same type, same local context): reuse its proof
  let lfv := (← g.getDecl).lctx.getFVarIds
  let key? := if !ty.hasMVar && lfv == cfg.fvars then some ty else none
  if let some k := key? then
    if let some pf := (← cfg.leafCache.get).get? k then
      g.assign pf
      return
  let g0 := g
  let g ← abstractBig g
  let g ← boundIdxProducts cfg g
  let ids : Array Ident := cfg.simpIds ++ #[mkIdent ``MainSecurity.Fits, mkIdent ``PNat.val_ofNat,
    mkIdent ``List.length_nil, mkIdent ``List.length_cons, mkIdent ``Nat.add_zero,
    mkIdent ``Nat.zero_add]
  let ids : Array (TSyntax ``Parser.Tactic.simpLemma) ← ids.mapM fun i => `(Parser.Tactic.simpLemma| $i:ident)
  -- `dsimp` first: its definitional rewrites are checked by the kernel lazily, while a
  -- `simp` proof over large literal offsets (`Bk + 126976`) can make the kernel unfold `Nat.add`
  -- unarily and overflow its recursion limit. (No goal-only `dsimp` attempt before `at *`: a
  -- failing one is not cheap, and over many leaves it exhausted `ShcrKResume`'s heartbeats.)
  let tac ← `(tactic| first
    | omega
    | (dsimp only [$ids,*] at * <;> omega)
    | ((try dsimp only [$ids,*] at *) <;> simp only [$ids,*] at * <;> omega))
  let gs ← try Term.withoutErrToSorry (Tactic.run g (Tactic.withoutRecover (evalTactic tac))) catch e =>
    throwError "unif_close: leaf failed:{indentD (MessageData.ofGoal g)}\n{e.toMessageData}"
  unless gs.isEmpty do
    throwError "unif_close: leaf tactic left goals:{indentD (MessageData.joinSep (gs.map (m!"{·}")) "\n")}"
  if let some k := key? then
    let pf ← instantiateMVars (mkMVar g0)
    if !pf.hasMVar then cfg.leafCache.modify (·.insert k pf)

/-- The syntax-directed walk. -/
@[expose] meta partial def walk (cfg : Cfg) (g : MVarId) : TacticM Unit := do
  if ← g.isAssigned then return
  let g ← normGoal g
  let ty ← whnfR (← instantiateMVars (← g.getType))
  let fn := ty.getAppFn
  let args := ty.getAppArgs
  match fn.constName? with
  | some ``And =>
    let gs ← g.apply (mkConst ``And.intro)
    gs.forM (walk cfg)
  | some ``True => g.assign (mkConst ``True.intro)
  | some ``Caps =>
    -- Caps {S} w t s
    if cfg.hCMW then
      let gs ← applyC g ``caps_via_unifW
        #[none, some cfg.cap, some args[1]!, none, none, none, none, some cfg.hCM, some args[2]!,
          some args[3]!]
      -- the width bound `Ty.maxW bw t ≤ K` of a concrete type is closed by evaluation
      for g' in gs do
        let ty' ← instantiateMVars (← g'.getType)
        if ty'.isAppOfArity ``LE.le 4 && (ty'.getArg! 2).isAppOf ``Computational.Proofs.WordRAM.Compile.NatRangeUnif.Ty.maxW then
          let r ← try Term.withoutErrToSorry (Tactic.run g' (Tactic.withoutRecover
              (evalTactic (← `(tactic| decide))))) catch e =>
            throwError "unif_close: width bound of a `Caps` type failed:{indentD (MessageData.ofGoal g')}\n{e.toMessageData}"
          unless r.isEmpty do throwError "unif_close: width bound left goals"
        else walk cfg g'
    else
    let gs ← applyC g ``caps_via_unif
      #[none, some cfg.cap, some args[1]!, none, none, some cfg.hCM, some args[2]!, some args[3]!]
    gs.forM (walk cfg)
  | some ``Computational.Proofs.WordRAM.Compile.NatRange.Shp.Le => walkLe cfg g args
  | some ``MainSecurity.Fits =>
    let e := args[1]!
    -- opFitsK * w * (k + 1)
    if e.isAppOfArity ``HMul.hMul 6 && (e.getArg! 4).isAppOfArity ``HMul.hMul 6 &&
        ((e.getArg! 4).getArg! 4).isConstOf ``Computational.Proofs.WordRAM.Compile.Interface.opFitsK then
      let gs ← g.apply cfg.hL
      gs.forM (runLeaf cfg)
    else runLeaf cfg g
  | _ => runLeaf cfg g
where
  walkLe (cfg : Cfg) (g : MVarId) (args : Array Expr) : TacticM Unit := do
    -- Shp.Le {S} t s u
    let t := args[1]!
    let s ← instantiateMVars args[2]!
    let sF := s.getAppFn.constName?
    if sF == some ``Computational.Proofs.WordRAM.Compile.NatRange.Shp.max then
      let gs ← g.apply (← mkConstWithFreshMVarLevels ``Computational.Proofs.WordRAM.Compile.NatRangeUnif.max_le)
      gs.forM (walk cfg)
    else if sF == some ``Computational.Proofs.WordRAM.Compile.NatRange.Shp.zero then
      let gs ← g.apply (← mkConstWithFreshMVarLevels ``zero_le_unif)
      gs.forM (runLeaf cfg)
    else if sF == some ``Computational.Proofs.WordRAM.Compile.NatRangeUnif.Shp.unif then
      -- pass the source's `B n` explicitly: for base-free `t` they are not determined by unification
      let sa := s.getAppArgs
      let u ← instantiateMVars args[3]!
      let gs ← if u.isAppOfArity ``Computational.Proofs.WordRAM.Compile.NatRangeUnif.Shp.unif 5 then
          let ua := u.getAppArgs
          applyC g ``unif_mono' #[none, some cfg.cap, some cfg.hm, some sa[2]!, some ua[2]!, some sa[3]!,
            some ua[3]!]
        else applyC g ``unif_mono' #[none, some cfg.cap, some cfg.hm]
      gs.forM (runLeaf cfg)
    else if sF == some ``Computational.Proofs.WordRAM.Compile.NatRangeHooks.ofB then
      let r ← observing? do
        let gs ← applyC g ``ofB_le_unif' #[none, some cfg.cap, some cfg.hm]
        -- first goal: natFree t = true, by rfl
        match gs with
        | gNF :: rest =>
          gNF.refl
          pure rest
        | [] => pure []
      match r with
      | some rest => rest.forM (runLeaf cfg)
      | none => walkTy cfg g t
    else walkTy cfg g t
  walkTy (cfg : Cfg) (g : MVarId) (t : Expr) : TacticM Unit := do
    let t' ← whnfD t
    let c := t'.getAppFn.constName?
    let lem := match c with
      | some ``ReductionDsl.Ty.base => some ``le_unif_base
      | some ``ReductionDsl.Ty.nat => some ``le_unif_nat
      | some ``ReductionDsl.Ty.unit => some ``le_unif_unit
      | some ``ReductionDsl.Ty.bool => some ``le_unif_bool
      | some ``ReductionDsl.Ty.opt => some ``le_unif_opt
      | some ``ReductionDsl.Ty.tbl => some ``le_unif_tbl
      | some ``ReductionDsl.Ty.prod => some ``le_unif_prod
      | some ``ReductionDsl.Ty.sum => some ``le_unif_sum
      | some ``ReductionDsl.Ty.list => some ``le_unif_list
      | _ => none
    match lem with
    | none => runLeaf cfg g
    | some l =>
      let gs ← applyC g l #[none, some cfg.cap]
      for g' in gs do
        if ← g'.isAssigned then continue
        let g' ← normGoal g'
        let ty ← whnfR (← instantiateMVars (← g'.getType))
        if ty.isAppOf ``Computational.Proofs.WordRAM.Compile.NatRange.Shp.Le then walk cfg g'
        else
          -- base blob leaf `a.2 ≤ cap b B`: try monotonicity of `cap` first
          let r ← observing? do
            let gs ← applyC g' ``cap_le #[none, some cfg.cap, some cfg.hm]
            pure gs
          match r with
          | some gs => gs.forM (runLeaf cfg)
          | none => runLeaf cfg g'

/-- `unif_close cap hm hCM Bm Nm hL [ids]`: leaves go to `omega`, after `simp only [ids, ..] at *`
if needed. -/
syntax "unif_close " term:max term:max term:max term:max term:max term:max " [" ident,* "]" : tactic
elab_rules : tactic
  | `(tactic| unif_close $cap $hm $hCM $Bm $Nm $hL [$ids,*]) => do
    let cfg0 : Cfg := {
      cap := ← elabTerm cap none, hm := ← elabTerm hm none, hCM := ← elabTerm hCM none,
      Bm := ← elabTerm Bm none, Nm := ← elabTerm Nm none, hL := ← elabTerm hL none, simpIds := ids.getElems,
      leafCache := ← IO.mkRef {}, leCache := ← IO.mkRef {} }
    -- bounded `hCM : ∀ t, Ty.maxW bw t ≤ K → Caps ..`?
    let hCMW ← forallTelescopeReducing (← inferType cfg0.hCM) fun xs _ => pure (decide (xs.size ≥ 2))
    let cfg0 := { cfg0 with hCMW }
    for g in ← getUnsolvedGoals do
      let g ← abstractBig g
      -- fresh caches per goal, valid in its local context
      let fvs := (← g.getDecl).lctx.getFVarIds
      let lc ← IO.mkRef {}
      let ec ← IO.mkRef {}
      let cfg : Cfg := { cfg0 with fvars := fvs, leafCache := lc, leCache := ec }
      walk cfg g
    setGoals []

end NatrUnif

end Computational.Proofs.WordRAM.Compile.NatRangeUnifTac
