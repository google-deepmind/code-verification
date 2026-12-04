/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
-- proof-setup: allow-public-import (the tactic emits `sok_bind`/`sok_ite`/... at the use site)
public import Computational.Proofs.WordRAM.Compile.NatRangeCut
-- proof-setup: allow-public-import (the tactic emits `Shp.unif` at the use site)
public import Computational.Proofs.WordRAM.Compile.NatRangeUnif

/-!
# `sok_walk`: cutting an `SOK` goal at every `bind` (`NatRangeCutTac`)

Untrusted proof automation. `sok_walk H hH cap B N e using leaf ; cond ; caps` walks the program
of an `SOK ε c U` goal by its head constructor:

* `.bind c k`: cut with `sok_bind` at the uniform shape `Shp.unif cap (B + o) (N + o) _`, where
  `o = (cuts c + 1) · e` (`cuts` counts the cuts the walk makes inside `c`, so its internal levels
  stay below `B + o`); walk `c` at levels `(B, N)`, discharge the `Caps` side goal with `caps`, and
  walk `k` at `(B + o, N + o)`. The step `e` is a numeral (levels kept
  as `x + numeral`) or an identifier `E` (levels `x + E * numeral`, with no large literal);
* `.ite`, `.caseOpt`, `.caseSum`: split with `sok_ite` / `sok_caseOpt` / `sok_caseSum`, closing the
  scrutinee obligation with `cond` and walking every branch at the same levels;
* `.findM`, `.anyM`: split with `sok_findM` / `sok_anyM`, widening the element shape to
  `Shp.unif cap (B + e) (N + e) _` (`sok_cons_le`; one step above the environment, so elements computed
  by operators from the environment fit), closing the list, widening and output obligations with
  `cond` and the fuel bound with `caps`, and walking the body at `(B + e, N + e)` (counted as one cut);
* `.mapM`: split with `sok_mapM`, widening the element shape to `Shp.unif cap B N _`, closing the
  list, widening and output obligations with `cond` and the fuel bound with `caps`, and walking the
  body at `(B, N)` (outputs at `B + (cuts f + 1) · e`, like a cut);
* `.iter`, `.foldM`: split with `sok_iter` / `sok_foldM` at the invariant family
  `j ↦ Shp.unif cap (B + j · d) (N + j · d) _` with `d = (cuts body + 1) · e`, closing the fuel
  bound and `Caps` with `caps`, the initial, output (which needs the loop count `≤ loopMax`) and
  element-widening obligations with `cond`, and walking the body at `(B + j · d, N + j · d)`;
* `.ret x`, only in `let_split` walks (`sok_split … let_split`): if `x` (after stepping through
  `exprRename` / `mapExpr`) is `letE e b`, cut with `sok_retLetE` at `Shp.unif cap (B + o) (N + o) _`
  with `o = (letCuts e + 1) · e`, walking `ret e` at `(B, N)` and `ret b` at `(B + o, N + o)`; if it
  is an `ite` or `pair` containing such a cut, split with `sok_retIte` (condition by `cond`) /
  `sok_retPair` and walk both sides at `(B, N)`. The default walk treats `ret` as a leaf;
* anything else: run `leaf`.

Programs headed by `compRename` / `mapComp` are first unfolded one structural step (`normComp`), so
the walk sees through renamings and interface lifts.

The intermediate shapes are uniform, so every leaf sees a small environment. The walk dispatches
on the head constructor (after `normComp`) only, never by trial, so its cost is the program size
times its nesting depth.
Generic: nothing here depends on a particular reduction.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.NatRangeCutTac

open Lean Meta Elab Tactic

section
open _root_.ReductionDsl (Sig Ty Ops Expr Comp Iface)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv envSat_cons Sat Shp aExpr aExpr_sound OpHooks)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (SOK)
variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {w : Nat}
  {enc : (b : S.Base) → S.den b → List Bool} {A : Computational.Proofs.WordRAM.Compile.Interface.AnsPred I}

/-- **Let cut** (used by `let_split` walks): `ret (letE e b)` from `ret e` at a chosen shape `U₁`
and `ret b` under `U₁`. No `Caps` side goal: `letE` adds no intermediate value fit. -/
theorem sok_retLetE {Γ : List (Ty S)} {a t : Ty S} {ε : AEnv Γ} {e : Expr O Γ a}
    {b : Expr O (a :: Γ) t} {U : Shp t} (U₁ : Shp a)
    (he : SOK w enc A ε (.ret e : Comp O I Γ a) U₁)
    (hb : SOK w enc A (.cons U₁ ε) (.ret b : Comp O I (a :: Γ) t) U) :
    SOK w enc A ε (.ret (.letE e b) : Comp O I Γ t) U := fun ρ hρ => by
  obtain ⟨fe, se⟩ := he ρ hρ
  have hv : Sat enc a U₁ (e.eval ρ) :=
    se _ (by simp [Computational.Proofs.WordRAM.Compile.Interface.wireEval,
      Computational.Proofs.WordRAM.Compile.Interface.gsupp])
  obtain ⟨fb, sb⟩ := hb _ (envSat_cons enc hv hρ)
  exact ⟨⟨fe, fb⟩, fun y hy => sb y (by
    simpa [Computational.Proofs.WordRAM.Compile.Interface.wireEval, Expr.eval] using hy)⟩

/-- **Expression `ite` split** (used by `let_split` walks): both branches at the output shape,
the condition by `aExpr` (unconditional, as in `aExpr` itself). -/
theorem sok_retIte (H : OpHooks O) (hH : H.Sound enc) {Γ : List (Ty S)} {t : Ty S} {ε : AEnv Γ}
    {c : Expr O Γ .bool} {a b : Expr O Γ t} {U : Shp t} (hc : (aExpr w H ε c).2)
    (ha : SOK w enc A ε (.ret a : Comp O I Γ t) U) (hb : SOK w enc A ε (.ret b : Comp O I Γ t) U) :
    SOK w enc A ε (.ret (.ite c a b) : Comp O I Γ t) U := fun ρ hρ => by
  obtain ⟨fc, _⟩ := aExpr_sound w enc H hH c ε ρ hρ hc
  obtain ⟨fa, sa⟩ := ha ρ hρ
  obtain ⟨fb, sb⟩ := hb ρ hρ
  have va : Sat enc t U (a.eval ρ) :=
    sa _ (by simp [Computational.Proofs.WordRAM.Compile.Interface.wireEval,
      Computational.Proofs.WordRAM.Compile.Interface.gsupp])
  have vb : Sat enc t U (b.eval ρ) :=
    sb _ (by simp [Computational.Proofs.WordRAM.Compile.Interface.wireEval,
      Computational.Proofs.WordRAM.Compile.Interface.gsupp])
  refine ⟨⟨fc, ?_⟩, fun y hy => ?_⟩
  · split
    · exact fa
    · exact fb
  · simp only [Computational.Proofs.WordRAM.Compile.Interface.wireEval,
      Computational.Proofs.WordRAM.Compile.Interface.gsupp, Expr.eval] at hy
    simp at hy
    subst hy
    split
    · exact va
    · exact vb

/-- **Pair split** (used by `let_split` walks): each component at its half of the output shape. -/
theorem sok_retPair {Γ : List (Ty S)} {t u : Ty S} {ε : AEnv Γ}
    {a : Expr O Γ t} {b : Expr O Γ u} {U : Shp (.prod t u)}
    (ha : SOK w enc A ε (.ret a : Comp O I Γ t) U.1) (hb : SOK w enc A ε (.ret b : Comp O I Γ u) U.2) :
    SOK w enc A ε (.ret (.pair a b) : Comp O I Γ (.prod t u)) U := fun ρ hρ => by
  obtain ⟨fa, sa⟩ := ha ρ hρ
  obtain ⟨fb, sb⟩ := hb ρ hρ
  have va : Sat enc t U.1 (a.eval ρ) :=
    sa _ (by simp [Computational.Proofs.WordRAM.Compile.Interface.wireEval,
      Computational.Proofs.WordRAM.Compile.Interface.gsupp])
  have vb : Sat enc u U.2 (b.eval ρ) :=
    sb _ (by simp [Computational.Proofs.WordRAM.Compile.Interface.wireEval,
      Computational.Proofs.WordRAM.Compile.Interface.gsupp])
  refine ⟨⟨fa, fb⟩, fun y hy => ?_⟩
  simp only [Computational.Proofs.WordRAM.Compile.Interface.wireEval,
      Computational.Proofs.WordRAM.Compile.Interface.gsupp, Expr.eval] at hy
  simp at hy
  subst hy
  exact ⟨va, vb⟩
end

/-- The `c` argument of an `SOK … ε c U` goal (second to last explicit argument). -/
meta def sokComp? (ty : Expr) : Option Expr :=
  let ty := ty.cleanupAnnotations
  if ty.isAppOf ``Computational.Proofs.WordRAM.Compile.NatRangeCut.SOK then
    let n := ty.getAppNumArgs
    if n ≥ 2 then some (ty.getArg! (n - 2)) else none
  else none

/-- Program transformers that the walk computes through (one structural step at a time). -/
meta def transparentHeads : List Name :=
  [``Computational.Proofs.SignalPqxdh.AtomicLift.compRename,
   ``Computational.Proofs.SignalPqxdh.AtomicLift.mapComp]

/-- A head that is a raw structure projection `s.i` (left by `whnf` unfolding a projection
function such as `TagLift.mapQuery`) folded back to the projection function, so rewrite lemmas
stated with the projection function match. -/
meta def foldProjHead (c : Expr) : MetaM Expr := do
  let .proj sn i s := c.getAppFn | return c
  let some f := (getStructureFields (← getEnv) sn)[i]? | return c
  try return mkAppN (← mkProjection s f) c.getAppArgs catch _ => return c

/-- Head-normalize a program: `whnfR`, then step through `transparentHeads` with `whnf`. -/
meta partial def normComp (c : Expr) : MetaM Expr := do
  let c ← whnfR c
  match c.getAppFn.constName? with
  | some n =>
    if transparentHeads.contains n then
      let c' ← whnf c
      if c' == c then return c else normComp c'
    else return c
  | none => foldProjHead c

/-- Whether `e` is (up to at most 8 head-unfolding steps) a `Comp.query`. Bounded on purpose: a
full default `whnf` of a large stepped program can exhaust the heartbeat budget. -/
meta def headIsQuery (e : Expr) : MetaM Bool := do
  let mut e := e
  for _ in [0:8] do
    e ← whnfCore e
    if e.isAppOf ``ReductionDsl.Comp.query then return true
    match ← unfoldDefinition? e with
    | some e' => e := e'
    | none => return false
  return false

/-- One equation-lemma step for a `transparentHeads` application `c` whose program argument is
already a constructor application: the right-hand side and the instantiated equation. -/
meta def eqnStep (n : Name) (c : Expr) : MetaM (Option (Expr × Expr)) := do
  let some eqns ← getEqnsFor? n | return none
  for eqn in eqns do
    let info ← getConstInfo eqn
    let lvls ← info.levelParams.mapM fun _ => mkFreshLevelMVar
    let (xs, _, ty) ← forallMetaTelescopeReducing (info.type.instantiateLevelParams info.levelParams lvls)
    let some (_, lhs, rhs) := ty.eq? | continue
    -- reducible first; the default-transparency fallback matches lemmas whose implicit `Comp`
    -- indices differ only up to unfolding (e.g. an interface `tl*` vs `ai*.toIface`)
    let red ← withReducible (isDefEq lhs c)
    if red || (← isDefEq lhs c) then
      let pf ← instantiateMVars (mkAppN (mkConst eqn lvls) xs)
      if pf.hasExprMVar then continue
      let rhs ← instantiateMVars rhs
      -- a `query` stepped by the fallback (directly or through an interface's `mapQuery`) is
      -- typed at the lemma's interface, whose `Tag` need not be reducibly the program's
      -- (`Sum.inl t` vs `I.Tag`), which breaks the leaf's `simp`; leave such a program to the leaf
      if !red && (← headIsQuery rhs) then continue
      return some (rhs, pf)
  return none

/-- `normComp` with a proof: the normal form `c'` and, when some `transparentHeads` step was
taken, a proof of `c = c'` built from congruence and the heads' equation lemmas (so the kernel
never re-derives the step by unfolding the recursive definition). The remaining steps (`whnfR`,
projection folding) are definitional. -/
meta partial def normPf (heads : List Name) (pfx : Name) (c : Expr) : MetaM (Expr × Option Expr) := do
  let c1 ← whnfR c
  match c1.getAppFn.constName? with
  | some n =>
    unless heads.contains n do return (c1, none)
    let args := c1.getAppArgs
    if args.isEmpty then return (c1, none)
    let f := mkAppN c1.getAppFn args.pop
    let (x', px?) ← normArg args.back!
    let c2 := mkApp f x'
    let p2? ← px?.mapM fun px => mkCongrArg f px
    let some (c3, p3) ← eqnStep n c2 | return (c2, p2?)
    let p23 ← match p2? with
      | some p2 => mkEqTrans p2 p3
      | none => pure p3
    let (c4, p4?) ← normPf heads pfx c3
    match p4? with
    | some p4 => return (c4, some (← mkEqTrans p23 p4))
    | none => return (c4, some p23)
  | none => return (← foldProjHead c1, none)
where
  /-- The program argument of a `transparentHeads` application, normalized to a constructor
  application where possible: `normCompPf`, then (if the head is still not a `Comp` constructor)
  one definitional `whnf` step and again. -/
  normArg (x : Expr) : MetaM (Expr × Option Expr) := do
    let (x', px?) ← normPf heads pfx x
    if isCtor x' then return (x', px?)
    let x'' ← whnf x'
    if x'' == x' || !(isCtor x'' || heads.contains (x''.getAppFn.constName?.getD .anonymous)) then
      return (x', px?)
    let (x3, p3?) ← normPf heads pfx x''
    match px?, p3? with
    | none, none => return (x3, none)
    | some p, none => return (x3, some (← mkExpectedTypeHint p (← mkEq x x3)))
    | none, some q => return (x3, some (← mkExpectedTypeHint q (← mkEq x x3)))
    | some p, some q =>
      return (x3, some (← mkExpectedTypeHint (← mkEqTrans p q) (← mkEq x x3)))
  isCtor (x : Expr) : Bool :=
    match x.getAppFn.constName? with
    | some (.str p _) => p == pfx
    | _ => false

/-- `normPf` for programs (`transparentHeads`, `Comp` constructors). -/
meta def normCompPf (c : Expr) : MetaM (Expr × Option Expr) :=
  normPf transparentHeads ``ReductionDsl.Comp c

/-- Expression transformers that `let_split` walks compute through. -/
meta def exprHeads : List Name :=
  [``Computational.Proofs.SignalPqxdh.AtomicLift.exprRename,
   ``Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr]

/-- Head-normalize an expression through `exprHeads` (definitional, for counting only). -/
meta partial def normExprM (x : Expr) : MetaM Expr := do
  let x ← whnfR x
  match x.getAppFn.constName? with
  | some n =>
    if exprHeads.contains n then
      let x' ← whnf x
      if x' == x then return x else normExprM x'
    else return x
  | none => return x

/-- Number of let cuts a `let_split` walk makes in `ret x`: `letE e b` counts
`letCuts e + 1 + letCuts b` (like `bind`), `ite c a b` and `pair a b` the maximum over `a` and `b`
(both walked at the same levels, like branches), anything else `0`. -/
meta partial def letCuts (x : Expr) : MetaM Nat := do
  let x ← normExprM x
  if x.isAppOfArity ``ReductionDsl.Expr.letE 7 then
    return (← letCuts x.appFn!.appArg!) + 1 + (← letCuts x.appArg!)
  if x.isAppOfArity ``ReductionDsl.Expr.ite 7 || x.isAppOfArity ``ReductionDsl.Expr.pair 7 then
    return Nat.max (← letCuts x.appFn!.appArg!) (← letCuts x.appArg!)
  return 0

/-- Opt-in extra cuts for wide byte operators (`set_option sok_walk.wideCut true in ...`; default
`false`, under which the walk is unchanged). When set, a `ret` leaf (and the payload of an interface
`mapQuery` leaf) whose expression contains a byte `cat`/`cons` operator (`catB`, `bytesCons`,
`pbytesCat`, ...) with result width `w ≥ 8192` counts `⌈w / 8192⌉ - 1` extra cuts (`wideCuts`). The
enclosing cut then reserves the output level `B + (k + 1) · e` that the leaf needs for the operator's
wide result shape. Where the walk splits is unchanged; only the levels it picks change.

Soundness is unaffected: the option only changes the levels the untrusted walk chooses, and every
part it emits is still checked by the kernel. -/
meta register_option sok_walk.wideCut : Bool := {
  defValue := false
  descr := "sok_walk: count extra cuts for byte cat/cons operators of width ≥ 8192 in ret leaves"
}

/-- Width above which a byte operator counts extra cuts under `sok_walk.wideCut`. -/
meta def wideCutWidth : Nat := 8192

/-- Operator tags counted by `wideCuts` (last name component, after stripping `Sum.inl`/`Sum.inr`). -/
meta def wideOpNames : List String := ["cat", "cons", "catB", "bytesCons", "pbytesCat", "pbytesCons"]

/-- The value of a closed `ℕ+` term (by `whnf` of its `PNat.val`), if it reduces to a literal. -/
meta def pnatVal? (w : Expr) : MetaM (Option Nat) := do
  let v ← whnf (mkApp (mkConst ``PNat.val) w)
  if let some n := v.rawNatLit? then return some n
  evalNat v

/-- Whether `ty` (an inferred type) is an application of `ReductionDsl.Expr`. -/
meta def isDslExprTy (ty : Expr) : MetaM Bool := do
  return (← whnfR ty).isAppOf ``ReductionDsl.Expr

/-- The closed `ℕ+` arguments of a (DSL) type, searched through `whnf` up to depth `d` (the byte
width of `embedTy (B w)` sits under a sort constructor). -/
meta partial def pnatWidths (τ : Expr) (d : Nat) : MetaM (Array Nat) := do
  if d == 0 then return #[]
  let τ ← whnf τ
  let mut ws := #[]
  for a in τ.getAppArgs do
    let aty0 ← instantiateMVars (← inferType a)
    let aty ← whnf aty0
    if aty0.isConstOf ``PNat || (← whnfR aty0).isConstOf ``PNat then
      if let some w ← pnatVal? a then ws := ws.push w
    else if let some n := aty.getAppFn.constName? then
      -- descend into data of an inductive (non-structure) type, e.g. a sort `pbytes w`
      if (← isInductive n) && !isStructure (← getEnv) n then
        ws := ws ++ (← pnatWidths a (d - 1))
  return ws

/-- Extra cuts for wide byte operators in an expression: the maximum over its `op` nodes whose tag is
a `wideOpNames` operator and whose result type has a `ℕ+` width `w ≥ wideCutWidth` of
`⌈w / wideCutWidth⌉ - 1`, else `0`. -/
meta partial def wideCuts (x : Expr) : MetaM Nat := do
  let x ← normExprM x
  let args := x.getAppArgs
  let mut k := 0
  let mut children : Array Expr := #[]
  let mut tags : Array Expr := #[]
  for a in args do
    if ← isDslExprTy (← inferType a) then children := children.push a else tags := tags.push a
  if x.isAppOf ``ReductionDsl.Expr.op then
    let isWide := tags.any fun t => Id.run do
      let mut t := t
      while t.isAppOfArity ``Sum.inl 3 || t.isAppOfArity ``Sum.inr 3 do t := t.appArg!
      match t.getAppFn.constName? with
      | some (.str _ s) => return wideOpNames.contains s
      | _ => return false
    if isWide then
      let ty ← whnf (← inferType x)
      if ty.isAppOf ``ReductionDsl.Expr then
        for w in ← pnatWidths ty.appArg! 3 do
          if w ≥ wideCutWidth then
            k := Nat.max k ((w + wideCutWidth - 1) / wideCutWidth - 1)
  for a in children do
    k := Nat.max k (← wideCuts a)
  return k

/-- `letCuts` with the `sok_walk.wideCut` extra cuts: like `letCuts` on `letE`/`ite`/`pair`, and
`wideCuts` on any other expression (walked as one leaf). -/
meta partial def letCutsW (x : Expr) : MetaM Nat := do
  let x ← normExprM x
  if x.isAppOfArity ``ReductionDsl.Expr.letE 7 then
    return (← letCutsW x.appFn!.appArg!) + 1 + (← letCutsW x.appArg!)
  if x.isAppOfArity ``ReductionDsl.Expr.ite 7 || x.isAppOfArity ``ReductionDsl.Expr.pair 7 then
    return Nat.max (← letCutsW x.appFn!.appArg!) (← letCutsW x.appArg!)
  wideCuts x

/-- Normalize the program of an `SOK` goal in place. Returns the new goal and its program. Steps
through `transparentHeads` are justified by an explicit equation (`normCompPf`), the rest is a
definitional change of the target. -/
meta def normSokGoal (g : MVarId) : MetaM (Option (MVarId × Expr)) := g.withContext do
  let ty0 ← instantiateMVars (← g.getType)
  let ty := ty0.cleanupAnnotations.headBeta
  let ty ← if (sokComp? ty).isSome then pure ty else whnfR ty
  let some c0 := sokComp? ty | return none
  let c0 ← instantiateMVars c0
  let (c, pf?) ← normCompPf c0
  if c == c0 then return some (g, c)
  let n := ty.getAppNumArgs
  let ty' := mkAppN ty.getAppFn (ty.getAppArgs.set! (n - 2) c)
  match pf? with
  | none => return some (← g.replaceTargetDefEq ty', c)
  | some pf =>
    let g ← if ty == ty0 then pure g else g.replaceTargetDefEq ty
    let pf ← mkExpectedTypeHint pf (← mkEq c0 c)
    let motive := mkLambda `c .default (← inferType c0)
      (mkAppN ty.getAppFn (ty.getAppArgs.set! (n - 2) (.bvar 0)))
    let heq ← mkCongrArg motive pf
    return some (← g.replaceTargetEq ty' heq, c)

/-- Iteration bound assumed for loops (`iter`, `foldM`): the walk requires the loop count to be
`≤ loopMax` (a side goal for `cond`). -/
meta def loopMax : Nat := 512

/-- Number of cuts the walk makes inside a program (`bind` counts one plus both sides, branches
take the maximum, `findM`/`anyM` add one for their element step, `mapM` adds one for its output cut, and a loop
`iter`/`foldM` with body `b` counts `loopMax · (cuts b + 1)`). The walk gives
a sub-walk with `k` cuts the level budget `(k + 1) · e`. -/
meta partial def cuts (cache : IO.Ref (Std.HashMap Expr Nat)) (c : Expr) (ls : Bool := false) :
    MetaM Nat := do
  if let some k := (← cache.get).get? c then return k
  let c' ← normComp c
  let as := c'.getAppArgs
  let last (i : Nat) : Expr := as[as.size - 1 - i]!
  let k ← match c'.getAppFn.constName? with
    | some ``ReductionDsl.Comp.bind => return (← cuts cache (last 1) ls) + 1 + (← cuts cache (last 0) ls)
    | some ``ReductionDsl.Comp.ite | some ``ReductionDsl.Comp.caseOpt
    | some ``ReductionDsl.Comp.caseSum =>
      return Nat.max (← cuts cache (last 1) ls) (← cuts cache (last 0) ls)
    | some ``ReductionDsl.Comp.findM | some ``ReductionDsl.Comp.anyM =>
      return (← cuts cache (last 0) ls) + 1
    | some ``ReductionDsl.Comp.mapM => return (← cuts cache (last 0) ls) + 1
    | some ``ReductionDsl.Comp.iter | some ``ReductionDsl.Comp.foldM =>
      return loopMax * ((← cuts cache (last 0) ls) + 1)
    | some ``ReductionDsl.Comp.ret =>
      if sok_walk.wideCut.get (← getOptions) then
        if ls then letCutsW (last 0) else wideCuts (last 0)
      else if ls then letCuts (last 0) else pure 0
    | some ``Computational.Proofs.SignalPqxdh.AtomicLift.TagLift.mapQuery =>
      if sok_walk.wideCut.get (← getOptions) then wideCuts (last 0) else pure 0
    | _ => pure 0
  cache.modify (·.insert c k)
  return k

/-- The level `B` raised by `u` steps `e`. For a numeral `e` this is `B + u·e` as one numeral
(folding `(x + m) + n` into `x + (m + n)`). For a symbolic step (an identifier `E`) it is
`B + E * u`, folding `(x + E * m) + E * u` into `x + E * (m + u)`; the levels then contain no large
literal, which the kernel would otherwise unfold through `Nat.add` one unit at a time. -/
meta def lvlAdd (B e : Term) (u : Nat) : MacroM Term := do
  if u == 0 then return B
  match e with
  | `($k:num) =>
    let n := u * k.getNat
    match B with
    | `($x + $m:num) => `($x + $(Syntax.mkNumLit (toString (m.getNat + n))))
    | `($m:num) => return Syntax.mkNumLit (toString (m.getNat + n))
    | _ => `($B + $(Syntax.mkNumLit (toString n)))
  | _ =>
    match B, e with
    | `($x + $f:ident * $m:num), `($g:ident) =>
      if f.getId == g.getId then `($x + $f * $(Syntax.mkNumLit (toString (m.getNat + u))))
      else `($B + $e * $(Syntax.mkNumLit (toString u)))
    | _, _ => `($B + $e * $(Syntax.mkNumLit (toString u)))

/-- `u` steps `e` as a term: a numeral for a numeral `e`, else `e * u`. -/
meta def stepsTerm (e : Term) (u : Nat) : MacroM Term := do
  match e with
  | `($k:num) => return Syntax.mkNumLit (toString (u * k.getNat))
  | _ => `($e * $(Syntax.mkNumLit (toString u)))

/-- Run a tactic sequence on a single goal, requiring it to close the goal. -/
meta def runOn (g : MVarId) (tac : TSyntax `tactic) : TacticM Unit := do
  if ← g.isAssigned then return
  setGoals [g]
  tryCatchRuntimeEx (Term.withoutErrToSorry (withoutRecover (evalTactic tac))) fun ex => do
    let gm ← withOptions (fun o => (o.set `pp.deepTerms.threshold (4 : Nat)).set `pp.deepTerms false) do
      addMessageContext (MessageData.ofGoal g)
    throwError "sok_walk: `{tac}` failed on{indentD gm}\n{ex.toMessageData}"
  let gs ← getUnsolvedGoals
  unless gs.isEmpty do
    throwError "sok_walk: tactic left goals:{indentD (MessageData.joinSep (gs.map (m!"{·}")) "\n")}"

/-- Introduce `∀ j, j < m → P j` with a fresh name for `j`, beta-reduce the target and return the
goal together with an identifier for `j`. -/
meta def introIdx (g : MVarId) : TacticM (MVarId × Ident) := do
  let nm ← mkFreshUserName `sokJ
  let (_, g) ← g.intro nm
  let (_, g) ← g.intro1
  let g ← g.withContext do
    g.replaceTargetDefEq (← Core.betaReduce (← instantiateMVars (← g.getType)))
  return (g, mkIdent nm)

/-- Beta-reduce the target of a goal. -/
meta def betaGoal (g : MVarId) : TacticM MVarId := g.withContext do
  g.replaceTargetDefEq (← Core.betaReduce (← instantiateMVars (← g.getType)))

/-- One step of the walk: split the goal `g` at its head constructor, close side goals, and hand
every sub-walk (levels `B N e`, goal) to `child`. -/
meta def walkWith (H hH cap : Term) (leaf cond caps : TSyntax `tactic)
    (child : Term → Term → Term → MVarId → TacticM Unit)
    (B N e : Term) (g : MVarId) (ls : Bool := false) : TacticM Unit := do
  if ← g.isAssigned then return
  let some (g, c) ← normSokGoal g |
    throwError "sok_walk: not an SOK goal{indentD (MessageData.ofGoal g)}"
  let refineOn (stx : Term) : TacticM (List MVarId) := do
    setGoals [g]
    tryCatchRuntimeEx (evalTactic (← `(tactic| refine $stx))) fun ex =>
      throwError "sok_walk: rule `{stx}` failed:\n{ex.toMessageData}"
    getGoals
  match c.getAppFn.constName? with
  | some ``ReductionDsl.Comp.bind =>
    let off := (← cuts (← IO.mkRef {}) c.getAppArgs.pop.back! ls) + 1
    let B' ← liftMacroM (lvlAdd B e off)
    let N' ← liftMacroM (lvlAdd N e off)
    let gs ← refineOn (← `(Computational.Proofs.WordRAM.Compile.NatRangeCut.sok_bind
      (Computational.Proofs.WordRAM.Compile.NatRangeUnif.Shp.unif $cap $B' $N' _) ?_ ?_ ?_))
    match gs with
    | [gc, gcap, gk] =>
      child B N e gc
      runOn gcap caps
      child B' N' e gk
    | _ => throwError "sok_walk: unexpected goals after sok_bind"
  | some ``ReductionDsl.Comp.ite =>
    let gs ← refineOn (← `(Computational.Proofs.WordRAM.Compile.NatRangeCut.sok_ite $H $hH ?_ ?_ ?_))
    match gs with
    | [gb, gc, gd] =>
      runOn gb cond
      child B N e gc
      child B N e gd
    | _ => throwError "sok_walk: unexpected goals after sok_ite"
  | some ``ReductionDsl.Comp.caseOpt =>
    let gs ← refineOn (← `(Computational.Proofs.WordRAM.Compile.NatRangeCut.sok_caseOpt $H $hH ?_ ?_ ?_))
    match gs with
    | [ge, gn, gs'] =>
      runOn ge cond
      child B N e gn
      child B N e gs'
    | _ => throwError "sok_walk: unexpected goals after sok_caseOpt"
  | some ``ReductionDsl.Comp.caseSum =>
    let gs ← refineOn (← `(Computational.Proofs.WordRAM.Compile.NatRangeCut.sok_caseSum $H $hH ?_ ?_ ?_))
    match gs with
    | [ge, gl, gr] =>
      runOn ge cond
      child B N e gl
      child B N e gr
    | _ => throwError "sok_walk: unexpected goals after sok_caseSum"
  | some ``ReductionDsl.Comp.findM =>
    let B' ← liftMacroM (lvlAdd B e 1)
    let N' ← liftMacroM (lvlAdd N e 1)
    let gs ← refineOn (← `(Computational.Proofs.WordRAM.Compile.NatRangeCut.sok_findM $H $hH ?_ ?_
      (Computational.Proofs.WordRAM.Compile.NatRangeCut.sok_cons_le
        (s' := Computational.Proofs.WordRAM.Compile.NatRangeUnif.Shp.unif $cap $B' $N' _) ?_ ?_) ?_))
    match gs with
    | [gK, gl, gcl, gp, gle] =>
      runOn gK caps
      runOn gl cond
      runOn gcl cond
      runOn gle cond
      child B' N' e gp
    | _ => throwError "sok_walk: unexpected goals after sok_findM"
  | some ``ReductionDsl.Comp.anyM =>
    let B' ← liftMacroM (lvlAdd B e 1)
    let N' ← liftMacroM (lvlAdd N e 1)
    let gs ← refineOn (← `(Computational.Proofs.WordRAM.Compile.NatRangeCut.sok_anyM $H $hH ?_ ?_
      (Computational.Proofs.WordRAM.Compile.NatRangeCut.sok_cons_le
        (s' := Computational.Proofs.WordRAM.Compile.NatRangeUnif.Shp.unif $cap $B' $N' _) ?_ ?_)))
    match gs with
    | [gK, gl, gcl, gp] =>
      runOn gK caps
      runOn gl cond
      runOn gcl cond
      child B' N' e gp
    | _ => throwError "sok_walk: unexpected goals after sok_anyM"
  | some ``ReductionDsl.Comp.mapM =>
    let off := (← cuts (← IO.mkRef {}) c.getAppArgs.back! ls) + 1
    let B' ← liftMacroM (lvlAdd B e off)
    let N' ← liftMacroM (lvlAdd N e off)
    let gs ← refineOn (← `(Computational.Proofs.WordRAM.Compile.NatRangeCut.sok_mapM $H $hH
      (Uf := Computational.Proofs.WordRAM.Compile.NatRangeUnif.Shp.unif $cap $B' $N' _)
      ?_ ?_ (Computational.Proofs.WordRAM.Compile.NatRangeCut.sok_cons_le
        (s' := Computational.Proofs.WordRAM.Compile.NatRangeUnif.Shp.unif $cap $B $N _) ?_ ?_) ?_))
    match gs with
    | [gK, gl, gcl, gf, gle] =>
      runOn gK caps
      runOn gl cond
      runOn gcl cond
      runOn gle cond
      child B N e gf
    | _ => throwError "sok_walk: unexpected goals after sok_mapM"
  | some ``ReductionDsl.Comp.iter | some ``ReductionDsl.Comp.foldM =>
    let isIter := c.getAppFn.constName? == some ``ReductionDsl.Comp.iter
    let d := (← cuts (← IO.mkRef {}) c.getAppArgs.back! ls) + 1
    let dT ← liftMacroM (stepsTerm e d)
    let sh ← `(fun j => Computational.Proofs.WordRAM.Compile.NatRangeUnif.Shp.unif $cap
      ($B + j * $dT) ($N + j * $dT) _)
    let walkBody (gb : MVarId) : TacticM Unit := do
      let (gb, j) ← introIdx gb
      child (← `($B + $j * $dT)) (← `($N + $j * $dT)) e gb
    let capsIdx (gc : MVarId) : TacticM Unit := do
      let (gc, _) ← introIdx gc
      runOn gc caps
    if isIter then
      let gs ← refineOn (← `(Computational.Proofs.WordRAM.Compile.NatRangeCut.sok_iter $H $hH $sh
        ?_ ?_ ?_ ?_ ?_ ?_))
      match gs with
      | [gn, ge, g0, gb, gc, go] =>
        runOn gn caps
        runOn ge cond
        runOn (← betaGoal g0) cond
        capsIdx gc
        runOn (← betaGoal go) cond
        walkBody gb
      | _ => throwError "sok_walk: unexpected goals after sok_iter"
    else
      let gs ← refineOn (← `(Computational.Proofs.WordRAM.Compile.NatRangeCut.sok_foldM $H $hH $sh
        ?_ ?_ ?_ ?_ ?_ ?_ ?_))
      match gs with
      | [gK, gl, gz, g0, gb, gc, go] =>
        runOn gK caps
        runOn gl cond
        runOn gz cond
        runOn (← betaGoal g0) cond
        capsIdx gc
        let (go, _) ← introIdx go
        runOn go cond
        -- widen the element shape to the current level, then walk the body
        let (gb, j) ← introIdx gb
        setGoals [gb]
        evalTactic (← `(tactic| refine Computational.Proofs.WordRAM.Compile.NatRangeCut.sok_cons_le
          (s' := Computational.Proofs.WordRAM.Compile.NatRangeUnif.Shp.unif $cap $B $N _) ?_ ?_))
        match ← getGoals with
        | [gle, gf] =>
          runOn gle cond
          child (← `($B + $j * $dT)) (← `($N + $j * $dT)) e gf
        | _ => throwError "sok_walk: unexpected goals after sok_cons_le (foldM)"
      | _ => throwError "sok_walk: unexpected goals after sok_foldM"
  | some ``ReductionDsl.Comp.ret =>
    if ls then
      let (x', px?) ← normPf exprHeads ``ReductionDsl.Expr c.appArg!
      let isLet := x'.isAppOfArity ``ReductionDsl.Expr.letE 7
      let isIte := x'.isAppOfArity ``ReductionDsl.Expr.ite 7
      let isPair := x'.isAppOfArity ``ReductionDsl.Expr.pair 7
      if isLet || ((isIte || isPair) && (← letCuts x') > 0) then
        let c' := mkApp c.appFn! x'
        let g ← match px? with
          | none => g.withContext do
            let ty ← instantiateMVars (← g.getType)
            let n := ty.getAppNumArgs
            g.replaceTargetDefEq (mkAppN ty.getAppFn (ty.getAppArgs.set! (n - 2) c'))
          | some px => g.withContext do
            let ty ← instantiateMVars (← g.getType)
            let n := ty.getAppNumArgs
            let motive := mkLambda `c .default (← inferType c)
              (mkAppN ty.getAppFn (ty.getAppArgs.set! (n - 2) (.bvar 0)))
            let heq ← mkCongrArg motive (← mkCongrArg c.appFn! px)
            g.replaceTargetEq (mkAppN ty.getAppFn (ty.getAppArgs.set! (n - 2) c')) heq
        if isIte then
          setGoals [g]
          tryCatchRuntimeEx (evalTactic (← `(tactic| refine
              Computational.Proofs.WordRAM.Compile.NatRangeCutTac.sok_retIte $H $hH ?_ ?_ ?_)))
            fun ex => throwError "sok_walk: rule `sok_retIte` failed:\n{ex.toMessageData}"
          match ← getGoals with
          | [gc, ga, gb] =>
            runOn gc cond
            child B N e ga
            child B N e gb
          | _ => throwError "sok_walk: unexpected goals after sok_retIte"
          return
        if isPair then
          setGoals [g]
          tryCatchRuntimeEx (evalTactic (← `(tactic| refine
              Computational.Proofs.WordRAM.Compile.NatRangeCutTac.sok_retPair ?_ ?_)))
            fun ex => throwError "sok_walk: rule `sok_retPair` failed:\n{ex.toMessageData}"
          match ← getGoals with
          | [ga, gb] =>
            child B N e ga
            child B N e gb
          | _ => throwError "sok_walk: unexpected goals after sok_retPair"
          return
        let off := (← if sok_walk.wideCut.get (← getOptions) then letCutsW x'.appFn!.appArg!
          else letCuts x'.appFn!.appArg!) + 1
        let B' ← liftMacroM (lvlAdd B e off)
        let N' ← liftMacroM (lvlAdd N e off)
        setGoals [g]
        tryCatchRuntimeEx (evalTactic (← `(tactic| refine
            Computational.Proofs.WordRAM.Compile.NatRangeCutTac.sok_retLetE
              (Computational.Proofs.WordRAM.Compile.NatRangeUnif.Shp.unif $cap $B' $N' _) ?_ ?_)))
          fun ex => throwError "sok_walk: rule `sok_retLetE` failed:\n{ex.toMessageData}"
        match ← getGoals with
        | [ge, gb] =>
          child B N e ge
          child B' N' e gb
        | _ => throwError "sok_walk: unexpected goals after sok_retLetE"
        return
    tryCatchRuntimeEx (runOn g leaf) fun ex => do
      let cs ← withOptions (fun o => (o.set `pp.deepTerms.threshold (4 : Nat)).set `pp.deepTerms false) do
        ppExpr c
      throwError "sok_walk: leaf failed at level {B}:{indentD cs}\n{ex.toMessageData}"
  | _ =>
    tryCatchRuntimeEx (runOn g leaf) fun ex => do
      let cs ← withOptions (fun o => (o.set `pp.deepTerms.threshold (4 : Nat)).set `pp.deepTerms false) do
        ppExpr c
      throwError "sok_walk: leaf failed at level {B}:{indentD cs}\n{ex.toMessageData}"

/-- The full walk: `walkWith` recursing into every sub-walk. -/
meta partial def walk (H hH cap B N e : Term)
    (leaf cond caps : TSyntax `tactic) (g : MVarId) (ls : Bool := false) : TacticM Unit :=
  walkWith H hH cap leaf cond caps (fun B N e g => walk H hH cap B N e leaf cond caps g ls) B N e g ls

/-- `sok_walk H hH cap B N e using leaf ; cond ; caps`: see the module docstring. -/
syntax "sok_walk " term:max term:max term:max term:max term:max term:max
  " using " tactic " ; " tactic " ; " tactic : tactic

elab_rules : tactic
  | `(tactic| sok_walk $H $hH $cap $B $N $e using $leaf:tactic ; $cond:tactic ; $caps:tactic) => do
    let g ← getMainGoal
    walk H hH cap B N e leaf cond caps g
    setGoals []

end Computational.Proofs.WordRAM.Compile.NatRangeCutTac
