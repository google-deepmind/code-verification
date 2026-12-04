/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Lean -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Auto.AstMetric -- proof-setup: allow-public-import

/-!
# O(|DAG|) Proof-Producing Static AST Metric Tactic (`Compile/Auto/AstTactic`)

Untrusted, proof-only, `std3`-axiom-clean (`0` `native_decide`, `0` `bv_decide`), generic over
any Reduction-DSL signature `S`, operator table `O`, and interface `I`.

Provides `auto_ast`, `auto_qfree`, and `auto_ast_ops` for discharging static AST upper bounds
(`astExprM sp e ≤ B`, `astCompM sp c ≤ B`, `astExprQF qOp spT spM e ≤ B`,
`astCompQF qOp spT spM c ≤ B`, sums thereof, `= 0` goals, `exprQFree qOp e = true`,
`ExprOps P e`, and `CompOps P c`) in O(|DAG|) elaboration and kernel-checking time:

1. **DAG Memoization (`mvar.assert` + `intro1P`)**: every unfolded helper definition without
   branch-local free variables is hoisted ONCE as an opaque `have` binding in the goal context,
   eliminating exponential re-checking when shared helpers are invoked repeatedly.
2. **Zero-`omega` GMP Literal Folding**: concrete numeric sums emit O(1) `Nat.le_refl` /
   `nat_le_of_ble rfl` proof terms checked in native C++ GMP arithmetic inside the Lean kernel;
   symbolic terms (`ℓ`, free `Expr` variables) fold constants linearly and run a single top-level
   arithmetic check.
3. **Automatic Local Branch-Maxing**: Lean-level `ite`, `dite`, `cond`, `Bool.casesOn`,
   `Option.casesOn`, `Sum.casesOn`, and arbitrary non-dependent enum `casesOn` inside ASTs are
   bounded locally via `max` without exponential global case-splitting.
4. **Local Hypothesis & Operator-Cost Caching**: reuses local hypotheses `M sub ≤ b` / `M sub = b`
   before unfolding, and caches operator/tag/sampler cost lookups per distinct operator term.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Auto.AstTactic

open Lean Meta Elab Tactic
open Computational.Proofs.WordRAM.Compile.Auto.AstMetric (AstCostSpec astCompM astCompM_renameM_le
  astCompQF astCompQF_anyM_le astCompQF_anyM_true_le astCompQF_caseOpt_le astCompQF_caseOpt_true_le
  astCompQF_caseSum_le astCompQF_caseSum_true_le astCompQF_consumeFirstM_le
  astCompQF_consumeFirstM_true_le astCompQF_findM_le astCompQF_findM_true_le astCompQF_foldM_le
  astCompQF_foldM_true_le astCompQF_ite_le astCompQF_ite_true_le astCompQF_iter_le
  astCompQF_iter_true_le astCompQF_mapM_le astCompQF_mapM_true_le astCompQF_renameM_le astCompW
  astCompW_renameM_le astExprM astExprM_renameM_le astExprQF astExprQF_add_le astExprQF_and_le
  astExprQF_anyB_le astExprQF_appendL_le astExprQF_caseOpt_le astExprQF_caseSum_le astExprQF_cons_le
  astExprQF_divK_le astExprQF_eqN_le astExprQF_findB_le astExprQF_foldrB_le astExprQF_fst_le
  astExprQF_inl_le astExprQF_inr_le astExprQF_ite_le astExprQF_len_le astExprQF_letE_le
  astExprQF_lt_le astExprQF_mapB_le astExprQF_modK_le astExprQF_mulK_le astExprQF_not_le
  astExprQF_of_qFree_le astExprQF_op_le astExprQF_pair_le astExprQF_renameM_le astExprQF_snd_le
  astExprQF_some_le astExprQF_sub_le astExprQF_take_le astExprQF_tconst_le astExprQF_tget_le
  astExprQF_tset_le astExprW astExprW_renameM_le exprQFree exprQFree_and2_true exprQFree_and3_true
  exprQFree_cond_true exprQFree_ite_true exprQFree_op_true exprQFree_renameM_true macroLenSpec
  metric_bool_casesOn_le metric_cond_le metric_dite_le metric_ite_le metric_option_casesOn_le
  metric_sum_casesOn_le nat_add1_le nat_add2_le nat_add2_mul_le nat_add3_le nat_add_max2_le
  nat_add_mul_add_le nat_add_mul_le nat_le_of_ble tightLenSpec tightLenSpec_compLe_macroLenSpec)

/-! ## §1. Arithmetic & Literal Helpers -/

meta def natLit? (e : Expr) : Option Nat :=
  match e.cleanupAnnotations with
  | .lit (.natVal n) => some n
  | .app (.app (.app (.const ``OfNat.ofNat _) _) (.lit (.natVal n))) _ => some n
  | .const ``Nat.zero _ => some 0
  | _ => none

meta def whnfNatLit? (e : Expr) : MetaM (Option Nat) := do
  if let some n := natLit? e then return some n
  let e' ← withTransparency .default (whnf e)
  if let some n := natLit? e' then return some n
  return none

meta def mkBleRefl (a b : Nat) : Expr :=
  mkApp3 (mkConst ``nat_le_of_ble) (mkRawNatLit a) (mkRawNatLit b)
    (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))

meta def mkNatAddExpr (a b : Expr) : MetaM Expr :=
  mkAppM ``HAdd.hAdd #[a, b]

/-- Combine two bounds `e1, e2 : Nat` into `(res, proof : e1 + e2 ≤ res)`.
Folds concrete Nat literals in O(1) via `Nat.le_refl`! -/
meta def combineAdd2 (e1 e2 : Expr) : MetaM (Expr × Expr) := do
  match natLit? e1, natLit? e2 with
  | some n1, some n2 =>
      let s := mkRawNatLit (n1 + n2)
      return (s, mkApp (mkConst ``Nat.le_refl) s)
  | some 0, none =>
      return (e2, ← mkAppM ``Nat.le_of_eq #[← mkAppM ``Nat.zero_add #[e2]])
  | none, some 0 =>
      return (e1, ← mkAppM ``Nat.le_of_eq #[← mkAppM ``Nat.add_zero #[e1]])
  | _, _ =>
      let s ← mkNatAddExpr e1 e2
      return (s, mkApp (mkConst ``Nat.le_refl) s)

/-- Combine `c + a + b` into `(res, proof : c + a + b ≤ res)`. -/
meta def combineAdd3 (c a b : Expr) : MetaM (Expr × Expr) := do
  match natLit? c, natLit? a, natLit? b with
  | some nc, some na, some nb =>
      let s := mkRawNatLit (nc + na + nb)
      return (s, mkApp (mkConst ``Nat.le_refl) s)
  | _, _, _ =>
      let (ab, hab) ← combineAdd2 c a
      let (res, hres) ← combineAdd2 ab b
      let prf ← mkAppM ``Nat.le_trans #[← mkAppM ``Nat.add_le_add_right #[hab, b], hres]
      return (res, prf)

/-- Combine `c + a + b + d` into `(res, proof : c + a + b + d ≤ res)`. -/
meta def combineAdd4 (c a b d : Expr) : MetaM (Expr × Expr) := do
  match natLit? c, natLit? a, natLit? b, natLit? d with
  | some nc, some na, some nb, some nd =>
      let s := mkRawNatLit (nc + na + nb + nd)
      return (s, mkApp (mkConst ``Nat.le_refl) s)
  | _, _, _, _ =>
      let (cab, hcab) ← combineAdd3 c a b
      let (res, hres) ← combineAdd2 cab d
      let prf ← mkAppM ``Nat.le_trans #[← mkAppM ``Nat.add_le_add_right #[hcab, d], hres]
      return (res, prf)

/-- Combine two branch bounds `b1, b2 : Nat` into `(res, h1 : b1 ≤ res, h2 : b2 ≤ res)`. -/
meta def combineMax2 (b1 b2 : Expr) : MetaM (Expr × Expr × Expr) := do
  match natLit? b1, natLit? b2 with
  | some n1, some n2 =>
      let m := max n1 n2
      return (mkRawNatLit m, mkBleRefl n1 m, mkBleRefl n2 m)
  | _, _ =>
      if b1 == b2 then
        return (b1, mkApp (mkConst ``Nat.le_refl) b1, mkApp (mkConst ``Nat.le_refl) b2)
      else
        let m ← mkAppM ``Max.max #[b1, b2]
        let h1 ← mkAppM ``Nat.le_max_left #[b1, b2]
        let h2 ← mkAppM ``Nat.le_max_right #[b1, b2]
        return (m, h1, h2)

/-- Combine `k * e` into `(res, proof : k * e ≤ res)`, folding concrete Nat literals in O(1). -/
meta def combineMul (k e : Expr) : MetaM (Expr × Expr) := do
  let kLit? ← whnfNatLit? k
  match kLit?, natLit? e with
  | some nk, some ne =>
      let p := mkRawNatLit (nk * ne)
      return (p, mkApp (mkConst ``Nat.le_refl) p)
  | some 0, none =>
      return (mkRawNatLit 0, ← mkAppM ``Nat.le_of_eq #[← mkAppM ``Nat.zero_mul #[e]])
  | none, some 0 =>
      return (mkRawNatLit 0, ← mkAppM ``Nat.le_of_eq #[← mkAppM ``Nat.mul_zero #[k]])
  | some 1, none =>
      return (e, ← mkAppM ``Nat.le_of_eq #[← mkAppM ``Nat.one_mul #[e]])
  | _, _ =>
      let p ← mkAppM ``HMul.hMul #[k, e]
      return (p, mkApp (mkConst ``Nat.le_refl) p)

/-- Combine `c + a + k * b` into `(res, proof : c + a + k * b ≤ res)`. -/
meta def combineAdd2Mul (c a k b : Expr) : MetaM (Expr × Expr) := do
  let (kb, hkb) ← combineMul k b
  let (ca, hca) ← combineAdd2 c a
  let (res, hres) ← combineAdd2 ca kb
  let prf ← mkAppM ``Nat.le_trans #[← mkAppM ``Nat.add_le_add #[hca, hkb], hres]
  return (res, prf)

/-- Combine `c + a + d + k * b` into `(res, proof : c + a + d + k * b ≤ res)`. -/
meta def combineAdd3Mul (c a d k b : Expr) : MetaM (Expr × Expr) := do
  let (kb, hkb) ← combineMul k b
  let (cad, hcad) ← combineAdd3 c a d
  let (res, hres) ← combineAdd2 cad kb
  let prf ← mkAppM ``Nat.le_trans #[← mkAppM ``Nat.add_le_add #[hcad, hkb], hres]
  return (res, prf)

/-- Combine `c + l + k * (p + mk)` into `(res, proof : c + l + k * (p + mk) ≤ res)`. -/
meta def combineAdd2MulAdd (c l k p mk : Expr) : MetaM (Expr × Expr) := do
  let (pm, hpm) ← combineAdd2 p mk
  let (kpm, hkpm) ← combineMul k pm
  let hkpm' ← mkAppM ``Nat.le_trans #[← mkAppM ``Nat.mul_le_mul_left #[k, hpm], hkpm]
  let (cl, hcl) ← combineAdd2 c l
  let (res, hres) ← combineAdd2 cl kpm
  let prf ← mkAppM ``Nat.le_trans #[← mkAppM ``Nat.add_le_add #[hcl, hkpm'], hres]
  return (res, prf)

/-! ## §2. Metric Context & DAG Memoization State -/

inductive MetricKind where
  | exprM (hdr : Array Expr) (sp : Expr)
  | compM (hdr : Array Expr) (sp : Expr)
  | exprQF (hdr : Array Expr) (qOp spT spM hTM : Expr)
  | compQF (hdr : Array Expr) (qOp spT spM hTM : Expr)
  | exprW (hdr : Array Expr) (sp : Expr)
  | compW (hdr : Array Expr) (sp : Expr)

meta def MetricKind.tag : MetricKind → Nat
  | .exprM _ _ => 0
  | .compM _ _ => 1
  | .exprQF _ _ _ _ _ => 2
  | .compQF _ _ _ _ _ => 3
  | .exprW _ _ => 4
  | .compW _ _ => 5

meta def MetricKind.isWork : MetricKind → Bool
  | .exprW _ _ | .compW _ _ => true
  | _ => false

meta def MetricKind.header : MetricKind → Array Expr
  | .exprM hdr _ | .compM hdr _ | .exprQF hdr _ _ _ _ | .compQF hdr _ _ _ _
  | .exprW hdr _ | .compW hdr _ => hdr

meta def MetricKind.memoKey (k : MetricKind) (ast : Expr) : Nat × Expr × Expr :=
  match k with
  | .exprM _ sp => (0, sp, ast)
  | .compM _ sp => (1, sp, ast)
  | .exprQF _ qOp spT spM _ => (2, mkApp2 qOp spT spM, ast)
  | .compQF _ qOp spT spM _ => (3, mkApp2 qOp spT spM, ast)
  | .exprW _ sp => (4, sp, ast)
  | .compW _ sp => (5, sp, ast)

meta def MetricKind.toExprKind : MetricKind → MetricKind
  | .exprM hdr sp => .exprM hdr sp
  | .compM hdr sp => .exprM hdr sp
  | .exprQF hdr qOp spT spM hTM => .exprQF hdr qOp spT spM hTM
  | .compQF hdr qOp spT spM hTM => .exprQF hdr qOp spT spM hTM
  | .exprW hdr sp => .exprW hdr sp
  | .compW hdr sp => .exprW hdr sp

meta def MetricKind.mkAppOn (k : MetricKind) (ast : Expr) : MetaM Expr :=
  match k with
  | .exprM hdr sp =>
      mkAppOptM ``astExprM #[some hdr[0]!, some hdr[1]!, some hdr[2]!, some hdr[3]!, some hdr[4]!,
        some sp, none, none, some ast]
  | .compM hdr sp =>
      mkAppOptM ``astCompM #[some hdr[0]!, some hdr[1]!, some hdr[2]!, some hdr[3]!, some hdr[4]!,
        some sp, none, none, some ast]
  | .exprQF hdr qOp spT spM _ =>
      mkAppOptM ``astExprQF #[some hdr[0]!, some hdr[1]!, some hdr[2]!, some hdr[3]!, some hdr[4]!,
        some qOp, some spT, some spM, none, none, some ast]
  | .compQF hdr qOp spT spM _ =>
      mkAppOptM ``astCompQF #[some hdr[0]!, some hdr[1]!, some hdr[2]!, some hdr[3]!, some hdr[4]!,
        some qOp, some spT, some spM, none, none, some ast]
  | .exprW hdr sp =>
      mkAppOptM ``astExprW #[some hdr[0]!, some hdr[1]!, some hdr[2]!, some hdr[3]!, some hdr[4]!,
        some sp, none, none, some ast]
  | .compW hdr sp =>
      mkAppOptM ``astCompW #[some hdr[0]!, some hdr[1]!, some hdr[2]!, some hdr[3]!, some hdr[4]!,
        some sp, none, none, some ast]

/-- State for O(|DAG|) synthesis with zero-`assert` beta-redex (`have`) hoisting. -/
structure AstState where
  goal : MVarId
  hoistLCtx : LocalContext
  branchDecls : Array (FVarId × Name × Expr) := #[]
  hoisted : Array (FVarId × Name × Expr × Expr) := #[]
  memo : Std.HashMap (Nat × Expr × Expr) (Expr × Expr) := {}
  qfMemo : Std.HashMap Expr (Option Expr) := {}
  costMemo : Std.HashMap Expr (Expr × Expr) := {}
  localBounds : Std.HashMap Expr (Expr × Expr) := {}
  localPolyBounds : Std.HashMap Name (Array (Expr × Bool)) := {}
  localQF : Std.HashMap Expr Expr := {}
  freshIdx : Nat := 0
  visitCount : Nat := 0

abbrev AstM := StateRefT AstState MetaM

/-- Run an `AstM` action with `hoistLCtx` extended by any active `branchDecls`,
skipping `withLCtx` (and preserving `MetaM` caches!) when the current `lctx` already matches. -/
meta def withLatestCtx {α : Type} (k : AstM α) : AstM α := do
  let st ← get
  if st.branchDecls.isEmpty then
    if (← getLCtx).decls.size == st.hoistLCtx.decls.size then
      return ← k
    withLCtx st.hoistLCtx (← getLocalInstances) k
  else
    let cur ← getLCtx
    if cur.decls.size == st.hoistLCtx.decls.size + st.branchDecls.size &&
        cur.contains st.branchDecls.back!.1 then
      return ← k
    let lctx := st.branchDecls.foldl (init := st.hoistLCtx) fun lc (fvId, nm, ty) =>
      lc.mkLocalDecl fvId nm ty
    withLCtx lctx (← getLocalInstances) k

/-- Check if `e` has no branch-local free variables and can be hoisted globally. -/
meta def canHoist (e : Expr) : AstM Bool := do
  let st ← get
  if st.branchDecls.isEmpty then return true
  return !e.hasAnyFVar (fun fv => st.branchDecls.any (fun (id, _, _) => id == fv))

/-- Hoist `have h : prop := prf` into `st.hoisted` / `st.hoistLCtx` in O(1) and return `mkFVar`. -/
meta def hoistProof (prop prf : Expr) : AstM Expr := do
  let st ← get
  let fvId ← mkFreshFVarId
  let name := Name.mkSimple s!"_autoAst_{st.freshIdx}"
  modify fun s =>
    { s with
      hoistLCtx := s.hoistLCtx.mkLocalDecl fvId name prop
      hoisted := s.hoisted.push (fvId, name, prop, prf)
      freshIdx := s.freshIdx + 1 }
  return mkFVar fvId

/-- Wrap a proof term in opaque `(fun h : prop => body) prf` bindings in strict O(|DAG|) time
via `Expr.abstractRange` (NEVER re-traverses `acc`!). -/
meta def wrapHoisted (hoisted : Array (FVarId × Name × Expr × Expr)) (body : Expr) : Expr :=
  if hoisted.isEmpty then body
  else Id.run do
    let allFVars := hoisted.map fun (fvId, _, _, _) => mkFVar fvId
    let mut acc := body.abstract allFVars
    let n := hoisted.size
    for idx in [:n] do
      let k := n - 1 - idx
      let (_, nm, prop, prf) := hoisted[k]!
      let prfK := prf.abstractRange k allFVars
      acc := mkApp (Expr.lam nm prop acc .default) prfK
    return acc

/-- Peel `n` lambda binders (eta-expanding if needed), push onto `branchDecls`, run `f`, re-abstract. -/
meta def withBranchArity (n : Nat) (fnExpr : Expr) (f : Expr → AstM (Expr × Expr)) :
    AstM (Expr × Expr) := do
  let mut cur := fnExpr.consumeMData
  let mut fvs : Array (FVarId × Name × Expr) := #[]
  for _ in [:n] do
    let fvId ← mkFreshFVarId
    if cur.isLambda then
      let bName := cur.bindingName!
      let bTy := cur.bindingDomain!
      let bBody := cur.bindingBody!.instantiate1 (mkFVar fvId)
      fvs := fvs.push (fvId, bName, bTy)
      modify fun s => { s with branchDecls := s.branchDecls.push (fvId, bName, bTy) }
      cur := bBody.consumeMData
    else
      let (bName, bTy) ← withLatestCtx do
        let ty ← withTransparency .default (whnf (← inferType cur))
        unless ty.isForall do
          throwError "auto_ast: expected function type for branch minor, got:{indentD ty}"
        return (ty.bindingName!, ty.bindingDomain!)
      fvs := fvs.push (fvId, bName, bTy)
      modify fun s => { s with branchDecls := s.branchDecls.push (fvId, bName, bTy) }
      cur := mkApp cur (mkFVar fvId)
  let (b, h) ← f cur
  modify fun s => { s with branchDecls := s.branchDecls.shrink (s.branchDecls.size - fvs.size) }
  if b.hasAnyFVar (fun fv => fvs.any (fun (id, _, _) => id == fv)) then
    throwError "auto_ast: branch bound depends on branch-local variable"
  let mut hLam := h
  for (fvId, bName, bTy) in fvs.reverse do
    hLam := Expr.lam bName bTy (hLam.abstract #[mkFVar fvId]) .default
  return (b, hLam)

/-- Check if an expression's type has head `ReductionDsl.Expr` or `ReductionDsl.Comp`. -/
meta def isAstExprOrComp (e : Expr) : MetaM Bool := do
  let ty ← inferType e
  let fn := ty.getAppFn
  return fn.isConstOf ``ReductionDsl.Expr || fn.isConstOf ``ReductionDsl.Comp

/-- Unfold ONLY the head definition / match / projection one step without reducing children.
Also unfolds structural AST-lifting wrappers (like `liftFig8Expr`, `liftExpr`, `liftCompEmpty`,
`liftCompCoins`, `liftCoinToFig8C`, `liftStaticE`, `liftStaticC`) by unfolding their last
`Expr`/`Comp` argument until `whnfCore` reduces the outer wrapper. -/
meta partial def unfoldHeadOne? (e : Expr) : MetaM (Option Expr) := do
  let e := e.consumeMData
  if e.isLet then
    return some (e.letBody!.instantiate1 e.letValue!)
  let fn := e.getAppFn.consumeMData
  let args := e.getAppArgs
  if fn.isLambda then
    return some e.headBeta
  if fn.isLet then
    return some (mkAppN (fn.letBody!.instantiate1 fn.letValue!) args).headBeta
  if let .proj s idx inner := fn then
    let mut curInner := inner.consumeMData
    for _ in [:6] do
      let p := Expr.proj s idx curInner
      let fn' ← withTransparency .default (whnfCore p)
      if fn' != p then
        return some (mkAppN fn' args).headBeta
      if let some nextInner ← unfoldHeadOne? curInner then
        curInner := nextInner.consumeMData
      else
        break
    return none
  if let .const nm _ := fn then
    if nm == ``ReductionDsl.Expr.renameM || nm == ``ReductionDsl.Comp.renameM ||
       nm == ``ite || nm == ``dite || nm == ``cond ||
       nm.getString! == "casesOn" || nm.getString! == "recOn" || nm.getString! == "rec" then
      return none
    if nm.getRoot == `ReductionDsl &&
        (nm.toString.startsWith "ReductionDsl.Expr." || nm.toString.startsWith "ReductionDsl.Comp.") then
      -- Check if it's a constructor (if not, e.g. Expr.v0, Expr.wkTop1, unfold it!)
      if let some (.ctorInfo _) := (← getEnv).find? nm then
        return none
    -- Try unfolding the head constant (including matchers `*.match_*`!)
    if let some e' ← unfoldDefinition? e then
      let e' := e'.headBeta
      if e' != e then return some e'
    if ← isMatcher nm then
      if let some (.defnInfo di) := (← getEnv).find? nm then
        let val := di.value.instantiateLevelParams di.levelParams fn.constLevels!
        let e' := (mkAppN val args).headBeta
        if e' != e then return some e'
    -- Try whnfCore (reduces projections/matches on constructors)
    let e' ← withTransparency .default (whnfCore e)
    if e' != e then return some e'
    -- Structural AST wrapper whose last arg is an `Expr`/`Comp`: unfold that arg up to 8 steps
    -- (including pushing `renameM` through constructors) and return ONLY if `whnfCore` reduces `fn`!
    if args.size > 0 then
      let lastIdx := args.size - 1
      let mut curLast := args[lastIdx]!.consumeMData
      if ← isAstExprOrComp curLast then
        for _ in [:8] do
          let lFn := curLast.getAppFn.consumeMData
          let nextLast? : Option Expr ←
            if lFn.isConstOf ``ReductionDsl.Expr.renameM ||
               lFn.isConstOf ``ReductionDsl.Comp.renameM then
              let w ← withTransparency .default (whnfCore curLast)
              if w != curLast then pure (some w)
              else
                let rArgs := curLast.getAppArgs
                if rArgs.size > 0 then
                  if let some inner' ← unfoldHeadOne? rArgs[rArgs.size - 1]! then
                    let pushed := mkAppN lFn (rArgs.set! (rArgs.size - 1) inner')
                    pure (some (← withTransparency .default (whnfCore pushed)))
                  else pure none
                else pure none
            else
              unfoldHeadOne? curLast
          let some nextLast := nextLast? | break
          curLast := nextLast.consumeMData
          let e1 := mkAppN fn (args.set! lastIdx curLast)
          let e2 ← withTransparency .default (whnfCore e1)
          if e2 != e1 then
            return some e2
  return none

/-- Check if a `Decidable` term reduces to a known truth value (handles both `Decidable.isTrue`/
`Decidable.isFalse` and Lean 4.35's `Decidable.intro p b h`). -/
meta def decKnownBool? (decExpr : Expr) : MetaM (Option Bool) := do
  let decWhnf ← withTransparency .default (whnf decExpr)
  if decWhnf.isAppOf ``Decidable.isTrue then return some true
  if decWhnf.isAppOf ``Decidable.isFalse then return some false
  if decWhnf.isAppOfArity ``Decidable.intro 3 then
    let bWhnf ← withTransparency .default (whnf (decWhnf.getArg! 1))
    if bWhnf.isConstOf ``Bool.true then return some true
    if bWhnf.isConstOf ``Bool.false then return some false
  return none

/-- Fast bottom-up concrete `Nat` evaluator (avoids Peano recursion depth on `434 * x` and `x + 6`). -/
meta partial def evalNat? (e : Expr) : MetaM (Option Nat) := do
  let e := e.consumeMData
  if let some n := natLit? e then return some n
  if e.isAppOfArity ``HAdd.hAdd 6 then
    if let (some a, some b) ← (do return (← evalNat? (e.getArg! 4), ← evalNat? (e.getArg! 5))) then
      return some (a + b)
  if e.isAppOfArity ``Nat.add 2 then
    if let (some a, some b) ← (do return (← evalNat? (e.getArg! 0), ← evalNat? (e.getArg! 1))) then
      return some (a + b)
  if e.isAppOfArity ``HMul.hMul 6 then
    if let (some a, some b) ← (do return (← evalNat? (e.getArg! 4), ← evalNat? (e.getArg! 5))) then
      return some (a * b)
  if e.isAppOfArity ``Nat.mul 2 then
    if let (some a, some b) ← (do return (← evalNat? (e.getArg! 0), ← evalNat? (e.getArg! 1))) then
      return some (a * b)
  if e.isAppOfArity ``Nat.succ 1 then
    if let some a ← evalNat? (e.getArg! 0) then
      return some (a + 1)
  let w ← withTransparency .default (whnf e)
  if let some n := natLit? w then return some n
  if w != e then
    if w.isAppOfArity ``HAdd.hAdd 6 || w.isAppOfArity ``Nat.add 2 ||
       w.isAppOfArity ``HMul.hMul 6 || w.isAppOfArity ``Nat.mul 2 ||
       w.isAppOfArity ``Nat.succ 1 then
      return ← evalNat? w
  return none

/-- Evaluate a static cost expression `cExpr : Nat` (like `sp.cAdd` or `sp.cOp o`) to `(val, prf : cExpr ≤ val)`. -/
meta def evalCost (cExpr : Expr) : AstM (Expr × Expr) := do
  if let some hit := (← get).costMemo.get? cExpr then
    return hit
  -- First check local bounds on `cExpr`
  if let some hit := (← get).localBounds.get? cExpr then
    modify fun s => { s with costMemo := s.costMemo.insert cExpr hit }
    return hit
  -- Fast bottom-up Nat literal evaluation (handles `434 * opL o + opW o`, `opL (.fsReceive B) + 6`, etc. in O(1)!)
  if let some n ← evalNat? cExpr then
    let lit := mkRawNatLit n
    let res := (lit, mkApp (mkConst ``Nat.le_refl) lit)
    modify fun s => { s with costMemo := s.costMemo.insert cExpr res }
    return res
  -- Fallback: reduce small `ite` / `Sum.elim` / symbolic Nat arithmetic
  let w ← withTransparency .default (whnf cExpr)
  if let some n := natLit? w then
    let lit := mkRawNatLit n
    let res := (lit, mkApp (mkConst ``Nat.le_refl) lit)
    modify fun s => { s with costMemo := s.costMemo.insert cExpr res }
    return res
  let res ←
    try
      let (r, _) ← dsimp w (← Simp.mkContext)
      if let some n := natLit? r then
        let lit := mkRawNatLit n
        pure (lit, mkApp (mkConst ``Nat.le_refl) lit)
      else
        pure (r, mkApp (mkConst ``Nat.le_refl) r)
    catch _ =>
      pure (w, mkApp (mkConst ``Nat.le_refl) w)
  modify fun s => { s with costMemo := s.costMemo.insert cExpr res }
  return res

/-- Evaluate a `Nat` projection field `projName` of `sp : AstCostSpec` applied to optional extra arg. -/
meta def evalSpecField (sp : Expr) (projName : Name) (extraArg? : Option Expr := none) :
    AstM (Expr × Expr) := do
  let base ← mkAppM projName #[sp]
  let cExpr := match extraArg? with | some a => mkApp base a | none => base
  evalCost cExpr

/-! ## §3. `exprQFree` Synthesis -/

meta def mkQFreeProp (S O qOp e : Expr) : MetaM Expr := do
  let lhs ← mkAppOptM ``exprQFree #[some S, some O, some qOp, none, none, some e]
  mkEq lhs (mkConst ``Bool.true)

meta partial def synthQFree (S O qOp e : Expr) : AstM (Option Expr) := withLatestCtx do
  let e := e.consumeMData
  if let some hit := (← get).qfMemo.get? e then
    return hit
  if let some prf := (← get).localQF.get? e then
    return some prf
  let mut cur := e
  let mut steps := 0
  let mut res : Option Expr := none
  while steps < 64 do
    steps := steps + 1
    if cur.isLet then
      let val := cur.letValue!.consumeMData
      if cur.letType!.isAppOf ``ReductionDsl.Expr then
        if (← get).qfMemo.get? val |>.isNone then
          if let some vPrf ← synthQFree S O qOp val then
            if ← canHoist val then
              let fv ← withLatestCtx do
                let prop ← mkQFreeProp S O qOp val
                hoistProof prop vPrf
              modify fun s => { s with qfMemo := s.qfMemo.insert val (some fv) }
      cur := (cur.letBody!.instantiate1 cur.letValue!).consumeMData
      continue
    let fn := cur.getAppFn
    let args := cur.getAppArgs
    match fn.constName? with
    | some ``ReductionDsl.Expr.var
    | some ``ReductionDsl.Expr.unit
    | some ``ReductionDsl.Expr.bool
    | some ``ReductionDsl.Expr.nat
    | some ``ReductionDsl.Expr.none
    | some ``ReductionDsl.Expr.nil =>
        res := some (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
        break
    | some ``ReductionDsl.Expr.op =>
        let o := args[args.size - 2]!
        let a := args[args.size - 1]!
        let qo ← withTransparency .default (whnf (mkApp qOp o))
        if qo.isConstOf ``Bool.false then
          if let some ha ← synthQFree S O qOp a then
            res := some (← withLatestCtx do
              let ho := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.false)
              mkAppOptM ``exprQFree_op_true #[some S, some O, some qOp, none, some o, some a, some ho, some ha])
        break
    | some ``ReductionDsl.Expr.not | some ``ReductionDsl.Expr.fst | some ``ReductionDsl.Expr.snd
    | some ``ReductionDsl.Expr.inl | some ``ReductionDsl.Expr.inr | some ``ReductionDsl.Expr.some
    | some ``ReductionDsl.Expr.len | some ``ReductionDsl.Expr.tconst
    | some ``ReductionDsl.Expr.mulK | some ``ReductionDsl.Expr.divK | some ``ReductionDsl.Expr.modK =>
        res ← synthQFree S O qOp args[args.size - 1]!
        break
    | some ``ReductionDsl.Expr.add | some ``ReductionDsl.Expr.sub | some ``ReductionDsl.Expr.lt
    | some ``ReductionDsl.Expr.eqN | some ``ReductionDsl.Expr.and | some ``ReductionDsl.Expr.pair
    | some ``ReductionDsl.Expr.cons | some ``ReductionDsl.Expr.take | some ``ReductionDsl.Expr.tget
    | some ``ReductionDsl.Expr.letE | some ``ReductionDsl.Expr.appendL
    | some ``ReductionDsl.Expr.findB | some ``ReductionDsl.Expr.anyB | some ``ReductionDsl.Expr.mapB =>
        if let some ha ← synthQFree S O qOp args[args.size - 2]! then
          if let some hb ← synthQFree S O qOp args[args.size - 1]! then
            res := some (← withLatestCtx (mkAppM ``exprQFree_and2_true #[ha, hb]))
        break
    | some ``ReductionDsl.Expr.ite | some ``ReductionDsl.Expr.caseOpt
    | some ``ReductionDsl.Expr.caseSum | some ``ReductionDsl.Expr.tset
    | some ``ReductionDsl.Expr.foldrB =>
        if let some hc ← synthQFree S O qOp args[args.size - 3]! then
          if let some ha ← synthQFree S O qOp args[args.size - 2]! then
            if let some hb ← synthQFree S O qOp args[args.size - 1]! then
              res := some (← withLatestCtx (mkAppM ``exprQFree_and3_true #[hc, ha, hb]))
        break
    | some ``ReductionDsl.Expr.renameM =>
        let rDelta := args[args.size - 4]!
        let rFn := args[args.size - 3]!
        let rInner := args[args.size - 1]!
        if let some ha ← synthQFree S O qOp rInner then
          let haT ← withLatestCtx do
            let prop ← mkQFreeProp S O qOp rInner
            pure (mkApp2 (mkConst ``id [Level.zero]) prop ha)
          res := some (← withLatestCtx (mkAppOptM ``exprQFree_renameM_true
            #[some S, some O, some qOp, none, some rDelta, some rFn, none, some rInner, some haT]))
        break
    | some ``ite =>
        if args.size == 5 then
          match ← decKnownBool? args[2]! with
          | some true =>
              cur := args[3]!
              continue
          | some false =>
              cur := args[4]!
              continue
          | none => pure ()
          if let some h1 ← synthQFree S O qOp args[3]! then
            if let some h2 ← synthQFree S O qOp args[4]! then
              res := some (← withLatestCtx do
                let p1 ← mkQFreeProp S O qOp args[3]!
                let p2 ← mkQFreeProp S O qOp args[4]!
                let h1T := mkApp2 (mkConst ``id [Level.zero]) p1 h1
                let h2T := mkApp2 (mkConst ``id [Level.zero]) p2 h2
                mkAppOptM ``exprQFree_ite_true
                  #[some S, some O, some qOp, none, none, some args[1]!, some args[2]!,
                    some args[3]!, some args[4]!, some h1T, some h2T])
        break
    | some ``cond =>
        if args.size == 4 then
          let cWhnf ← withTransparency .default (whnf args[1]!)
          if cWhnf.isConstOf ``Bool.true then
            cur := args[2]!
            continue
          else if cWhnf.isConstOf ``Bool.false then
            cur := args[3]!
            continue
          if let some h1 ← synthQFree S O qOp args[2]! then
            if let some h2 ← synthQFree S O qOp args[3]! then
              res := some (← withLatestCtx do
                let p1 ← mkQFreeProp S O qOp args[2]!
                let p2 ← mkQFreeProp S O qOp args[3]!
                let h1T := mkApp2 (mkConst ``id [Level.zero]) p1 h1
                let h2T := mkApp2 (mkConst ``id [Level.zero]) p2 h2
                mkAppOptM ``exprQFree_cond_true
                  #[some S, some O, some qOp, none, none, some args[1]!,
                    some args[2]!, some args[3]!, some h1T, some h2T])
        break
    | some nm =>
        let sfx := nm.getString!
        if sfx == "rec" || sfx == "casesOn" then
          let curReduced ← withTransparency .default (whnfCore cur)
          if curReduced != cur then
            cur := curReduced
            continue
          let indName := nm.getPrefix
          if let some (.inductInfo indInfo) := (← getEnv).find? indName then
            let numParams := indInfo.numParams
            let numMinors := indInfo.ctors.length
            let isRec := sfx == "rec"
            if (!isRec || !indInfo.isRec) && indInfo.numIndices == 0 && numMinors ≥ 1 &&
                args.size == numParams + 1 + numMinors + 1 then
              let majorIdx := if isRec then numParams + 1 + numMinors else numParams + 1
              let minorStart := if isRec then numParams + 1 else numParams + 2
              let major := args[majorIdx]!
              let env ← getEnv
              let mut prfMinors : Array Expr := #[]
              let mut allOk := true
              for i in [:numMinors] do
                let minor := args[minorStart + i]!
                let ctorName := indInfo.ctors[i]!
                let numFields := match env.find? ctorName with
                  | some (.ctorInfo ci) => ci.numFields
                  | _ => 0
                let mut mCur := minor.consumeMData
                let mut fvs : Array (FVarId × Name × Expr) := #[]
                for _ in [:numFields] do
                  let fvId ← mkFreshFVarId
                  if mCur.isLambda then
                    fvs := fvs.push (fvId, mCur.bindingName!, mCur.bindingDomain!)
                    modify fun s => { s with branchDecls := s.branchDecls.push (fvId, mCur.bindingName!, mCur.bindingDomain!) }
                    mCur := (mCur.bindingBody!.instantiate1 (mkFVar fvId)).consumeMData
                  else
                    let (bName, bTy) ← withLatestCtx do
                      let ty ← withTransparency .default (whnf (← inferType mCur))
                      return (ty.bindingName!, ty.bindingDomain!)
                    fvs := fvs.push (fvId, bName, bTy)
                    modify fun s => { s with branchDecls := s.branchDecls.push (fvId, bName, bTy) }
                    mCur := mkApp mCur (mkFVar fvId)
                let r ← synthQFree S O qOp mCur
                modify fun s => { s with branchDecls := s.branchDecls.shrink (s.branchDecls.size - fvs.size) }
                match r with
                | some h =>
                    let mut hLam := h
                    for (fvId, bName, bTy) in fvs.reverse do
                      hLam := Expr.lam bName bTy (hLam.abstract #[mkFVar fvId]) .default
                    prfMinors := prfMinors.push hLam
                | none =>
                    allOk := false
                    break
              if allOk then
                res := some (← withLatestCtx do
                  let majorTy ← inferType major
                  let motive ← withLocalDeclD `_v majorTy fun v => do
                    let astV := mkAppN fn (args.set! majorIdx v)
                    mkLambdaFVars #[v] (← mkQFreeProp S O qOp astV)
                  let lvls := fn.constLevels!
                  let lvlsProp := if lvls.isEmpty then lvls else Level.zero :: lvls.tail!
                  let mut prfArgs : Array Expr := args[:numParams].toArray
                  prfArgs := prfArgs.push motive
                  if isRec then
                    prfArgs := prfArgs ++ prfMinors
                    prfArgs := prfArgs.push major
                  else
                    prfArgs := prfArgs.push major
                    prfArgs := prfArgs ++ prfMinors
                  return mkAppN (mkConst nm lvlsProp) prfArgs)
          break
        if let some cur' ← unfoldHeadOne? cur then
          cur := cur'
        else
          break
    | _ =>
        if let some cur' ← unfoldHeadOne? cur then
          cur := cur'
        else
          break
  if ← canHoist e then
    if let some prf := res then
      if e != cur then
        let fv ← withLatestCtx do
          let prop ← mkQFreeProp S O qOp e
          hoistProof prop prf
        res := some fv
    modify fun s => { s with qfMemo := s.qfMemo.insert e res }
  return res

/-- Synthesize a proof whose `inferType` is guaranteed to be `exprQFree qOp e = true`. -/
meta def synthQFreeTyped (S O qOp e : Expr) : AstM (Option Expr) := do
  let some prf ← synthQFree S O qOp e | return none
  withLatestCtx do
    let ty ← inferType prf
    if ty.isAppOfArity ``Eq 3 && (ty.getArg! 1).isAppOf ``exprQFree then
      return some prf
    let prop ← mkQFreeProp S O qOp e
    return some (mkApp2 (mkConst ``id [Level.zero]) prop prf)

/-! ## §4. Core O(|DAG|) Metric Synthesizer -/

/-- Helper to extract `specExpr` for expression/comp node-cost lookup. -/
meta def MetricKind.specForNode : MetricKind → Expr
  | .exprM _ sp => sp
  | .compM _ sp => sp
  | .exprQF _ _ _ spM _ => spM
  | .compQF _ _ _ spM _ => spM
  | .exprW _ sp => sp
  | .compW _ sp => sp

meta def MetricKind.isComp : MetricKind → Bool
  | .compM _ _ | .compQF _ _ _ _ _ | .compW _ _ => true
  | _ => false

/-- Build the `Expr` projection of `hTM : spT.CompLe spM` → `spT.ExprLe spM`. -/
meta def mkExprLeOfCompLe (hTM : Expr) : MetaM Expr := do
  let ty ← inferType hTM
  if ty.isAppOf ``AstCostSpec.ExprLe then return hTM
  mkAppM ``AstCostSpec.CompLe.toExprLe #[hTM]

/-- Apply a lemma starting with `{S O ι T I qOp spT spM}` followed by `{Γ ...}`, `astArgs`,
`nNatBounds` bound implicits, and `explicits`. -/
meta def mkAppQF (lem : Name) (hdr : Array Expr) (qOp spT spM : Expr)
    (astArgs : Array Expr) (nNatBounds : Nat) (explicits : Array Expr) : MetaM Expr := do
  let info ← getConstInfo lem
  let nBinders ← forallTelescope info.type fun xs _ => pure xs.size
  let nMid := nBinders - 8 - astArgs.size - nNatBounds - explicits.size
  let mut opts : Array (Option Expr) :=
    #[some hdr[0]!, some hdr[1]!, some hdr[2]!, some hdr[3]!, some hdr[4]!,
      some qOp, some spT, some spM]
  for _ in [:nMid] do opts := opts.push none
  for a in astArgs do opts := opts.push (some a)
  for _ in [:nNatBounds] do opts := opts.push none
  for e in explicits do opts := opts.push (some e)
  mkAppOptM lem opts

/-- Apply a lemma starting with `{S O ι T I qOp spT spM} (hTM)` followed by `{Γ ...}`, `astArgs`,
`nNatBounds` bound implicits, and `explicits`. -/
meta def mkAppQFLe (lem : Name) (hdr : Array Expr) (qOp spT spM hTM : Expr)
    (astArgs : Array Expr) (nNatBounds : Nat) (explicits : Array Expr) : MetaM Expr := do
  let info ← getConstInfo lem
  let nBinders ← forallTelescope info.type fun xs _ => pure xs.size
  let nMid := nBinders - 9 - astArgs.size - nNatBounds - explicits.size
  let mut opts : Array (Option Expr) :=
    #[some hdr[0]!, some hdr[1]!, some hdr[2]!, some hdr[3]!, some hdr[4]!,
      some qOp, some spT, some spM, some hTM]
  for _ in [:nMid] do opts := opts.push none
  for a in astArgs do opts := opts.push (some a)
  for _ in [:nNatBounds] do opts := opts.push none
  for e in explicits do opts := opts.push (some e)
  mkAppOptM lem opts

meta def isRawExprCtor (e : Expr) : MetaM Bool := do
  let fn := e.getAppFn
  if let some nm := fn.constName? then
    if nm.getRoot == `ReductionDsl && nm.toString.startsWith "ReductionDsl.Expr." then
      if let some (.ctorInfo _) := (← getEnv).find? nm then
        return true
  return false

meta partial def synthMetric (k : MetricKind) (ast : Expr) : AstM (Expr × Expr) := withLatestCtx do
  modify fun s => { s with visitCount := s.visitCount + 1 }
  let ast := ast.consumeMData
  let key := k.memoKey ast
  if let some hit := (← get).memo.get? key then
    return hit
  -- Check local context hypotheses `M ast ≤ b` ONLY when `localBounds` is non-empty!
  if !(← get).localBounds.isEmpty then
    let mApp ← k.mkAppOn ast
    if let some hit := (← get).localBounds.get? mApp then
      return hit
  -- Check polymorphic local context hypotheses `∀ ..., M (head ...) ≤ b` in O(1) by head name!
  if let some headNm := ast.getAppFn.constName? then
    if let some cands := (← get).localPolyBounds.get? headNm then
      let mApp ← k.mkAppOn ast
      for (hypExpr, isEq) in cands do
        let saved ← Meta.saveState
        let matched? : Option (Expr × Expr) ← do
          let hypTy ← inferType hypExpr
          let (mvars, _, body) ← forallMetaTelescopeReducing hypTy
          let (lhs, rhs) :=
            if isEq then (body.getArg! 1, body.getArg! 2)
            else (body.getArg! 2, body.getArg! 3)
          if ← withTransparency .reducible (isDefEq lhs mApp) then
            let mut allAssigned := true
            for mv in mvars do
              if !(← mv.mvarId!.isAssigned) then
                allAssigned := false
                break
            if allAssigned then
              let rhs' ← instantiateMVars rhs
              let prf0 ← instantiateMVars (mkAppN hypExpr mvars)
              let prf ← if isEq then mkAppM ``Nat.le_of_eq #[prf0] else pure prf0
              pure (some (rhs', prf))
            else
              pure none
          else
            pure none
        if let some (rhs', prf) := matched? then
          let rFn := rhs'.getAppFn
          let rArgs := rhs'.getAppArgs
          let sub? : Option (MetricKind × Expr) :=
            if rFn.isConstOf ``astExprM && rArgs.size ≥ 9 then
              some (.exprM rArgs[0:5].toArray rArgs[5]!, rArgs[rArgs.size - 1]!)
            else if rFn.isConstOf ``astCompM && rArgs.size ≥ 9 then
              some (.compM rArgs[0:5].toArray rArgs[5]!, rArgs[rArgs.size - 1]!)
            else if rFn.isConstOf ``astExprW && rArgs.size ≥ 9 then
              some (.exprW rArgs[0:5].toArray rArgs[5]!, rArgs[rArgs.size - 1]!)
            else if rFn.isConstOf ``astCompW && rArgs.size ≥ 9 then
              some (.compW rArgs[0:5].toArray rArgs[5]!, rArgs[rArgs.size - 1]!)
            else none
          if let some (kSub, astSub) := sub? then
            let (bSub, prfSub) ← synthMetric kSub astSub
            return ← withLatestCtx do
              return (bSub, ← mkAppM ``Nat.le_trans #[prf, prfSub])
          return (rhs', prf)
        else
          saved.restore
  -- Pre-hoist Lean `let` and `have` (`letFun`) DSL `Expr`/`Comp` values so shared subterms are O(1)!
  let letParts? : Option (Expr × Expr × Expr) :=
    if ast.isLet then
      some (ast.letValue!.consumeMData, ast.letType!.consumeMData, ast.letBody!.instantiate1 ast.letValue!)
    else if ast.isAppOfArity ``letFun 4 then
      let val := (ast.getArg! 2).consumeMData
      let valTy := (ast.getArg! 0).consumeMData
      some (val, valTy, (mkApp (ast.getArg! 3) val).headBeta)
    else
      none
  if let some (val, valTy, body) := letParts? then
    let valKind? : Option MetricKind ← do
      let vArgs := valTy.getAppArgs
      if valTy.isAppOfArity ``ReductionDsl.Expr 4 then
        if ← withTransparency .reducible (isDefEq vArgs[1]! k.header[1]!) then
          pure (some k.toExprKind)
        else pure none
      else if k.isComp && valTy.isAppOfArity ``ReductionDsl.Comp 7 then
        if ← withTransparency .reducible (isDefEq vArgs[1]! k.header[1]!) then
          if ← withTransparency .reducible (isDefEq vArgs[4]! k.header[4]!) then
            pure (some k)
          else pure none
        else pure none
      else pure none
    if let some vk := valKind? then
      let vKey := vk.memoKey val
      if (← get).memo.get? vKey |>.isNone then
        if ← canHoist val then
          let v0 := (← get).visitCount
          let (vb, vPrf) ← synthMetric vk val
          let v1 := (← get).visitCount
          if v1 - v0 ≥ 16 then
            let _ ← withLatestCtx do
              let vmApp ← vk.mkAppOn val
              let prop ← mkAppM ``LE.le #[vmApp, vb]
              let fv ← hoistProof prop vPrf
              modify fun s => { s with memo := s.memo.insert vKey (vb, fv) }
              pure fv
    return ← synthMetric k body
  -- For `exprQF`: try fast `exprQFree = true` shortcut FIRST!
  if let .exprQF hdr qOp spT spM _ := k then
    if let some hqf ← synthQFreeTyped hdr[0]! hdr[1]! qOp ast then
      let v0 := (← get).visitCount
      let (b, ht) ← synthMetric (.exprM hdr spT) ast
      let v1 := (← get).visitCount
      return ← withLatestCtx do
        let prf ← mkAppOptM ``astExprQF_of_qFree_le #[some hdr[0]!, some hdr[1]!, some hdr[2]!,
          some hdr[3]!, some hdr[4]!, some qOp, some spT, some spM, none, none, some ast, some b,
          some hqf, some ht]
        if v1 - v0 ≥ 8 && !(← isRawExprCtor ast) && (← canHoist ast) then
          let mApp ← k.mkAppOn ast
          let prop ← mkAppM ``LE.le #[mApp, b]
          let fv ← hoistProof prop prf
          modify fun s => { s with memo := s.memo.insert key (b, fv) }
          return (b, fv)
        return (b, prf)
  -- Dispatch on head
  let fn := ast.getAppFn
  let args := ast.getAppArgs
  -- 1. Handle `renameM` wrappers without unfolding
  if fn.isConstOf ``ReductionDsl.Expr.renameM then
    let rDelta := args[args.size - 4]!
    let rFn := args[args.size - 3]!
    let inner := args[args.size - 1]!
    let (b, h) ← synthMetric k inner
    return ← withLatestCtx do
      let prf ← match k with
        | .exprM hdr sp =>
            mkAppOptM ``astExprM_renameM_le #[some hdr[0]!, some hdr[1]!, some hdr[2]!,
              some hdr[3]!, some hdr[4]!, some sp, none, some rDelta, some rFn, none,
              some inner, some b, some h]
        | .exprQF hdr qOp spT spM _ =>
            mkAppOptM ``astExprQF_renameM_le #[some hdr[0]!, some hdr[1]!, some hdr[2]!,
              some hdr[3]!, some hdr[4]!, some qOp, some spT, some spM, none, some rDelta,
              some rFn, none, some inner, some b, some h]
        | .exprW hdr sp =>
            mkAppOptM ``astExprW_renameM_le #[some hdr[0]!, some hdr[1]!, some hdr[2]!,
              some hdr[3]!, some hdr[4]!, some sp, none, some rDelta, some rFn, none,
              some inner, some b, some h]
        | _ => mkAppM ``astExprM_renameM_le #[h]
      return (b, prf)
  if fn.isConstOf ``ReductionDsl.Comp.renameM then
    let rDelta := args[args.size - 4]!
    let rFn := args[args.size - 3]!
    let inner := args[args.size - 1]!
    let (b, h) ← synthMetric k inner
    return ← withLatestCtx do
      let prf ← match k with
        | .compM hdr sp =>
            mkAppOptM ``astCompM_renameM_le #[some hdr[0]!, some hdr[1]!, some hdr[2]!,
              some hdr[3]!, some hdr[4]!, some sp, none, some rDelta, some rFn, none,
              some inner, some b, some h]
        | .compQF hdr qOp spT spM _ =>
            mkAppOptM ``astCompQF_renameM_le #[some hdr[0]!, some hdr[1]!, some hdr[2]!,
              some hdr[3]!, some hdr[4]!, some qOp, some spT, some spM, none, some rDelta,
              some rFn, none, some inner, some b, some h]
        | .compW hdr sp =>
            mkAppOptM ``astCompW_renameM_le #[some hdr[0]!, some hdr[1]!, some hdr[2]!,
              some hdr[3]!, some hdr[4]!, some sp, none, some rDelta, some rFn, none,
              some inner, some b, some h]
        | _ => mkAppM ``astCompM_renameM_le #[h]
      return (b, prf)
  -- 2. Handle Lean-level branching (`ite`, `dite`, `cond`, `Bool/Option/Sum/enum` `casesOn` & non-rec `rec`)
  if fn.isConstOf ``ite && args.size == 5 then
    match ← decKnownBool? args[2]! with
    | some true => return ← synthMetric k args[3]!
    | some false => return ← synthMetric k args[4]!
    | none => pure ()
  if fn.isConstOf ``dite && args.size == 5 then
    match ← decKnownBool? args[2]! with
    | some _ =>
        if let some ast' ← unfoldDefinition? ast then
          let ast'' ← withTransparency .default (whnfCore ast')
          if ast'' != ast then
            return ← synthMetric k ast''
    | none => pure ()
  if fn.isConstOf ``cond && args.size == 4 then
    let cWhnf ← withTransparency .default (whnf args[1]!)
    if cWhnf.isConstOf ``Bool.true then
      return ← synthMetric k args[2]!
    else if cWhnf.isConstOf ``Bool.false then
      return ← synthMetric k args[3]!
  if fn.isConstOf ``ite || fn.isConstOf ``dite || fn.isConstOf ``cond ||
      (fn.constName?.map (fun n => n.getString! == "casesOn" || n.getString! == "rec") |>.getD false) then
    let astReduced ← withTransparency .default (whnfCore ast)
    if astReduced != ast then
      return ← synthMetric k astReduced
  if fn.isConstOf ``ite && args.size == 5 then
    let (b1, h1) ← synthMetric k args[3]!
    let (b2, h2) ← synthMetric k args[4]!
    return ← withLatestCtx do
      let astTy ← inferType ast
      let fLam ← withLocalDeclD `_x astTy fun x => do mkLambdaFVars #[x] (← k.mkAppOn x)
      let (bm, hm1, hm2) ← combineMax2 b1 b2
      let prf ← mkAppOptM ``metric_ite_le #[some astTy, some fLam, some args[1]!, some args[2]!,
        some args[3]!, some args[4]!, some b1, some b2, some bm, some h1, some h2, some hm1, some hm2]
      return (bm, prf)
  if fn.isConstOf ``dite && args.size == 5 then
    let (b1, h1) ← withBranchArity 1 args[3]! (synthMetric k)
    let (b2, h2) ← withBranchArity 1 args[4]! (synthMetric k)
    return ← withLatestCtx do
      let astTy ← inferType ast
      let fLam ← withLocalDeclD `_x astTy fun x => do mkLambdaFVars #[x] (← k.mkAppOn x)
      let (bm, hm1, hm2) ← combineMax2 b1 b2
      let prf ← mkAppOptM ``metric_dite_le #[some astTy, some fLam, some args[1]!, some args[2]!,
        some args[3]!, some args[4]!, some b1, some b2, some bm, some h1, some h2, some hm1, some hm2]
      return (bm, prf)
  if fn.isConstOf ``cond && args.size == 4 then
    let (b1, h1) ← synthMetric k args[2]!
    let (b2, h2) ← synthMetric k args[3]!
    return ← withLatestCtx do
      let astTy ← inferType ast
      let fLam ← withLocalDeclD `_x astTy fun x => do mkLambdaFVars #[x] (← k.mkAppOn x)
      let (bm, hm1, hm2) ← combineMax2 b1 b2
      let prf ← mkAppOptM ``metric_cond_le #[some astTy, some fLam, some args[1]!,
        some args[2]!, some args[3]!, some b1, some b2, some bm, some h1, some h2, some hm1, some hm2]
      return (bm, prf)
  if fn.isConstOf ``Bool.casesOn && args.size == 4 then
    let mWhnf ← withTransparency .reducible (whnf args[1]!)
    if mWhnf.isConstOf ``Bool.false then return ← synthMetric k args[2]!
    if mWhnf.isConstOf ``Bool.true then return ← synthMetric k args[3]!
    let (b0, h0) ← synthMetric k args[2]!
    let (b1, h1) ← synthMetric k args[3]!
    return ← withLatestCtx do
      let astTy ← inferType ast
      let fLam ← withLocalDeclD `_x astTy fun x => do mkLambdaFVars #[x] (← k.mkAppOn x)
      let (bm, hm0, hm1) ← combineMax2 b0 b1
      let prf ← mkAppOptM ``metric_bool_casesOn_le #[some astTy, some fLam, some args[1]!,
        some args[2]!, some args[3]!, some b0, some b1, some bm, some h0, some h1, some hm0, some hm1]
      return (bm, prf)
  if fn.isConstOf ``Option.casesOn && args.size == 5 then
    let mWhnf ← withTransparency .reducible (whnf args[2]!)
    if mWhnf.isAppOf ``Option.none then return ← synthMetric k args[3]!
    if mWhnf.isAppOfArity ``Option.some 2 then return ← synthMetric k (mkApp args[4]! (mWhnf.getArg! 1)).headBeta
    let (b0, h0) ← synthMetric k args[3]!
    let (b1, h1) ← withBranchArity 1 args[4]! (synthMetric k)
    return ← withLatestCtx do
      let astTy ← inferType ast
      let fLam ← withLocalDeclD `_x astTy fun x => do mkLambdaFVars #[x] (← k.mkAppOn x)
      let (bm, hm0, hm1) ← combineMax2 b0 b1
      let prf ← mkAppOptM ``metric_option_casesOn_le #[some args[0]!, some astTy, some fLam,
        some args[2]!, some args[3]!, some args[4]!, some b0, some b1, some bm,
        some h0, some h1, some hm0, some hm1]
      return (bm, prf)
  if fn.isConstOf ``Sum.casesOn && args.size == 6 then
    let (b0, h0) ← withBranchArity 1 args[4]! (synthMetric k)
    let (b1, h1) ← withBranchArity 1 args[5]! (synthMetric k)
    return ← withLatestCtx do
      let astTy ← inferType ast
      let fLam ← withLocalDeclD `_x astTy fun x => do mkLambdaFVars #[x] (← k.mkAppOn x)
      let (bm, hm0, hm1) ← combineMax2 b0 b1
      let prf ← mkAppOptM ``metric_sum_casesOn_le #[some args[0]!, some args[1]!, some astTy,
        some fLam, some args[3]!, some args[4]!, some args[5]!, some b0, some b1, some bm,
        some h0, some h1, some hm0, some hm1]
      return (bm, prf)
  -- Generic finite enum / non-recursive inductive `casesOn` and `rec` handler (`Option.rec`, `Bool.rec`, `Party.casesOn`, etc.)
  if let some nm := fn.constName? then
    let sfx := nm.getString!
    if sfx == "casesOn" || sfx == "rec" then
      let isRec := sfx == "rec"
      let indName := nm.getPrefix
      if let some (.inductInfo indInfo) := (← getEnv).find? indName then
        let numParams := indInfo.numParams
        let numIndices := indInfo.numIndices
        let numMinors := indInfo.ctors.length
        if (!isRec || !indInfo.isRec) && args.size == numParams + 1 + numIndices + 1 + numMinors &&
            numIndices == 0 && numMinors ≥ 1 then
          let majorIdx := if isRec then numParams + 1 + numMinors else numParams + 1
          let minorStart := if isRec then numParams + 1 else numParams + 2
          let major := args[majorIdx]!
          let majorWhnf ← withTransparency .reducible (whnf major)
          if majorWhnf != major then
            let ast' ← withTransparency .default (whnfCore (mkAppN fn (args.set! majorIdx majorWhnf)))
            if ast' != ast then
              return ← synthMetric k ast'
          let majorTy ← inferType major
          let env ← getEnv
          let mut branchRes : Array (Nat × Expr × Expr) := #[]
          for i in [:numMinors] do
            let minor := args[minorStart + i]!
            let ctorName := indInfo.ctors[i]!
            let numFields := match env.find? ctorName with
              | some (.ctorInfo ci) => ci.numFields
              | _ => 0
            let (b, hLam) ← withBranchArity numFields minor (synthMetric k)
            branchRes := branchRes.push (numFields, b, hLam)
          return ← withLatestCtx do
            let mut bm := branchRes[0]!.2.1
            let mut branchHles : Array Expr := #[mkApp (mkConst ``Nat.le_refl) bm]
            for i in [1:branchRes.size] do
              let bi := branchRes[i]!.2.1
              let (bm', hm1, hm2) ← combineMax2 bm bi
              if bm' == bm then
                branchHles := branchHles.push hm2
              else
                let mut updated : Array Expr := Array.mkEmpty (branchHles.size + 1)
                for hPrev in branchHles do
                  updated := updated.push (← mkAppM ``Nat.le_trans #[hPrev, hm1])
                updated := updated.push hm2
                branchHles := updated
              bm := bm'
            let motive ← withLocalDeclD `_v majorTy fun v => do
              let astV := mkAppN fn (args.set! majorIdx v)
              let prop ← mkAppM ``LE.le #[← k.mkAppOn astV, bm]
              mkLambdaFVars #[v] prop
            let mut prfMinors : Array Expr := #[]
            for i in [:branchRes.size] do
              let (numFields, b, hLam) := branchRes[i]!
              let hle ← match natLit? b, natLit? bm with
                | some nb, some nmVal => pure (mkBleRefl nb nmVal)
                | _, _ =>
                    if b == bm then pure (mkApp (mkConst ``Nat.le_refl) b)
                    else pure branchHles[i]!
              let mut cur := hLam
              let mut fvs : Array (FVarId × Name × Expr) := #[]
              for _ in [:numFields] do
                let fvId ← mkFreshFVarId
                fvs := fvs.push (fvId, cur.bindingName!, cur.bindingDomain!)
                cur := cur.bindingBody!.instantiate1 (mkFVar fvId)
              let h' ← withLCtx (fvs.foldl (init := ← getLCtx) fun lc (id, n, t) => lc.mkLocalDecl id n t)
                (← getLocalInstances) (mkAppM ``Nat.le_trans #[cur, hle])
              let mut hMinor := h'
              for (fvId, bName, bTy) in fvs.reverse do
                hMinor := Expr.lam bName bTy (hMinor.abstract #[mkFVar fvId]) .default
              prfMinors := prfMinors.push hMinor
            let lvls := fn.constLevels!
            let lvlsProp := if lvls.isEmpty then lvls else Level.zero :: lvls.tail!
            let mut prfArgs : Array Expr := args[:numParams].toArray
            prfArgs := prfArgs.push motive
            if isRec then
              prfArgs := prfArgs ++ prfMinors
              prfArgs := prfArgs.push major
            else
              prfArgs := prfArgs.push major
              prfArgs := prfArgs ++ prfMinors
            let prf := mkAppN (mkConst nm lvlsProp) prfArgs
            return (bm, prf)

  -- 3. Dispatch on `ReductionDsl.Expr` constructors
  let sp := k.specForNode
  let mkExprRes (isQF : Bool) (qfLem : Name) (projName : Name) (extraArg? : Option Expr)
      (children : Array Expr) (extraQFPrefix : Array Expr := #[]) : AstM (Expr × Expr) := do
    let (nc, hc) ← evalSpecField sp projName extraArg?
    let ek := k.toExprKind
    let qfAstArgs := extraQFPrefix ++ (match extraArg? with | some a => #[a] ++ children | none => children)
    match children.size with
    | 0 => return (nc, hc)
    | 1 =>
        let (n1, h1) ← synthMetric ek children[0]!
        withLatestCtx do
          let (ntot, hs) ← combineAdd2 nc n1
          let prf ←
            if isQF then
              let .exprQF hdr qOp spT spM hTM := ek | unreachable!
              let hE ← mkExprLeOfCompLe hTM
              mkAppQFLe qfLem hdr qOp spT spM hE qfAstArgs 3 #[hc, h1, hs]
            else
              mkAppM ``nat_add1_le #[hc, h1, hs]
          return (ntot, prf)
    | 2 =>
        let (n1, h1) ← synthMetric ek children[0]!
        let (n2, h2) ← synthMetric ek children[1]!
        withLatestCtx do
          let (ntot, hs) ← combineAdd3 nc n1 n2
          let prf ←
            if isQF then
              let .exprQF hdr qOp spT spM hTM := ek | unreachable!
              let hE ← mkExprLeOfCompLe hTM
              mkAppQFLe qfLem hdr qOp spT spM hE qfAstArgs 4 #[hc, h1, h2, hs]
            else
              mkAppM ``nat_add2_le #[hc, h1, h2, hs]
          return (ntot, prf)
    | 3 =>
        let (n1, h1) ← synthMetric ek children[0]!
        let (n2, h2) ← synthMetric ek children[1]!
        let (n3, h3) ← synthMetric ek children[2]!
        withLatestCtx do
          let (ntot, hs) ← combineAdd4 nc n1 n2 n3
          let prf ←
            if isQF then
              let .exprQF hdr qOp spT spM hTM := ek | unreachable!
              let hE ← mkExprLeOfCompLe hTM
              mkAppQFLe qfLem hdr qOp spT spM hE qfAstArgs 5 #[hc, h1, h2, h3, hs]
            else
              mkAppM ``nat_add3_le #[hc, h1, h2, h3, hs]
          return (ntot, prf)
    | _ => unreachable!

  let isExprQF := match k with | .exprQF _ _ _ _ _ => true | _ => false
  match fn.constName? with
  | some ``ReductionDsl.Expr.var => return ← evalSpecField sp ``AstCostSpec.cVar
  | some ``ReductionDsl.Expr.unit => return ← evalSpecField sp ``AstCostSpec.cUnit
  | some ``ReductionDsl.Expr.bool => return ← evalSpecField sp ``AstCostSpec.cBool
  | some ``ReductionDsl.Expr.nat => return ← evalSpecField sp ``AstCostSpec.cNat (some args[args.size - 1]!)
  | some ``ReductionDsl.Expr.none => return ← evalSpecField sp ``AstCostSpec.cNone
  | some ``ReductionDsl.Expr.nil => return ← evalSpecField sp ``AstCostSpec.cNil
  | some ``ReductionDsl.Expr.op =>
      return ← mkExprRes isExprQF ``astExprQF_op_le ``AstCostSpec.cOp (some args[args.size - 2]!) #[args[args.size - 1]!]
  | some ``ReductionDsl.Expr.not =>
      return ← mkExprRes isExprQF ``astExprQF_not_le ``AstCostSpec.cNot none #[args[args.size - 1]!]
  | some ``ReductionDsl.Expr.fst =>
      return ← mkExprRes isExprQF ``astExprQF_fst_le ``AstCostSpec.cFst none #[args[args.size - 1]!]
  | some ``ReductionDsl.Expr.snd =>
      return ← mkExprRes isExprQF ``astExprQF_snd_le ``AstCostSpec.cSnd none #[args[args.size - 1]!]
  | some ``ReductionDsl.Expr.inl =>
      return ← mkExprRes isExprQF ``astExprQF_inl_le ``AstCostSpec.cInl none #[args[args.size - 1]!]
        #[args[args.size - 3]!, args[args.size - 2]!]
  | some ``ReductionDsl.Expr.inr =>
      return ← mkExprRes isExprQF ``astExprQF_inr_le ``AstCostSpec.cInr none #[args[args.size - 1]!]
        #[args[args.size - 3]!, args[args.size - 2]!]
  | some ``ReductionDsl.Expr.some =>
      return ← mkExprRes isExprQF ``astExprQF_some_le ``AstCostSpec.cSome none #[args[args.size - 1]!]
  | some ``ReductionDsl.Expr.len =>
      return ← mkExprRes isExprQF ``astExprQF_len_le ``AstCostSpec.cLen none #[args[args.size - 1]!]
  | some ``ReductionDsl.Expr.tconst =>
      return ← mkExprRes isExprQF ``astExprQF_tconst_le ``AstCostSpec.cTconst none #[args[args.size - 1]!]
  | some ``ReductionDsl.Expr.mulK =>
      return ← mkExprRes isExprQF ``astExprQF_mulK_le ``AstCostSpec.cMulK (some args[args.size - 2]!) #[args[args.size - 1]!]
  | some ``ReductionDsl.Expr.divK =>
      return ← mkExprRes isExprQF ``astExprQF_divK_le ``AstCostSpec.cDivK (some args[args.size - 2]!) #[args[args.size - 1]!]
  | some ``ReductionDsl.Expr.modK =>
      return ← mkExprRes isExprQF ``astExprQF_modK_le ``AstCostSpec.cModK (some args[args.size - 2]!) #[args[args.size - 1]!]
  | some ``ReductionDsl.Expr.add =>
      return ← mkExprRes isExprQF ``astExprQF_add_le ``AstCostSpec.cAdd none #[args[args.size - 2]!, args[args.size - 1]!]
  | some ``ReductionDsl.Expr.sub =>
      return ← mkExprRes isExprQF ``astExprQF_sub_le ``AstCostSpec.cSub none #[args[args.size - 2]!, args[args.size - 1]!]
  | some ``ReductionDsl.Expr.lt =>
      return ← mkExprRes isExprQF ``astExprQF_lt_le ``AstCostSpec.cLt none #[args[args.size - 2]!, args[args.size - 1]!]
  | some ``ReductionDsl.Expr.eqN =>
      return ← mkExprRes isExprQF ``astExprQF_eqN_le ``AstCostSpec.cEqN none #[args[args.size - 2]!, args[args.size - 1]!]
  | some ``ReductionDsl.Expr.and =>
      return ← mkExprRes isExprQF ``astExprQF_and_le ``AstCostSpec.cAnd none #[args[args.size - 2]!, args[args.size - 1]!]
  | some ``ReductionDsl.Expr.pair =>
      return ← mkExprRes isExprQF ``astExprQF_pair_le ``AstCostSpec.cPair none #[args[args.size - 2]!, args[args.size - 1]!]
  | some ``ReductionDsl.Expr.cons =>
      return ← mkExprRes isExprQF ``astExprQF_cons_le ``AstCostSpec.cCons none #[args[args.size - 2]!, args[args.size - 1]!]
  | some ``ReductionDsl.Expr.take =>
      return ← mkExprRes isExprQF ``astExprQF_take_le ``AstCostSpec.cTake none #[args[args.size - 2]!, args[args.size - 1]!]
  | some ``ReductionDsl.Expr.tget =>
      return ← mkExprRes isExprQF ``astExprQF_tget_le ``AstCostSpec.cTget none #[args[args.size - 2]!, args[args.size - 1]!]
  | some ``ReductionDsl.Expr.letE =>
      return ← mkExprRes isExprQF ``astExprQF_letE_le ``AstCostSpec.cLetE none #[args[args.size - 2]!, args[args.size - 1]!]
  | some ``ReductionDsl.Expr.appendL =>
      return ← mkExprRes isExprQF ``astExprQF_appendL_le ``AstCostSpec.cAppendL (some args[args.size - 3]!) #[args[args.size - 2]!, args[args.size - 1]!]
  | some ``ReductionDsl.Expr.findB =>
      if k.isWork then
        let kArg := args[args.size - 3]!; let l := args[args.size - 2]!; let p := args[args.size - 1]!
        let (nc, hc) ← evalSpecField sp ``AstCostSpec.cFindB (some kArg)
        let (nl, hl) ← synthMetric k.toExprKind l
        let (np, hp) ← synthMetric k.toExprKind p
        return ← withLatestCtx do
          let (ntot, hs) ← combineAdd2Mul nc nl kArg np
          return (ntot, ← mkAppM ``nat_add_mul_le #[hc, hl, hp, hs])
      else
        return ← mkExprRes isExprQF ``astExprQF_findB_le ``AstCostSpec.cFindB (some args[args.size - 3]!) #[args[args.size - 2]!, args[args.size - 1]!]
  | some ``ReductionDsl.Expr.anyB =>
      if k.isWork then
        let kArg := args[args.size - 3]!; let l := args[args.size - 2]!; let p := args[args.size - 1]!
        let (nc, hc) ← evalSpecField sp ``AstCostSpec.cAnyB (some kArg)
        let (nl, hl) ← synthMetric k.toExprKind l
        let (np, hp) ← synthMetric k.toExprKind p
        return ← withLatestCtx do
          let (ntot, hs) ← combineAdd2Mul nc nl kArg np
          return (ntot, ← mkAppM ``nat_add_mul_le #[hc, hl, hp, hs])
      else
        return ← mkExprRes isExprQF ``astExprQF_anyB_le ``AstCostSpec.cAnyB (some args[args.size - 3]!) #[args[args.size - 2]!, args[args.size - 1]!]
  | some ``ReductionDsl.Expr.mapB =>
      if k.isWork then
        let kArg := args[args.size - 3]!; let l := args[args.size - 2]!; let p := args[args.size - 1]!
        let (nc, hc) ← evalSpecField sp ``AstCostSpec.cMapB (some kArg)
        let (nl, hl) ← synthMetric k.toExprKind l
        let (np, hp) ← synthMetric k.toExprKind p
        return ← withLatestCtx do
          let (ntot, hs) ← combineAdd2Mul nc nl kArg np
          return (ntot, ← mkAppM ``nat_add_mul_le #[hc, hl, hp, hs])
      else
        return ← mkExprRes isExprQF ``astExprQF_mapB_le ``AstCostSpec.cMapB (some args[args.size - 3]!) #[args[args.size - 2]!, args[args.size - 1]!]
  | some ``ReductionDsl.Expr.ite =>
      if k.isWork then
        let (nc, hc) ← evalSpecField sp ``AstCostSpec.cIte
        let (ne, he) ← synthMetric k.toExprKind args[args.size - 3]!
        let (n1, h1) ← synthMetric k.toExprKind args[args.size - 2]!
        let (n2, h2) ← synthMetric k.toExprKind args[args.size - 1]!
        return ← withLatestCtx do
          let (nm, hm1, hm2) ← combineMax2 n1 n2
          let (ntot, hs) ← combineAdd3 nc ne nm
          return (ntot, ← mkAppM ``nat_add_max2_le #[hc, he, h1, h2, hm1, hm2, hs])
      else
        return ← mkExprRes isExprQF ``astExprQF_ite_le ``AstCostSpec.cIte none #[args[args.size - 3]!, args[args.size - 2]!, args[args.size - 1]!]
  | some ``ReductionDsl.Expr.caseOpt =>
      if k.isWork then
        let (nc, hc) ← evalSpecField sp ``AstCostSpec.cCaseOpt
        let (ne, he) ← synthMetric k.toExprKind args[args.size - 3]!
        let (n1, h1) ← synthMetric k.toExprKind args[args.size - 2]!
        let (n2, h2) ← synthMetric k.toExprKind args[args.size - 1]!
        return ← withLatestCtx do
          let (nm, hm1, hm2) ← combineMax2 n1 n2
          let (ntot, hs) ← combineAdd3 nc ne nm
          return (ntot, ← mkAppM ``nat_add_max2_le #[hc, he, h1, h2, hm1, hm2, hs])
      else
        return ← mkExprRes isExprQF ``astExprQF_caseOpt_le ``AstCostSpec.cCaseOpt none #[args[args.size - 3]!, args[args.size - 2]!, args[args.size - 1]!]
  | some ``ReductionDsl.Expr.caseSum =>
      if k.isWork then
        let (nc, hc) ← evalSpecField sp ``AstCostSpec.cCaseSum
        let (ne, he) ← synthMetric k.toExprKind args[args.size - 3]!
        let (n1, h1) ← synthMetric k.toExprKind args[args.size - 2]!
        let (n2, h2) ← synthMetric k.toExprKind args[args.size - 1]!
        return ← withLatestCtx do
          let (nm, hm1, hm2) ← combineMax2 n1 n2
          let (ntot, hs) ← combineAdd3 nc ne nm
          return (ntot, ← mkAppM ``nat_add_max2_le #[hc, he, h1, h2, hm1, hm2, hs])
      else
        return ← mkExprRes isExprQF ``astExprQF_caseSum_le ``AstCostSpec.cCaseSum none #[args[args.size - 3]!, args[args.size - 2]!, args[args.size - 1]!]
  | some ``ReductionDsl.Expr.tset =>
      return ← mkExprRes isExprQF ``astExprQF_tset_le ``AstCostSpec.cTset none #[args[args.size - 3]!, args[args.size - 2]!, args[args.size - 1]!]
  | some ``ReductionDsl.Expr.foldrB =>
      if k.isWork then
        let kArg := args[args.size - 4]!; let l := args[args.size - 3]!
        let z := args[args.size - 2]!; let f := args[args.size - 1]!
        let (nc, hc) ← evalSpecField sp ``AstCostSpec.cFoldrB (some kArg)
        let (nl, hl) ← synthMetric k.toExprKind l
        let (nz, hz) ← synthMetric k.toExprKind z
        let (nf, hf) ← synthMetric k.toExprKind f
        return ← withLatestCtx do
          let (ntot, hs) ← combineAdd3Mul nc nl nz kArg nf
          return (ntot, ← mkAppM ``nat_add2_mul_le #[hc, hl, hz, hf, hs])
      else
        return ← mkExprRes isExprQF ``astExprQF_foldrB_le ``AstCostSpec.cFoldrB (some args[args.size - 4]!) #[args[args.size - 3]!, args[args.size - 2]!, args[args.size - 1]!]

  -- 4. Dispatch on `ReductionDsl.Comp` constructors
  | some ``ReductionDsl.Comp.ret =>
      let (nc, hc) ← evalSpecField sp ``AstCostSpec.cRet
      let (ne, he) ← synthMetric k.toExprKind args[args.size - 1]!
      return ← withLatestCtx do
        let (ntot, hs) ← combineAdd2 nc ne
        return (ntot, ← mkAppM ``nat_add1_le #[hc, he, hs])
  | some ``ReductionDsl.Comp.bind =>
      let (nc, hc) ← evalSpecField sp ``AstCostSpec.cBind
      let (n1, h1) ← synthMetric k args[args.size - 2]!
      let (n2, h2) ← synthMetric k args[args.size - 1]!
      return ← withLatestCtx do
        let (ntot, hs) ← combineAdd3 nc n1 n2
        return (ntot, ← mkAppM ``nat_add2_le #[hc, h1, h2, hs])
  | some ``ReductionDsl.Comp.sample =>
      let (nc, hc) ← evalSpecField sp ``AstCostSpec.cSample (some args[args.size - 2]!)
      let (ne, he) ← synthMetric k.toExprKind args[args.size - 1]!
      return ← withLatestCtx do
        let (ntot, hs) ← combineAdd2 nc ne
        return (ntot, ← mkAppM ``nat_add1_le #[hc, he, hs])
  | some ``ReductionDsl.Comp.query =>
      let (nc, hc) ← evalSpecField sp ``AstCostSpec.cQuery (some args[args.size - 2]!)
      let (ne, he) ← synthMetric k.toExprKind args[args.size - 1]!
      return ← withLatestCtx do
        let (ntot, hs) ← combineAdd2 nc ne
        return (ntot, ← mkAppM ``nat_add1_le #[hc, he, hs])
  | some ``ReductionDsl.Comp.ite =>
      let e := args[args.size - 3]!; let c1 := args[args.size - 2]!; let c2 := args[args.size - 1]!
      let (n1, h1) ← synthMetric k c1
      let (n2, h2) ← synthMetric k c2
      match k with
      | .compQF hdr qOp spT spM hTM =>
          if let some hqf ← synthQFreeTyped hdr[0]! hdr[1]! qOp e then
            let (nk, hk) ← evalSpecField spT ``AstCostSpec.cCIte
            let (ne, he) ← synthMetric (.exprM hdr spT) e
            return ← withLatestCtx do
              let (ntot, hs) ← combineAdd4 nk ne n1 n2
              return (ntot, ← mkAppQF ``astCompQF_ite_true_le hdr qOp spT spM #[e, c1, c2] 5 #[hqf, hk, he, h1, h2, hs])
          else
            let (nk, hk) ← evalSpecField spM ``AstCostSpec.cCIte
            let (ne, he) ← synthMetric k.toExprKind e
            return ← withLatestCtx do
              let (ntot, hs) ← combineAdd4 nk ne n1 n2
              return (ntot, ← mkAppQFLe ``astCompQF_ite_le hdr qOp spT spM hTM #[e, c1, c2] 5 #[hk, he, h1, h2, hs])
      | .compW _ _ =>
          let (nk, hk) ← evalSpecField sp ``AstCostSpec.cCIte
          let (ne, he) ← synthMetric k.toExprKind e
          return ← withLatestCtx do
            let (nm, hm1, hm2) ← combineMax2 n1 n2
            let (ntot, hs) ← combineAdd3 nk ne nm
            return (ntot, ← mkAppM ``nat_add_max2_le #[hk, he, h1, h2, hm1, hm2, hs])
      | _ =>
          let (nk, hk) ← evalSpecField sp ``AstCostSpec.cCIte
          let (ne, he) ← synthMetric k.toExprKind e
          return ← withLatestCtx do
            let (ntot, hs) ← combineAdd4 nk ne n1 n2
            return (ntot, ← mkAppM ``nat_add3_le #[hk, he, h1, h2, hs])
  | some ``ReductionDsl.Comp.caseOpt =>
      let e := args[args.size - 3]!; let c1 := args[args.size - 2]!; let c2 := args[args.size - 1]!
      let (n1, h1) ← synthMetric k c1
      let (n2, h2) ← synthMetric k c2
      match k with
      | .compQF hdr qOp spT spM hTM =>
          if let some hqf ← synthQFreeTyped hdr[0]! hdr[1]! qOp e then
            let (nk, hk) ← evalSpecField spT ``AstCostSpec.cCCaseOpt
            let (ne, he) ← synthMetric (.exprM hdr spT) e
            return ← withLatestCtx do
              let (ntot, hs) ← combineAdd4 nk ne n1 n2
              return (ntot, ← mkAppQF ``astCompQF_caseOpt_true_le hdr qOp spT spM #[e, c1, c2] 5 #[hqf, hk, he, h1, h2, hs])
          else
            let (nk, hk) ← evalSpecField spM ``AstCostSpec.cCCaseOpt
            let (ne, he) ← synthMetric k.toExprKind e
            return ← withLatestCtx do
              let (ntot, hs) ← combineAdd4 nk ne n1 n2
              return (ntot, ← mkAppQFLe ``astCompQF_caseOpt_le hdr qOp spT spM hTM #[e, c1, c2] 5 #[hk, he, h1, h2, hs])
      | .compW _ _ =>
          let (nk, hk) ← evalSpecField sp ``AstCostSpec.cCCaseOpt
          let (ne, he) ← synthMetric k.toExprKind e
          return ← withLatestCtx do
            let (nm, hm1, hm2) ← combineMax2 n1 n2
            let (ntot, hs) ← combineAdd3 nk ne nm
            return (ntot, ← mkAppM ``nat_add_max2_le #[hk, he, h1, h2, hm1, hm2, hs])
      | _ =>
          let (nk, hk) ← evalSpecField sp ``AstCostSpec.cCCaseOpt
          let (ne, he) ← synthMetric k.toExprKind e
          return ← withLatestCtx do
            let (ntot, hs) ← combineAdd4 nk ne n1 n2
            return (ntot, ← mkAppM ``nat_add3_le #[hk, he, h1, h2, hs])
  | some ``ReductionDsl.Comp.caseSum =>
      let e := args[args.size - 3]!; let c1 := args[args.size - 2]!; let c2 := args[args.size - 1]!
      let (n1, h1) ← synthMetric k c1
      let (n2, h2) ← synthMetric k c2
      match k with
      | .compQF hdr qOp spT spM hTM =>
          if let some hqf ← synthQFreeTyped hdr[0]! hdr[1]! qOp e then
            let (nk, hk) ← evalSpecField spT ``AstCostSpec.cCCaseSum
            let (ne, he) ← synthMetric (.exprM hdr spT) e
            return ← withLatestCtx do
              let (ntot, hs) ← combineAdd4 nk ne n1 n2
              return (ntot, ← mkAppQF ``astCompQF_caseSum_true_le hdr qOp spT spM #[e, c1, c2] 5 #[hqf, hk, he, h1, h2, hs])
          else
            let (nk, hk) ← evalSpecField spM ``AstCostSpec.cCCaseSum
            let (ne, he) ← synthMetric k.toExprKind e
            return ← withLatestCtx do
              let (ntot, hs) ← combineAdd4 nk ne n1 n2
              return (ntot, ← mkAppQFLe ``astCompQF_caseSum_le hdr qOp spT spM hTM #[e, c1, c2] 5 #[hk, he, h1, h2, hs])
      | .compW _ _ =>
          let (nk, hk) ← evalSpecField sp ``AstCostSpec.cCCaseSum
          let (ne, he) ← synthMetric k.toExprKind e
          return ← withLatestCtx do
            let (nm, hm1, hm2) ← combineMax2 n1 n2
            let (ntot, hs) ← combineAdd3 nk ne nm
            return (ntot, ← mkAppM ``nat_add_max2_le #[hk, he, h1, h2, hm1, hm2, hs])
      | _ =>
          let (nk, hk) ← evalSpecField sp ``AstCostSpec.cCCaseSum
          let (ne, he) ← synthMetric k.toExprKind e
          return ← withLatestCtx do
            let (ntot, hs) ← combineAdd4 nk ne n1 n2
            return (ntot, ← mkAppM ``nat_add3_le #[hk, he, h1, h2, hs])
  | some ``ReductionDsl.Comp.iter
  | some ``ReductionDsl.Comp.findM
  | some ``ReductionDsl.Comp.anyM
  | some ``ReductionDsl.Comp.mapM =>
      let kArg := args[args.size - 3]!; let e := args[args.size - 2]!; let b := args[args.size - 1]!
      let (projNm, trueLem, genLem) := match fn.constName! with
        | ``ReductionDsl.Comp.iter => (``AstCostSpec.cIter, ``astCompQF_iter_true_le, ``astCompQF_iter_le)
        | ``ReductionDsl.Comp.findM => (``AstCostSpec.cFindM, ``astCompQF_findM_true_le, ``astCompQF_findM_le)
        | ``ReductionDsl.Comp.anyM => (``AstCostSpec.cAnyM, ``astCompQF_anyM_true_le, ``astCompQF_anyM_le)
        | _ => (``AstCostSpec.cMapM, ``astCompQF_mapM_true_le, ``astCompQF_mapM_le)
      let (nb, hb) ← synthMetric k b
      match k with
      | .compQF hdr qOp spT spM hTM =>
          if let some hqf ← synthQFreeTyped hdr[0]! hdr[1]! qOp e then
            let (nk, hk) ← evalSpecField spT projNm (some kArg)
            let (ne, he) ← synthMetric (.exprM hdr spT) e
            return ← withLatestCtx do
              let (ntot, hs) ← combineAdd3 nk ne nb
              return (ntot, ← mkAppQF trueLem hdr qOp spT spM #[kArg, e, b] 4 #[hqf, hk, he, hb, hs])
          else
            let (nk, hk) ← evalSpecField spM projNm (some kArg)
            let (ne, he) ← synthMetric k.toExprKind e
            return ← withLatestCtx do
              let (ntot, hs) ← combineAdd3 nk ne nb
              return (ntot, ← mkAppQFLe genLem hdr qOp spT spM hTM #[kArg, e, b] 4 #[hk, he, hb, hs])
      | .compW _ _ =>
          let (nk, hk) ← evalSpecField sp projNm (some kArg)
          let (ne, he) ← synthMetric k.toExprKind e
          return ← withLatestCtx do
            let (ntot, hs) ← combineAdd2Mul nk ne kArg nb
            return (ntot, ← mkAppM ``nat_add_mul_le #[hk, he, hb, hs])
      | _ =>
          let (nk, hk) ← evalSpecField sp projNm (some kArg)
          let (ne, he) ← synthMetric k.toExprKind e
          return ← withLatestCtx do
            let (ntot, hs) ← combineAdd3 nk ne nb
            return (ntot, ← mkAppM ``nat_add2_le #[hk, he, hb, hs])
  | some ``ReductionDsl.Comp.consumeFirstM =>
      let kArg := args[args.size - 4]!; let l := args[args.size - 3]!
      let p := args[args.size - 2]!; let mk := args[args.size - 1]!
      let (np, hp) ← synthMetric k p
      match k with
      | .compQF hdr qOp spT spM hTM =>
          match (← synthQFreeTyped hdr[0]! hdr[1]! qOp l), (← synthQFreeTyped hdr[0]! hdr[1]! qOp mk) with
          | some hql, some hqm =>
              let (nk, hk) ← evalSpecField spT ``AstCostSpec.cConsumeFirstM (some kArg)
              let (nl, hl) ← synthMetric (.exprM hdr spT) l
              let (nm, hm) ← synthMetric (.exprM hdr spT) mk
              return ← withLatestCtx do
                let (ntot, hs) ← combineAdd4 nk nl np nm
                return (ntot, ← mkAppQF ``astCompQF_consumeFirstM_true_le hdr qOp spT spM #[kArg, l, p, mk] 5 #[hql, hqm, hk, hl, hp, hm, hs])
          | _, _ =>
              let (nk, hk) ← evalSpecField spM ``AstCostSpec.cConsumeFirstM (some kArg)
              let (nl, hl) ← synthMetric k.toExprKind l
              let (nm, hm) ← synthMetric k.toExprKind mk
              return ← withLatestCtx do
                let (ntot, hs) ← combineAdd4 nk nl np nm
                return (ntot, ← mkAppQFLe ``astCompQF_consumeFirstM_le hdr qOp spT spM hTM #[kArg, l, p, mk] 5 #[hk, hl, hp, hm, hs])
      | .compW _ _ =>
          let (nk, hk) ← evalSpecField sp ``AstCostSpec.cConsumeFirstM (some kArg)
          let (nl, hl) ← synthMetric k.toExprKind l
          let (nm, hm) ← synthMetric k.toExprKind mk
          return ← withLatestCtx do
            let (ntot, hs) ← combineAdd2MulAdd nk nl kArg np nm
            return (ntot, ← mkAppM ``nat_add_mul_add_le #[hk, hl, hp, hm, hs])
      | _ =>
          let (nk, hk) ← evalSpecField sp ``AstCostSpec.cConsumeFirstM (some kArg)
          let (nl, hl) ← synthMetric k.toExprKind l
          let (nm, hm) ← synthMetric k.toExprKind mk
          return ← withLatestCtx do
            let (ntot, hs) ← combineAdd4 nk nl np nm
            return (ntot, ← mkAppM ``nat_add3_le #[hk, hl, hp, hm, hs])
  | some ``ReductionDsl.Comp.foldM =>
      let kArg := args[args.size - 4]!; let l := args[args.size - 3]!
      let z := args[args.size - 2]!; let f := args[args.size - 1]!
      let (nf, hf) ← synthMetric k f
      match k with
      | .compQF hdr qOp spT spM hTM =>
          match (← synthQFreeTyped hdr[0]! hdr[1]! qOp l), (← synthQFreeTyped hdr[0]! hdr[1]! qOp z) with
          | some hql, some hqz =>
              let (nk, hk) ← evalSpecField spT ``AstCostSpec.cFoldM (some kArg)
              let (nl, hl) ← synthMetric (.exprM hdr spT) l
              let (nz, hz) ← synthMetric (.exprM hdr spT) z
              return ← withLatestCtx do
                let (ntot, hs) ← combineAdd4 nk nl nz nf
                return (ntot, ← mkAppQF ``astCompQF_foldM_true_le hdr qOp spT spM #[kArg, l, z, f] 5 #[hql, hqz, hk, hl, hz, hf, hs])
          | _, _ =>
              let (nk, hk) ← evalSpecField spM ``AstCostSpec.cFoldM (some kArg)
              let (nl, hl) ← synthMetric k.toExprKind l
              let (nz, hz) ← synthMetric k.toExprKind z
              return ← withLatestCtx do
                let (ntot, hs) ← combineAdd4 nk nl nz nf
                return (ntot, ← mkAppQFLe ``astCompQF_foldM_le hdr qOp spT spM hTM #[kArg, l, z, f] 5 #[hk, hl, hz, hf, hs])
      | .compW _ _ =>
          let (nk, hk) ← evalSpecField sp ``AstCostSpec.cFoldM (some kArg)
          let (nl, hl) ← synthMetric k.toExprKind l
          let (nz, hz) ← synthMetric k.toExprKind z
          return ← withLatestCtx do
            let (ntot, hs) ← combineAdd3Mul nk nl nz kArg nf
            return (ntot, ← mkAppM ``nat_add2_mul_le #[hk, hl, hz, hf, hs])
      | _ =>
          let (nk, hk) ← evalSpecField sp ``AstCostSpec.cFoldM (some kArg)
          let (nl, hl) ← synthMetric k.toExprKind l
          let (nz, hz) ← synthMetric k.toExprKind z
          return ← withLatestCtx do
            let (ntot, hs) ← combineAdd4 nk nl nz nf
            return (ntot, ← mkAppM ``nat_add3_le #[hk, hl, hz, hf, hs])
  | _ =>
      -- 5. Try unfolding ONE step and DAG-memoizing non-trivial helpers!
      if let some ast' ← unfoldHeadOne? ast then
        let v0 := (← get).visitCount
        let (b, prf) ← synthMetric k ast'
        let v1 := (← get).visitCount
        return ← withLatestCtx do
          if v1 - v0 ≥ 32 && (← canHoist ast) then
            let mApp ← k.mkAppOn ast
            let prop ← mkAppM ``LE.le #[mApp, b]
            let fv ← hoistProof prop prf
            modify fun s => { s with memo := s.memo.insert key (b, fv) }
            return (b, fv)
          return (b, prf)
      -- 6. Opaque leaf (e.g., free `Expr`/`Comp` parameter): return symbolic `M ast ≤ M ast`
      let mApp ← k.mkAppOn ast
      return (mApp, mkApp (mkConst ``Nat.le_refl) mApp)

/-! ## §5. Goal Recognition, Sum Splitting & User-Facing Tactics -/

/-- Find a `CompLe` or `ExprLe` proof in local context or synthesize `tightLenSpec_compLe_macroLenSpec`. -/
meta def findLeProof (spT spM : Expr) : MetaM (Option Expr) := do
  let lctx ← getLCtx
  let tgtComp ← mkAppM ``AstCostSpec.CompLe #[spT, spM]
  let tgtExpr ← mkAppM ``AstCostSpec.ExprLe #[spT, spM]
  for d in lctx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if (← isDefEq ty tgtComp) || (← isDefEq ty tgtExpr) then
      return some d.toExpr
  return none

/-- Resolve an optional user-supplied `CompLe` / `ExprLe` (or `∀ o, opL o ≤ opW o`) proof. -/
meta def resolveLeProof (spT spM : Expr) (hTMOpt : Option Expr) : MetaM Expr := do
  match hTMOpt with
  | some h =>
      let ty ← inferType h
      if ty.isAppOf ``AstCostSpec.CompLe || ty.isAppOf ``AstCostSpec.ExprLe then
        return h
      -- Allow passing `hop : ∀ o, opL o ≤ opW o` directly for `tightLenSpec_compLe_macroLenSpec`!
      let spT' ← withTransparency .reducible (whnf spT)
      let spM' ← withTransparency .reducible (whnf spM)
      if spT'.isAppOf ``tightLenSpec && spM'.isAppOf ``macroLenSpec then
        let aT := spT'.getAppArgs
        let aM := spM'.getAppArgs
        if aT.size == 8 && aM.size == 8 then
          let lvls := spT'.getAppFn.constLevels!
          let hWrapped := mkAppN (mkConst ``tightLenSpec_compLe_macroLenSpec lvls)
            #[aT[0]!, aT[1]!, aT[2]!, aT[3]!, aT[4]!, aT[5]!, aM[5]!, aT[6]!, aM[6]!, aT[7]!, aM[7]!, h]
          return hWrapped
      let tgt ← mkAppM ``AstCostSpec.CompLe #[spT, spM]
      let hWrapped ← mkAppM ``tightLenSpec_compLe_macroLenSpec #[h]
      if ← isDefEq (← inferType hWrapped) tgt then
        return hWrapped
      throwError "auto_ast: provided proof has type{indentD ty}\nexpected `AstCostSpec.CompLe` or `∀ o, opL o ≤ opW o` for{indentD tgt}"
  | none =>
      match ← findLeProof spT spM with
      | some h => return h
      | none => throwError "auto_ast: need `AstCostSpec.CompLe` or `∀ o, opL o ≤ opW o` proof (pass `auto_ast [h]`)"

/-- Recognize a metric application `astExprM` / `astCompM` / `astExprQF` / `astCompQF` on `lhs`. -/
meta def parseMetricApp (lhs : Expr) (hTMOpt : Option Expr) : MetaM (Option (MetricKind × Expr)) := do
  let lhs := lhs.consumeMData
  let fn := lhs.getAppFn
  let args := lhs.getAppArgs
  if fn.isConstOf ``astExprM && args.size ≥ 9 then
    return some (.exprM args[0:5].toArray args[5]!, args[args.size - 1]!)
  if fn.isConstOf ``astCompM && args.size ≥ 9 then
    return some (.compM args[0:5].toArray args[5]!, args[args.size - 1]!)
  if fn.isConstOf ``astExprQF && args.size ≥ 11 then
    let hdr := args[0:5].toArray
    let qOp := args[5]!; let spT := args[6]!; let spM := args[7]!
    let hTM ← resolveLeProof spT spM hTMOpt
    return some (.exprQF hdr qOp spT spM hTM, args[args.size - 1]!)
  if fn.isConstOf ``astCompQF && args.size ≥ 11 then
    let hdr := args[0:5].toArray
    let qOp := args[5]!; let spT := args[6]!; let spM := args[7]!
    let hTM ← resolveLeProof spT spM hTMOpt
    return some (.compQF hdr qOp spT spM hTM, args[args.size - 1]!)
  if fn.isConstOf ``astExprW && args.size ≥ 9 then
    return some (.exprW args[0:5].toArray args[5]!, args[args.size - 1]!)
  if fn.isConstOf ``astCompW && args.size ≥ 9 then
    return some (.compW args[0:5].toArray args[5]!, args[args.size - 1]!)
  return none

/-- Synthesize a bound `(b, prf : lhs ≤ b)` for either a single metric app or a sum of metric apps. -/
meta partial def synthLhs (lhs : Expr) (hTMOpt : Option Expr) : AstM (Expr × Expr) := withLatestCtx do
  let lhs := lhs.consumeMData
  -- Handle `a + b`
  if lhs.isAppOfArity ``HAdd.hAdd 6 then
    let a := lhs.getArg! 4
    let b := lhs.getArg! 5
    let (na, ha) ← synthLhs a hTMOpt
    let (nb, hb) ← synthLhs b hTMOpt
    return ← withLatestCtx do
      let (ntot, hs) ← combineAdd2 na nb
      let prf ← mkAppM ``Nat.le_trans #[← mkAppM ``Nat.add_le_add #[ha, hb], hs]
      return (ntot, prf)
  -- Handle `k * a`
  if lhs.isAppOfArity ``HMul.hMul 6 then
    let kExpr := lhs.getArg! 4
    let a := lhs.getArg! 5
    let (na, ha) ← synthLhs a hTMOpt
    return ← withLatestCtx do
      let prf0 ← mkAppM ``Nat.mul_le_mul_left #[kExpr, ha]
      match (← whnfNatLit? kExpr), natLit? na with
      | some kv, some nv =>
          let lit := mkRawNatLit (kv * nv)
          let prf ← mkAppM ``Nat.le_trans #[prf0, mkApp (mkConst ``Nat.le_refl) lit]
          return (lit, prf)
      | _, _ =>
          return (← mkAppM ``HMul.hMul #[kExpr, na], prf0)
  if let some (mk, ast) ← parseMetricApp lhs hTMOpt then
    return ← synthMetric mk ast
  -- Numeric literal or opaque Nat term
  if let some n ← whnfNatLit? lhs then
    let lit := mkRawNatLit n
    return (lit, mkApp (mkConst ``Nat.le_refl) lit)
  return (lhs, mkApp (mkConst ``Nat.le_refl) lhs)

/-- Extract the AST head constant name from a metric LHS like `astExprM ... (head ...)`. -/
meta def metricAstHead? (lhs : Expr) : Option Name :=
  let fn := lhs.getAppFn
  let args := lhs.getAppArgs
  if (fn.isConstOf ``astExprM || fn.isConstOf ``astCompM ||
      fn.isConstOf ``astExprW || fn.isConstOf ``astCompW) && args.size ≥ 9 then
    args[args.size - 1]!.consumeMData.getAppFn.constName?
  else if (fn.isConstOf ``astExprQF || fn.isConstOf ``astCompQF) && args.size ≥ 11 then
    args[args.size - 1]!.consumeMData.getAppFn.constName?
  else
    none

/-- Collect local hypotheses `M e ≤ b`, `M e = b`, `∀ ..., M (head ...) ≤/= b`, `exprQFree qOp e = true` into `AstState`. -/
meta def initAstState (g : MVarId) : MetaM AstState := do
  let lctx ← getLCtx
  let mut lb : Std.HashMap Expr (Expr × Expr) := {}
  let mut lpb : Std.HashMap Name (Array (Expr × Bool)) := {}
  let mut lqf : Std.HashMap Expr Expr := {}
  for d in lctx do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    if ty.isForall then
      let mut body := ty
      while body.isForall do
        body := body.bindingBody!.consumeMData
      if body.isAppOfArity ``LE.le 4 then
        if let some hNm := metricAstHead? (body.getArg! 2) then
          lpb := lpb.insert hNm ((lpb.getD hNm #[]).push (d.toExpr, false))
      else if body.isAppOfArity ``Eq 3 then
        if let some hNm := metricAstHead? (body.getArg! 1) then
          lpb := lpb.insert hNm ((lpb.getD hNm #[]).push (d.toExpr, true))
    else if ty.isAppOfArity ``LE.le 4 then
      let lhs := ty.getArg! 2
      let rhs := ty.getArg! 3
      lb := lb.insert lhs (rhs, d.toExpr)
    else if ty.isAppOfArity ``Eq 3 then
      let lhs := ty.getArg! 1
      let rhs := ty.getArg! 2
      if rhs.isConstOf ``Bool.true && lhs.isAppOf ``exprQFree then
        let ast := lhs.getAppArgs[lhs.getAppArgs.size - 1]!
        lqf := lqf.insert ast d.toExpr
      else if (← inferType lhs).isConstOf ``Nat then
        let hle ← mkAppM ``Nat.le_of_eq #[d.toExpr]
        lb := lb.insert lhs (rhs, hle)
  return { goal := g, hoistLCtx := lctx, localBounds := lb, localPolyBounds := lpb, localQF := lqf }

/-- Normalize raw Nat literals (`Expr.lit`) and Peano `Nat.add`/`Nat.succ` back to `+`/`OfNat`
for `omega` (100% definitionally equal to the input `Expr`). -/
meta partial def normForOmega (e : Expr) : MetaM Expr := do
  match e.consumeMData with
  | .lit (.natVal n) => return mkNatLit n
  | e' =>
      if e'.isAppOfArity ``Nat.succ 1 then
        let a ← normForOmega (e'.getArg! 0)
        return ← mkAppM ``HAdd.hAdd #[a, mkNatLit 1]
      if e'.isAppOfArity ``Nat.add 2 then
        let a ← normForOmega (e'.getArg! 0)
        let b ← normForOmega (e'.getArg! 1)
        return ← mkAppM ``HAdd.hAdd #[a, b]
      if e'.isAppOfArity ``Nat.mul 2 then
        let a ← normForOmega (e'.getArg! 0)
        let b ← normForOmega (e'.getArg! 1)
        return ← mkAppM ``HMul.hMul #[a, b]
      if e'.isAppOfArity ``HAdd.hAdd 6 then
        let a ← normForOmega (e'.getArg! 4)
        let b ← normForOmega (e'.getArg! 5)
        return ← mkAppM ``HAdd.hAdd #[a, b]
      if e'.isAppOfArity ``HMul.hMul 6 then
        let a ← normForOmega (e'.getArg! 4)
        let b ← normForOmega (e'.getArg! 5)
        return ← mkAppM ``HMul.hMul #[a, b]
      if e'.isAppOfArity ``Max.max 4 then
        let a ← normForOmega (e'.getArg! 2)
        let b ← normForOmega (e'.getArg! 3)
        return ← mkAppM ``Max.max #[a, b]
      return e'

/-- Close a goal `astExprM/astCompM/astExprQF/astCompQF ... ≤ rhs` (or `= 0` or `exprQFree ... = true`). -/
meta partial def runAutoAst (hTMOpt : Option Expr) : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let ty0 := (← instantiateMVars (← g.getType)).consumeMData
    let ty ← if ty0.isAppOfArity ``LE.le 4 || ty0.isAppOfArity ``Eq 3 then pure ty0 else pure (← whnfR ty0).consumeMData
    -- Case A: `exprQFree qOp e = true`
    if ty.isAppOfArity ``Eq 3 && (ty.getArg! 2).isConstOf ``Bool.true &&
        (ty.getArg! 1).isAppOf ``exprQFree then
      let lhs := ty.getArg! 1
      let args := lhs.getAppArgs
      let S := args[0]!; let O := args[1]!; let qOp := args[2]!
      let e := args[args.size - 1]!
      let st0 ← initAstState g
      let (res, st) ← (synthQFreeTyped S O qOp e).run st0
      match res with
      | some prf =>
          g.assign (wrapHoisted st.hoisted prf)
          setGoals []
          return
      | none => throwError "auto_qfree: expression is not provably qFree:{indentD e}"
    -- Case B: `lhs = 0` -> reduce to `lhs ≤ 0` via `Nat.eq_zero_of_le_zero`
    if ty.isAppOfArity ``Eq 3 then
      if let some 0 ← whnfNatLit? (ty.getArg! 2) then
        let [g'] ← g.apply (mkConst ``Nat.eq_zero_of_le_zero) |
          throwError "auto_ast: failed to apply `Nat.eq_zero_of_le_zero`"
        setGoals [g']
        runAutoAst hTMOpt
        return
    -- Case C: `lhs ≤ rhs`
    unless ty.isAppOfArity ``LE.le 4 do
      throwError "auto_ast: expected a `≤` (or `= 0` / `exprQFree ... = true`) goal, got:{indentD ty}"
    let lhs := ty.getArg! 2
    let rhs := ty.getArg! 3
    let st0 ← initAstState g
    let ((b, prf), st) ← (synthLhs lhs hTMOpt).run st0
    -- Try O(1) GMP closure if both `b` and `rhs` are Nat literals!
    let closed ← withLCtx st.hoistLCtx (← getLocalInstances) do
      match (← whnfNatLit? b), (← whnfNatLit? rhs) with
      | some nb, some nr =>
          if nb ≤ nr then
            let hle := mkBleRefl nb nr
            let fullInner ← mkAppM ``Nat.le_trans #[prf, hle]
            g.assign (wrapHoisted st.hoisted fullInner)
            return true
          else
            throwError "auto_ast: synthesized bound {nb} exceeds target {nr}"
      | _, _ => return false
    if closed then
      setGoals []
      return
    -- Symbolic top-level arithmetic: normalize raw literals/Peano ops & discharge via `omega`!
    let bNorm ← normForOmega b
    let remTy ← mkAppM ``LE.le #[bNorm, rhs]
    let m ← mkFreshExprSyntheticOpaqueMVar remTy
    let fullInner ← withLCtx st.hoistLCtx (← getLocalInstances) (mkAppM ``Nat.le_trans #[prf, m])
    g.assign (wrapHoisted st.hoisted fullInner)
    setGoals [m.mvarId!]
    try
      evalTactic (← `(tactic| omega))
    catch ex =>
      throwError "auto_ast: synthesized bound `{bNorm}` did not close `{bNorm} ≤ {rhs}` via `omega`:\n{ex.toMessageData}"

/-- `auto_ast`: O(|DAG|) static AST metric prover for `astExprM`, `astCompM`, `astExprQF`,
`astCompQF`, sums thereof, `= 0` goals, and `exprQFree ... = true`. -/
syntax (name := autoAstTac) "auto_ast" (ppSpace "[" term "]")? : tactic

elab_rules : tactic
  | `(tactic| auto_ast) => runAutoAst none
  | `(tactic| auto_ast [$h:term]) => do
      let hExpr ← elabTerm h none
      runAutoAst (some hExpr)

end Computational.Proofs.WordRAM.Compile.Auto.AstTactic
