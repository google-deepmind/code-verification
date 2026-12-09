/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Mathlib.Data.Nat.Log
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Elab.Tactic.ElabTerm
public meta import Lean.Elab.Tactic.Omega

/-!
# Linear-Time Monotone Upper-Bound Synthesizer (`rdsl_ub` / `rdsl_ub_step`)

Synthesizes a compositional `Nat` upper bound `lhs ≤ ub` in a single linear pass over a
`ReductionDsl` measure expression (`Expr.cost`, `Comp.cost`, `Expr.size`, `Comp.size`,
`atomicExprDescBits`, `atomicCompDescBits`, `exprSizeW`, `compSizeW`, `exprExcessUB`,
`compExcessUB`, etc.) without exponential `simp`, `whnf`, or manual `generalize` boilerplate.

Usage:
- `rdsl_ub_step [def₁, def₂, ...] using [le_thm₁, eq_thm₂, ...]`:
  reduces a goal `⊢ lhs ≤ rhs` to `⊢ ub ≤ rhs` by recursively applying user `≤`/`=` lemmas
  (matching at reducible transparency before unfolding), 1-step structural equation reductions
  of measure functions, constant-folding concrete `Nat` arithmetic and `bits` numerals, and
  monotone `Nat` combinators (`+`, `*`, `max`, `ite`, `succ`).
- `rdsl_ub [def₁, def₂, ...] using [le_thm₁, eq_thm₂, ...]`:
  runs `rdsl_ub_step` and discharges the resulting linear `Nat` inequality with `omega`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Tactics.RdslBoundTactic

theorem nat_le_of_eq_le {a b c : Nat} (h1 : a = b) (h2 : b ≤ c) : a ≤ c :=
  h1 ▸ h2

theorem nat_max_le_max {a a' b b' : Nat} (ha : a ≤ a') (hb : b ≤ b') :
    max a b ≤ max a' b' :=
  Nat.max_le.mpr ⟨Nat.le_trans ha (Nat.le_max_left a' b'), Nat.le_trans hb (Nat.le_max_right a' b')⟩

theorem nat_ite_le_ite {c : Prop} [Decidable c] {a a' b b' : Nat}
    (ha : a ≤ a') (hb : b ≤ b') :
    (if c then a else b) ≤ (if c then a' else b') := by
  split <;> assumption

theorem apply_ite_le {α : Sort _} (f : α → Nat) {c : Prop} [Decidable c]
    {x y : α} {a b : Nat} (hx : f x ≤ a) (hy : f y ≤ b) :
    f (if c then x else y) ≤ (if c then a else b) := by
  split <;> assumption

theorem nat_add_le_lit {a b c d s : Nat} (ha : a ≤ c) (hb : b ≤ d) (hs : c + d = s) :
    a + b ≤ s :=
  hs ▸ Nat.add_le_add ha hb

theorem nat_mul_le_lit {a b c d s : Nat} (ha : a ≤ c) (hb : b ≤ d) (hs : c * d = s) :
    a * b ≤ s :=
  hs ▸ Nat.mul_le_mul ha hb

theorem nat_max_le_lit {a b c d s : Nat} (ha : a ≤ c) (hb : b ≤ d) (hs : max c d = s) :
    max a b ≤ s :=
  hs ▸ nat_max_le_max ha hb

theorem nat_div_le_lit {a b c d s : Nat} (ha : a ≤ c) (hb : b = d) (hs : c / d = s) :
    a / b ≤ s :=
  hs ▸ hb ▸ Nat.div_le_div_right ha

theorem nat_div_le_left {a c d : Nat} (ha : a ≤ c) : a / d ≤ c / d :=
  Nat.div_le_div_right ha

theorem nat_le_of_arg_eq_val (f : Nat → Nat) {x y z : Nat} (h1 : x = y) (h2 : f y = z) :
    f x ≤ z :=
  Nat.le_of_eq ((congrArg f h1).trans h2)

theorem nat_bits_le_of_lt_pow (f : Nat → Nat) {x n k : Nat}
    (hfn : f n = Nat.log 2 n + 1) (hx : x = n) (hn : n ≠ 0) (hlt : n < 2 ^ k) :
    f x ≤ k := by
  rw [hx, hfn]
  exact Nat.log_lt_of_lt_pow hn hlt

theorem nat_max_le_right_of_const_le {a b a' b' k : Nat}
    (ha : a ≤ a') (hb : b ≤ b') (ha' : a' ≤ k) (hkb : k ≤ b') :
    max a b ≤ b' :=
  Nat.max_le.mpr ⟨Nat.le_trans ha (Nat.le_trans ha' hkb), hb⟩

theorem nat_max_le_left_of_const_le {a b a' b' k : Nat}
    (ha : a ≤ a') (hb : b ≤ b') (hb' : b' ≤ k) (hka : k ≤ a') :
    max a b ≤ a' :=
  Nat.max_le.mpr ⟨ha, Nat.le_trans hb (Nat.le_trans hb' hka)⟩

theorem nat_le_add_right_of_le {c a b : Nat} (h : c ≤ a) : c ≤ a + b :=
  Nat.le_trans h (Nat.le_add_right a b)

theorem nat_le_add_left_of_le {c a b : Nat} (h : c ≤ b) : c ≤ a + b :=
  Nat.le_trans h (Nat.le_add_left b a)

theorem nat_add_const_le_add {ca cb a b s : Nat} (ha : ca ≤ a) (hb : cb ≤ b) (hs : s = ca + cb) :
    s ≤ a + b :=
  hs ▸ Nat.add_le_add ha hb

open Lean Meta Elab Tactic

private meta structure RuleEntry where
  thmExpr : Expr
  thmType : Expr
  outerHead? : Option Name
  innerHead? : Option Name
  isEq : Bool

private meta structure UbCtx where
  unfoldDefs : NameSet
  noUnfoldDefs : NameSet
  autoUnfold : Bool
  rules : Array RuleEntry
  varWrapperHeads : NameSet

private meta def isMeasureHead (n : Name) : Bool :=
  match n with
  | .str _ s =>
    s == "cost" || s == "size" || s == "qCost" || s == "sCost" ||
    s == "exprSizeW" || s == "compSizeW" ||
    s == "exprCostW" || s == "compCostW" ||
    s == "exprCostUB" || s == "compCostUB" ||
    s == "exprExcessUB" || s == "compExcessUB" ||
    s == "exprCostBound" || s == "compCostBound" ||
    s == "exprCostBoundUB" || s == "compCostBoundUB" ||
    s == "atomicExprDescBits" || s == "atomicCompDescBits" ||
    s == "atomicTyDescBits" || s == "atomicSortDescBits" ||
    s == "varIdx" ||
    s == "atomicPureOpDescBits" || s == "atomicSymOpDescBits" ||
    s == "atomicGroupOpDescBits" || s == "atomicPtEncOpDescBits" ||
    s == "atomicPtDecOpDescBits" || s == "atomicCurveCheckOpDescBits" ||
    s == "atomicSpqrKemOpDescBits" ||
    s == "atomicSessionOpDescBits" || s == "atomicFig8OpDescBits" ||
    s == "ckaOpS" || s == "ckaSampS" || s == "ckaQueryS" ||
    s == "ckaOpC" || s == "ckaSampC" || s == "ckaQueryC" ||
    s == "prngQueryC" || s == "fsQueryC" || s == "fsMultiQueryC" || s == "fsMultiQueryS" ||
    s == "smOpS" || s == "smSampS" || s == "smQueryS" ||
    s == "smOpC" || s == "smSampC" || s == "smQueryC" ||
    s == "hybOpCU" || s == "swOpCU" || s == "prgSC" || s == "multiSC" || s == "multiQC" ||
    s == "slotSwSC" || s == "slotSwQC" ||
    s == "opSize" || s == "nodes" || s == "length"
  | _ => false

private meta def isAutoUnfoldBlocked (n : Name) : Bool :=
  match n with
  | .str _ s =>
    s == "renameM" || s == "subst" || s == "lift" || s == "liftFig8Expr" ||
    s == "ite" || s == "dite" || s == "cond" || s == "map" || s == "foldr" ||
    s == "foldl" || s == "append" || s == "comp"
  | _ => false

private meta def isBitsHead (n : Name) : Bool :=
  match n with
  | .str _ "bits" => true
  | _ => false

private meta def defaultVarWrappers : NameSet :=
  let names : List Name := [
    `ReductionDsl.Expr.v0, `ReductionDsl.Expr.v1, `ReductionDsl.Expr.v2, `ReductionDsl.Expr.v3,
    `ReductionDsl.Expr.v4, `ReductionDsl.Expr.v5, `ReductionDsl.Expr.v6, `ReductionDsl.Expr.v7
  ]
  names.foldl (fun s n => s.insert n) {}

private meta def extractNatLe? (e : Expr) : Option (Expr × Expr) :=
  let e := e.consumeMData
  let fn := e.getAppFn.consumeMData
  let args := e.getAppArgs
  match fn.constName?, args with
  | some ``LE.le, #[_, _, a, b] => some (a, b)
  | some ``Nat.le, #[a, b] => some (a, b)
  | _, _ => none

private meta def extractEq? (e : Expr) : Option (Expr × Expr) :=
  let e := e.consumeMData
  let fn := e.getAppFn.consumeMData
  let args := e.getAppArgs
  match fn.constName?, args with
  | some ``Eq, #[_, a, b] => some (a, b)
  | _, _ => none

private meta def getInnerHead? (e : Expr) : Option Name :=
  let args := e.consumeMData.getAppArgs
  if args.isEmpty then none
  else args.back!.consumeMData.getAppFn.consumeMData.constName?

private meta partial def collectRuleEntries (xs : Array Expr) (prf body : Expr) :
    MetaM (Array RuleEntry) := do
  let body := body.consumeMData
  if body.isAppOfArity ``And 2 then
    let p := body.appFn!.appArg!
    let q := body.appArg!
    let e1 ← collectRuleEntries xs (mkApp3 (mkConst ``And.left) p q prf) p
    let e2 ← collectRuleEntries xs (mkApp3 (mkConst ``And.right) p q prf) q
    return e1 ++ e2
  else if let some (lhs, _) := extractNatLe? body then
    let thmExpr ← mkLambdaFVars xs prf
    let thmType ← mkForallFVars xs body
    return #[{
      thmExpr, thmType,
      outerHead? := lhs.consumeMData.getAppFn.consumeMData.constName?,
      innerHead? := getInnerHead? lhs,
      isEq := false
    }]
  else if let some (lhs, _) := extractEq? body then
    let thmExpr ← mkLambdaFVars xs prf
    let thmType ← mkForallFVars xs body
    return #[{
      thmExpr, thmType,
      outerHead? := lhs.consumeMData.getAppFn.consumeMData.constName?,
      innerHead? := getInnerHead? lhs,
      isEq := true
    }]
  else
    return #[]

private meta def mkRuleEntries (thmExpr : Expr) : MetaM (Array RuleEntry) := do
  let thmExpr ← instantiateMVars thmExpr
  let thmType ← instantiateMVars (← inferType thmExpr)
  forallTelescopeReducing thmType fun xs body => do
    let body ← instantiateMVars body
    collectRuleEntries xs (mkAppN thmExpr xs) body

private meta def tryDischargePropMVar (mvar : Expr) : MetaM Bool := do
  let mvarId := mvar.mvarId!
  if (← mvarId.isAssigned) then return true
  let target ← instantiateMVars (← mvarId.getType)
  if !(← isProp target) then return false
  let lctx ← getLCtx
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let ok ← withNewMCtxDepth do
      withTransparency .reducible (isDefEq ldecl.type target)
    if ok then
      if (← withTransparency .reducible (isDefEq ldecl.type target)) then
        mvarId.assign ldecl.toExpr
        return true
  if let some (a, b) := extractEq? target then
    if (← withTransparency .reducible (isDefEq a b)) then
      let prf ← mkEqRefl a
      mvarId.assign prf
      return true
  return false

private meta def tryApplyRule (rule : RuleEntry) (e : Expr) : MetaM (Option (Expr × Expr)) := do
  if let some oh := rule.outerHead? then
    if e.consumeMData.getAppFn.consumeMData.constName? != some oh then return none
  if let some ih := rule.innerHead? then
    if getInnerHead? e != some ih then return none
  let saved ← saveState
  try
    let (mvars, bis, body) ← forallMetaTelescopeReducing rule.thmType
    let some (lhs, rhs) := if rule.isEq then extractEq? body else extractNatLe? body
      | do restoreState saved; return none
    let matched ← withTransparency .reducible (isDefEq e lhs)
    if !matched then
      restoreState saved; return none
    for i in [:mvars.size] do
      let mv := mvars[i]!
      if !(← mv.mvarId!.isAssigned) then
        if bis[i]! == .instImplicit then
          let ty ← instantiateMVars (← mv.mvarId!.getType)
          if let some inst ← synthInstance? ty then
            mv.mvarId!.assign inst
    for mv in mvars do
      if !(← mv.mvarId!.isAssigned) then
        let _ ← tryDischargePropMVar mv
    for mv in mvars do
      if !(← mv.mvarId!.isAssigned) then
        restoreState saved; return none
    let prf ← instantiateMVars (mkAppN rule.thmExpr mvars)
    let rhs' ← instantiateMVars rhs
    if rule.isEq then
      let lePrf := mkApp3 (mkConst ``Nat.le_of_eq) e rhs' prf
      return some (rhs', lePrf)
    else
      return some (rhs', prf)
  catch _ =>
    restoreState saved
    return none

private meta def tryEqnStep (fName : Name) (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let some eqns ← getEqnsFor? fName | return none
  for eqnName in eqns do
    let saved ← saveState
    try
      let c ← mkConstWithFreshMVarLevels eqnName
      let ty ← inferType c
      let (mvars, bis, body) ← forallMetaTelescopeReducing ty
      let some (lhs, rhs) := extractEq? body
        | do restoreState saved; continue
      let matched ← withTransparency .reducible (isDefEq e lhs)
      if !matched then
        restoreState saved; continue
      for i in [:mvars.size] do
        let mv := mvars[i]!
        if !(← mv.mvarId!.isAssigned) && bis[i]! == .instImplicit then
          let mty ← instantiateMVars (← mv.mvarId!.getType)
          if let some inst ← synthInstance? mty then
            mv.mvarId!.assign inst
      let mut allAssigned := true
      for mv in mvars do
        if !(← mv.mvarId!.isAssigned) then
          allAssigned := false
          break
      if !allAssigned then
        restoreState saved; continue
      let prf ← instantiateMVars (mkAppN c mvars)
      let rhs' ← instantiateMVars rhs
      return some (rhs', prf)
    catch _ =>
      restoreState saved
  return none

private meta def mkNatLeRefl (e : Expr) : Expr :=
  mkApp (mkConst ``Nat.le_refl) e

private meta def mkNatAddExpr (a b : Expr) : MetaM Expr :=
  mkAppM ``HAdd.hAdd #[a, b]

private meta def mkNatMulExpr (a b : Expr) : MetaM Expr :=
  mkAppM ``HMul.hMul #[a, b]

private meta def mkNatMaxExpr (a b : Expr) : MetaM Expr :=
  mkAppM ``Max.max #[a, b]

private meta def isNatAdd? (e : Expr) : Option (Expr × Expr) :=
  match e.consumeMData.getAppFn.consumeMData.constName?, e.consumeMData.getAppArgs with
  | some ``HAdd.hAdd, #[_, _, _, _, a, b] => some (a, b)
  | some ``Nat.add, #[a, b] => some (a, b)
  | _, _ => none

private meta def isNatMul? (e : Expr) : Option (Expr × Expr) :=
  match e.consumeMData.getAppFn.consumeMData.constName?, e.consumeMData.getAppArgs with
  | some ``HMul.hMul, #[_, _, _, _, a, b] => some (a, b)
  | some ``Nat.mul, #[a, b] => some (a, b)
  | _, _ => none

private meta def isNatMax? (e : Expr) : Option (Expr × Expr) :=
  match e.consumeMData.getAppFn.consumeMData.constName?, e.consumeMData.getAppArgs with
  | some ``Max.max, #[_, _, a, b] => some (a, b)
  | some ``Nat.max, #[a, b] => some (a, b)
  | _, _ => none

private meta def isNatDiv? (e : Expr) : Option (Expr × Expr) :=
  match e.consumeMData.getAppFn.consumeMData.constName?, e.consumeMData.getAppArgs with
  | some ``HDiv.hDiv, #[_, _, _, _, a, b] => some (a, b)
  | some ``Nat.div, #[a, b] => some (a, b)
  | _, _ => none

private meta def isIte? (e : Expr) : Option (Expr × Expr × Expr × Expr × Expr) :=
  match e.consumeMData.getAppFn.consumeMData.constName?, e.consumeMData.getAppArgs with
  | some ``ite, #[α, c, inst, t, f] => some (α, c, inst, t, f)
  | _, _ => none

private meta partial def evalNatLit? (e : Expr) : Option Nat :=
  let e := e.consumeMData
  if let some n := e.rawNatLit? then some n
  else match e.getAppFn.consumeMData.constName?, e.getAppArgs with
  | some ``OfNat.ofNat, #[_, n, _] => n.consumeMData.rawNatLit?
  | some ``Nat.zero, #[] => some 0
  | some ``Nat.succ, #[a] => (evalNatLit? a).map (· + 1)
  | _, _ => none

/-- Evaluate a small closed `Nat` expression (such as `varIdx (.succ .zero)` or `(32 : PNat).val`). -/
private meta def evalClosedSmallNat? (e : Expr) : MetaM (Option Nat) := do
  if let some n := evalNatLit? e then return some n
  if e.hasFVar then return none
  let e' ← whnf e
  return evalNatLit? e'

/-- Synthesize a constant lower bound `(c, prf : c ≤ e)` on a linear `Nat` expression `e`
so that `max k (c + x)` folds directly to `c + x` when `k ≤ c` without emitting nested `max`es. -/
private meta partial def constLB? (e : Expr) : MetaM (Option (Nat × Expr)) := do
  let e := e.consumeMData
  if let some n := evalNatLit? e then
    let nLit := mkNatLit n
    if (← withTransparency .reducible (isDefEq nLit e)) then
      return some (n, mkNatLeRefl e)
  if let some (a, b) := isNatAdd? e then
    let la ← constLB? a
    let lb ← constLB? b
    match la, lb with
    | some (ca, pa), some (cb, pb) =>
      let s := ca + cb
      let sLit := mkNatLit s
      let hs ← mkEqRefl sLit
      let p := mkApp8 (mkConst ``nat_add_const_le_add) (mkNatLit ca) (mkNatLit cb) a b sLit pa pb hs
      return some (s, p)
    | some (ca, pa), none =>
      return some (ca, mkApp4 (mkConst ``nat_le_add_right_of_le) (mkNatLit ca) a b pa)
    | none, some (cb, pb) =>
      return some (cb, mkApp4 (mkConst ``nat_le_add_left_of_le) (mkNatLit cb) a b pb)
    | none, none => return none
  if let some (a, b) := isNatMax? e then
    if let some (ca, pa) ← constLB? a then
      return some (ca, mkApp5 (mkConst ``Nat.le_trans) (mkNatLit ca) a e pa (mkApp2 (mkConst ``Nat.le_max_left) a b))
    if let some (cb, pb) ← constLB? b then
      return some (cb, mkApp5 (mkConst ``Nat.le_trans) (mkNatLit cb) b e pb (mkApp2 (mkConst ``Nat.le_max_right) a b))
  return none

private meta def mkDecideTruePrf (prop : Expr) : MetaM (Option Expr) := do
  let inst ← synthInstance? (mkApp (mkConst ``Decidable) prop)
  let some inst := inst | return none
  let lhs := mkApp2 (mkConst ``decide) prop inst
  let rhs := mkConst ``Bool.true
  if !(← isDefEq lhs rhs) then return none
  let heq ← mkEqRefl rhs
  return some (mkApp3 (mkConst ``of_decide_eq_true) prop inst heq)

private meta partial def synthUB (ctx : UbCtx) (depth : Nat) (e : Expr) :
    StateRefT (Std.HashMap Expr (Expr × Expr)) MetaM (Expr × Expr) := do
  if depth == 0 then
    return (e, mkNatLeRefl e)
  if let some res := (← get)[e]? then
    return res
  let res ← synthUBCore ctx (depth - 1) e
  modify fun m => m.insert e res
  return res
where
  synthUBCore (ctx : UbCtx) (d : Nat) (e : Expr) :
      StateRefT (Std.HashMap Expr (Expr × Expr)) MetaM (Expr × Expr) := do
    let e := e.consumeMData
    let e0 := e.headBeta
    if e0 != e then
      return ← synthUB ctx d e0
    if let .letE _ _ v b _ := e then
      return ← synthUB ctx d (b.instantiate1 v)
    -- 1. Try user `le`/`eq` rules BEFORE unfolding anything
    for rule in ctx.rules do
      if let some (ub1, p1) ← tryApplyRule rule e then
        if ub1 != e then
          let (ub2, p2) ← synthUB ctx d ub1
          let p := mkApp5 (mkConst ``Nat.le_trans) e ub1 ub2 p1 p2
          return (ub2, p)
    -- 2. Monotone Nat arithmetic combinators (with on-the-fly constant folding)
    if let some (a, b) := isNatAdd? e then
      let (a', pa) ← synthUB ctx d a
      let (b', pb) ← synthUB ctx d b
      if let (some na, some nb) := (evalNatLit? a', evalNatLit? b') then
        let s := mkNatLit (na + nb)
        let hs ← mkEqRefl s
        let p := mkApp8 (mkConst ``nat_add_le_lit) a b a' b' s pa pb hs
        return (s, p)
      if a' == a && b' == b then
        return (e, mkNatLeRefl e)
      let rhs ← mkNatAddExpr a' b'
      let p := mkApp6 (mkConst ``Nat.add_le_add) a a' b b' pa pb
      return (rhs, p)
    if let some (a, b) := isNatMul? e then
      let (a', pa) ← synthUB ctx d a
      let (b', pb) ← synthUB ctx d b
      if let (some na, some nb) := (evalNatLit? a', evalNatLit? b') then
        let s := mkNatLit (na * nb)
        let hs ← mkEqRefl s
        let p := mkApp8 (mkConst ``nat_mul_le_lit) a b a' b' s pa pb hs
        return (s, p)
      if a' == a && b' == b then
        return (e, mkNatLeRefl e)
      let rhs ← mkNatMulExpr a' b'
      let p := mkApp6 (mkConst ``Nat.mul_le_mul) a b a' b' pa pb
      return (rhs, p)
    if let some (a, b) := isNatMax? e then
      let (a', pa) ← synthUB ctx d a
      let (b', pb) ← synthUB ctx d b
      if let (some na, some nb) := (evalNatLit? a', evalNatLit? b') then
        let s := mkNatLit (max na nb)
        let hs ← mkEqRefl s
        let p := mkApp8 (mkConst ``nat_max_le_lit) a b a' b' s pa pb hs
        return (s, p)
      if let some na := evalNatLit? a' then
        if let some (nb, hlb) ← constLB? b' then
          if na ≤ nb then
            let nbLit := mkNatLit nb
            if let some ha' ← mkDecideTruePrf (← mkAppM ``LE.le #[a', nbLit]) then
              let p := mkApp9 (mkConst ``nat_max_le_right_of_const_le) a b a' b' nbLit pa pb ha' hlb
              return (b', p)
      if let some nb := evalNatLit? b' then
        if let some (na, hlb) ← constLB? a' then
          if nb ≤ na then
            let naLit := mkNatLit na
            if let some hb' ← mkDecideTruePrf (← mkAppM ``LE.le #[b', naLit]) then
              let p := mkApp9 (mkConst ``nat_max_le_left_of_const_le) a b a' b' naLit pa pb hb' hlb
              return (a', p)
      if a' == a && b' == b then
        return (e, mkNatLeRefl e)
      let rhs ← mkNatMaxExpr a' b'
      let p := mkApp6 (mkConst ``nat_max_le_max) a a' b b' pa pb
      return (rhs, p)
    if let some (a, b) := isNatDiv? e then
      let (a', pa) ← synthUB ctx d a
      if let (some na, some nb) := (evalNatLit? a', ← evalClosedSmallNat? b) then
        if nb > 0 then
          let bLit := mkNatLit nb
          if (← isDefEq b bLit) then
            let s := mkNatLit (na / nb)
            let hb ← mkEqRefl bLit
            let hs ← mkEqRefl s
            let p := mkApp8 (mkConst ``nat_div_le_lit) a b a' bLit s pa hb hs
            return (s, p)
      if a' == a then
        return (e, mkNatLeRefl e)
      let rhs ← mkAppM ``HDiv.hDiv #[a', b]
      let p := mkApp4 (mkConst ``nat_div_le_left) a a' b pa
      return (rhs, p)
    if e.isAppOfArity ``Nat.succ 1 then
      let a := e.appArg!
      let (a', pa) ← synthUB ctx d a
      if let some na := evalNatLit? a' then
        let s := mkNatLit (na + 1)
        let p := mkApp3 (mkConst ``Nat.succ_le_succ) a a' pa
        let p' := mkApp5 (mkConst ``Nat.le_trans) e (mkApp (mkConst ``Nat.succ) a') s p (mkNatLeRefl s)
        return (s, p')
      if a' == a then return (e, mkNatLeRefl e)
      return (mkApp (mkConst ``Nat.succ) a', mkApp3 (mkConst ``Nat.succ_le_succ) a a' pa)
    if let some (α, c, inst, t, f) := isIte? e then
      let (t', pt) ← synthUB ctx d t
      let (f', pf) ← synthUB ctx d f
      if t' == t && f' == f then
        return (e, mkNatLeRefl e)
      let rhs := mkApp5 e.getAppFn α c inst t' f'
      let p := mkApp8 (mkConst ``nat_ite_le_ite) c inst t t' f f' pt pf
      return (rhs, p)
    -- 3. `bits <small closed nat>` constant evaluation (including `bits (varIdx ...)`!)
    let fn := e.getAppFn.consumeMData
    let args := e.getAppArgs
    if let some fName := fn.constName? then
      if isBitsHead fName && args.size == 1 then
        let arg := args[0]!
        -- Reduce `varIdx` or closed constants inside `bits` in O(1) without reducing `Nat.log`
        let nOpt ← do
          if let some n ← evalClosedSmallNat? arg then
            pure (some n)
          else if let some argHead := arg.consumeMData.getAppFn.consumeMData.constName? then
            if isMeasureHead argHead then
              let (arg', _) ← synthUB ctx d arg
              pure (evalNatLit? arg')
            else pure none
          else pure none
        if let some n := nOpt then
          if n == 0 then
            let nLit := mkNatLit 0
            let lit := mkNatLit 1
            if (← isDefEq arg nLit) then
              if (← isDefEq (mkApp fn nLit) lit) then
                let h1 ← mkEqRefl nLit
                let h2 ← mkEqRefl lit
                let p := mkApp6 (mkConst ``nat_le_of_arg_eq_val) fn arg nLit lit h1 h2
                return (lit, p)
          else if n ≤ 1000000000000000000 then
            let nLit := mkNatLit n
            let k := Nat.log2 n + 1
            let kLit := mkNatLit k
            if (← isDefEq arg nLit) then
              let fnN := mkApp fn nLit
              let logPlus1 ← mkAppM ``HAdd.hAdd #[mkApp2 (mkConst ``Nat.log) (mkNatLit 2) nLit, mkNatLit 1]
              let fnNUnf? ← unfoldDefinition? fnN
              let defEqFn ← match fnNUnf? with
                | some u => withTransparency .reducible (isDefEq u logPlus1)
                | none => pure false
              if defEqFn then
                let hn? ← mkDecideTruePrf (← mkAppM ``Ne #[nLit, mkNatLit 0])
                let pow2k ← mkAppM ``HPow.hPow #[mkNatLit 2, kLit]
                let hlt? ← mkDecideTruePrf (← mkAppM ``LT.lt #[nLit, pow2k])
                if let (some hn, some hlt) := (hn?, hlt?) then
                  let hfn ← mkEqRefl logPlus1
                  let hx ← mkEqRefl nLit
                  let p := mkApp8 (mkConst ``nat_bits_le_of_lt_pow) fn arg nLit kLit hfn hx hn hlt
                  return (kLit, p)
      -- 3.0 Reduce `Sum.elim f g (.inl x)` / `(.inr y)` directly
      if fName == ``Sum.elim && !args.isEmpty then
        let lastArg := args.back!.consumeMData
        if let some cName := lastArg.getAppFn.consumeMData.constName? then
          if cName == ``Sum.inl || cName == ``Sum.inr then
            let e' ← whnfCore e
            if e' != e then
              return ← synthUB ctx d e'
      -- 3.1 Evaluate concrete `Subtype.val` / `PNat.val` / closed `Nat` wrappers
      if (fName == ``Subtype.val || fName == `PNat.val) && !e.hasFVar then
        if let some n ← evalClosedSmallNat? e then
          let lit := mkNatLit n
          if (← isDefEq e lit) then
            let heq ← mkEqRefl lit
            let p := mkApp3 (mkConst ``Nat.le_of_eq) e lit heq
            return (lit, p)
      -- 3a. If outer head itself is in unfoldDefs, unfold it one step
      if ctx.unfoldDefs.contains fName then
        if let some e' ← unfoldDefinition? e then
          return ← synthUB ctx d e'
      -- 3b. If outer head is a measure function, inspect its last argument
      if isMeasureHead fName && !args.isEmpty then
        let lastIdx := args.size - 1
        let ast := args[lastIdx]!.consumeMData
        let ast0 := ast.headBeta
        if ast0 != ast then
          return ← synthUB ctx d (mkAppN fn (args.set! lastIdx ast0))
        if let .letE _ _ v b _ := ast then
          return ← synthUB ctx d (mkAppN fn (args.set! lastIdx (b.instantiate1 v)))
        -- Handle `if c then x else y` inside the AST argument
        if let some (α, c, inst, x, y) := isIte? ast then
          let ex := mkAppN fn (args.set! lastIdx x)
          let ey := mkAppN fn (args.set! lastIdx y)
          let (ux, px) ← synthUB ctx d ex
          let (uy, py) ← synthUB ctx d ey
          let fLam ← withLocalDeclD `x α fun xv =>
            mkLambdaFVars #[xv] (mkAppN fn (args.set! lastIdx xv))
          let rhs ← mkAppOptM ``ite #[some (mkConst ``Nat), some c, some inst, some ux, some uy]
          let p ← mkAppOptM ``apply_ite_le #[some α, some fLam, some c, some inst,
            some x, some y, some ux, some uy, some px, some py]
          return (rhs, p)
        -- Unfold wrapper / user-requested / auto-unfold definition at head of AST argument
        if let some astHead := ast.getAppFn.consumeMData.constName? then
          let env ← getEnv
          let isCtor := env.isConstructor astHead
          let shouldUnfold :=
            ctx.unfoldDefs.contains astHead ||
            ctx.varWrapperHeads.contains astHead ||
            (ctx.autoUnfold && !isCtor && !ctx.noUnfoldDefs.contains astHead &&
              !isAutoUnfoldBlocked astHead &&
              match env.find? astHead with | some (.defnInfo _) => true | _ => false)
          if shouldUnfold then
            if let some ast' ← unfoldDefinition? ast then
              if ast' != ast then
                return ← synthUB ctx d (mkAppN fn (args.set! lastIdx ast'))
          -- Only reduce the measure function when the AST head is a constructor!
          if isCtor then
            if let some (e', heq) ← tryEqnStep fName e then
              let (ub, p) ← synthUB ctx d e'
              let prf := mkApp5 (mkConst ``nat_le_of_eq_le) e e' ub heq p
              return (ub, prf)
            if let some e' ← unfoldDefinition? e then
              let e'' ← whnfCore e'
              if e'' != e then
                return ← synthUB ctx d e''
            -- Handle projections like `Ops.cost (atomicSessionOps ...) (.inl ...)`
            let e' ← whnf e
            if e' != e && e'.getAppFn.consumeMData.constName? != some fName then
              return ← synthUB ctx d e'
    return (e, mkNatLeRefl e)

private meta def resolveUnfoldName (stx : Term) : TacticM Name := do
  match stx with
  | `($id:ident) => resolveGlobalConstNoOverload id
  | _ => throwError "rdsl_ub: expected constant name in unfold list, got {stx}"

private meta def runRdslUbStep (autoUnfold : Bool) (unfoldStxs : Array Term)
    (noUnfoldStxs : Array Term) (ruleStxs : Array Term) : TacticM Unit := do
  withMainContext do
    let mut unfoldDefs : NameSet := {}
    for stx in unfoldStxs do
      let n ← resolveUnfoldName stx
      unfoldDefs := unfoldDefs.insert n
    let mut noUnfoldDefs : NameSet := {}
    for stx in noUnfoldStxs do
      let n ← resolveUnfoldName stx
      noUnfoldDefs := noUnfoldDefs.insert n
    let mut rules : Array RuleEntry := #[]
    for stx in ruleStxs do
      let thmExpr ←
        match stx with
        | `($id:ident) =>
          let lctx ← getLCtx
          if let some ldecl := lctx.findFromUserName? id.getId then
            pure ldecl.toExpr
          else
            let n ← resolveGlobalConstNoOverload id
            mkConstWithFreshMVarLevels n
        | _ => do
          let e ← elabTerm stx none
          let e ← instantiateMVars e
          let res ← abstractMVars e
          pure res.expr
      let entries ← mkRuleEntries thmExpr
      if entries.isEmpty then
        throwError "rdsl_ub: rule `{stx}` is neither a `Nat` inequality `≤`, equality `=`, nor conjunction thereof"
      rules := rules ++ entries
    let ctx : UbCtx := {
      unfoldDefs,
      noUnfoldDefs,
      autoUnfold,
      rules,
      varWrapperHeads := defaultVarWrappers
    }
    let goal ← getMainGoal
    let target ← instantiateMVars (← goal.getType)
    let some (lhs, rhs) := extractNatLe? target
      | throwError "rdsl_ub: goal must be a `Nat` inequality `lhs ≤ rhs`, got {target}"
    let ((ub, prf), _) ← (synthUB ctx 256 lhs).run {}
    let newGoalType ← mkAppM ``LE.le #[ub, rhs]
    let newGoal ← mkFreshExprSyntheticOpaqueMVar newGoalType
    let finalPrf := mkApp5 (mkConst ``Nat.le_trans) lhs ub rhs prf newGoal
    goal.assign finalPrf
    replaceMainGoal [newGoal.mvarId!]

private meta def finishRdslGoal : TacticM Unit := do
  evalTactic (← `(tactic| try simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub, Nat.add_zero, Nat.zero_add, Nat.mul_one, Nat.one_mul]))
  evalTactic (← `(tactic| first | omega | (split_ifs <;> omega)))

private meta partial def splitAndGoals (g : MVarId) : TacticM (List MVarId) := do
  let ty ← instantiateMVars (← g.getType)
  if ty.consumeMData.isAppOfArity ``And 2 then
    let gs ← g.apply (mkConst ``And.intro)
    let mut acc := []
    for g' in gs do
      acc := acc ++ (← splitAndGoals g')
    return acc
  else
    return [g]

private meta def runRdslUbAll (autoUnfold : Bool) (unfoldStxs : Array Term)
    (noUnfoldStxs : Array Term) (ruleStxs : Array Term) : TacticM Unit :=
  focus do
    let g ← getMainGoal
    let subgoals ← splitAndGoals g
    let mut remaining : List MVarId := []
    for sg in subgoals do
      setGoals [sg]
      runRdslUbStep autoUnfold unfoldStxs noUnfoldStxs ruleStxs
      finishRdslGoal
      remaining := remaining ++ (← getGoals)
    setGoals remaining

syntax (name := rdslUbStep) "rdsl_ub_step" (" [" term,* "]")? (" using" " [" term,* "]")? : tactic
syntax (name := rdslUb) "rdsl_ub" (" [" term,* "]")? (" using" " [" term,* "]")? : tactic
syntax (name := rdslUbStepAuto) "rdsl_ub_step!" (" keeping" " [" term,* "]")? (" using" " [" term,* "]")? : tactic
syntax (name := rdslUbAuto) "rdsl_ub!" (" keeping" " [" term,* "]")? (" using" " [" term,* "]")? : tactic

@[tactic rdslUbStep]
meta def evalRdslUbStep : Tactic := fun stx => do
  let unfoldStxs := if stx[1].isNone then #[] else stx[1][1].getSepArgs.map (⟨·⟩)
  let ruleStxs := if stx[2].isNone then #[] else stx[2][2].getSepArgs.map (⟨·⟩)
  runRdslUbStep false unfoldStxs #[] ruleStxs

@[tactic rdslUb]
meta def evalRdslUb : Tactic := fun stx => do
  let unfoldStxs := if stx[1].isNone then #[] else stx[1][1].getSepArgs.map (⟨·⟩)
  let ruleStxs := if stx[2].isNone then #[] else stx[2][2].getSepArgs.map (⟨·⟩)
  runRdslUbAll false unfoldStxs #[] ruleStxs

@[tactic rdslUbStepAuto]
meta def evalRdslUbStepAuto : Tactic := fun stx => do
  let noUnfoldStxs := if stx[1].isNone then #[] else stx[1][2].getSepArgs.map (⟨·⟩)
  let ruleStxs := if stx[2].isNone then #[] else stx[2][2].getSepArgs.map (⟨·⟩)
  runRdslUbStep true #[] noUnfoldStxs ruleStxs

@[tactic rdslUbAuto]
meta def evalRdslUbAuto : Tactic := fun stx => do
  let noUnfoldStxs := if stx[1].isNone then #[] else stx[1][2].getSepArgs.map (⟨·⟩)
  let ruleStxs := if stx[2].isNone then #[] else stx[2][2].getSepArgs.map (⟨·⟩)
  runRdslUbAll true #[] noUnfoldStxs ruleStxs

private theorem rdsl_ub_preserves_tail_goal (a b : Nat) (h : b ≤ 10) :
    (a + 1 ≤ a + 2 ∧ a + 2 ≤ a + 3) ∧ b + 1 ≤ 11 := by
  constructor
  rdsl_ub
  omega

private theorem rdsl_ub_preserves_cases_goals (c : Bool) (a : Nat) :
    (match c with | true => a + 1 | false => a + 2) ≤ a + 3 := by
  cases c <;> rdsl_ub

end Computational.Proofs.Tactics.RdslBoundTactic
