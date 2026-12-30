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
any Reduction-DSL signature `S`, operator table `O`, and interface `I`. Provides `auto_ast`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Auto.AstTactic

open AstMetric (AstCostSpec astCompM astCompQF astCompW astExprM astExprQF astExprW exprQFree
  exprQFree_cond_true exprQFree_ite_true exprQFree_op_true exprQFree_renameM_true
  macroLenSpec tightLenSpec tightLenSpec_compLe_macroLenSpec)

open Lean Meta Elab Tactic

/-! ## §0. Shared MetaM Walker Helpers (used by `SessionWalker` and `UnifiedWalker`) -/

theorem le_of_zero_add_le {a c : Nat} (h : a ≤ c) : 0 + a ≤ c := by rw [Nat.zero_add]; exact h
theorem le_of_add_zero_le {a c : Nat} (h : a ≤ c) : a + 0 ≤ c := by rw [Nat.add_zero]; exact h
theorem le_of_zero_add_zero_le {c : Nat} : 0 + 0 ≤ c := Nat.zero_le c

meta def natLit? (e : Expr) : Option Nat :=
  match e.cleanupAnnotations with
  | .lit (.natVal n) | .app (.app (.app (.const ``OfNat.ofNat _) _) (.lit (.natVal n))) _ => some n
  | .const ``Nat.zero _ => some 0 | _ => none

meta def isNatZero (e : Expr) : MetaM Bool := do return natLit? (← instantiateMVars e) == some 0

meta def splitNatAdd (e : Expr) : Option (Expr × Expr) :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``HAdd.hAdd 6 then some (e.getArg! 4, e.getArg! 5)
  else if e.isAppOfArity ``Nat.add 2 then some (e.getArg! 0, e.getArg! 1) else none

meta partial def unfoldToCtorStop (stopHeads : NameSet) (e : Expr) (fuel : Nat := 32) : MetaM Expr := do
  let mut cur ← whnfCore (e.cleanupAnnotations)
  for _ in [:fuel] do
    cur := cur.cleanupAnnotations
    if let some n := cur.getAppFn.constName? then
      if stopHeads.contains n then return cur
      if let some (.ctorInfo _) := (← getEnv).find? n then return cur
    let some next ← unfoldDefinition? cur | return cur
    cur ← whnfCore next.cleanupAnnotations
  return cur

meta def stripZeroAddLhs (g : MVarId) : MetaM (Option (MVarId × Expr × Expr)) := do
  if ← g.isAssigned then return none
  let ty := (← g.withContext do instantiateMVars (← g.getType)).cleanupAnnotations
  unless ty.isAppOfArity ``LE.le 4 do return none
  let (lhs, rhs) := (ty.getArg! 2 |>.cleanupAnnotations, ty.getArg! 3 |>.cleanupAnnotations)
  let some (a, b) := splitNatAdd lhs | return some (g, lhs, rhs)
  let (za, zb) := (← isNatZero a, ← isNatZero b)
  if za && zb && !rhs.isMVar then let _ ← g.applyConst ``le_of_zero_add_zero_le; return none
  if za then
    let [g'] ← g.applyConst ``le_of_zero_add_le | return some (g, lhs, rhs)
    return some (g', b, rhs)
  if zb then
    let [g'] ← g.applyConst ``le_of_add_zero_le | return some (g, lhs, rhs)
    return some (g', a, rhs)
  return some (g, lhs, rhs)

meta def tryAssumptionHead (g : MVarId) : MetaM Bool := g.withContext do
  let gTy := (← instantiateMVars (← g.getType)).cleanupAnnotations; let gHead := gTy.getAppFn.constName?
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then continue
    let rawTy := ldecl.type.cleanupAnnotations
    if rawTy.getAppFn.constName? == gHead || rawTy.isMVar then
      let hTy := (← instantiateMVars rawTy).cleanupAnnotations
      if hTy.getAppFn.constName? == gHead && hTy == gTy then g.assign ldecl.toExpr; return true
  if gHead.isSome && gHead != some `MainSecurity.Fits then
    for ldecl in ← getLCtx do
      if ldecl.isImplementationDetail then continue
      let hTy := (← instantiateMVars ldecl.type).cleanupAnnotations
      if hTy.getAppFn.constName? == gHead then
        let saved ← saveState
        if ← withTransparency .reducible (isDefEq hTy gTy) then g.assign ldecl.toExpr; return true
        restoreState saved
  return false

meta partial def peelBindersNoUnfold (e : Expr) : Expr :=
  match e.consumeMData with
  | .forallE _ _ body _ | .letE _ _ _ body _ => peelBindersNoUnfold body
  | e => if e.isAppOfArity `letFun 4 then
      match e.getArg! 3 |>.consumeMData with | .lam _ _ body _ => peelBindersNoUnfold body | _ => e
    else e

/-! ## §1. Arithmetic & Literal Helpers -/

private meta def mkNleProp (a b : Expr) : Expr := mkApp2 (mkConst ``Nat.le) a b
private meta def mkNAdd (a b : Expr) : Expr := mkApp2 (mkConst ``Nat.add) a b
private meta def mkNMul (a b : Expr) : Expr := mkApp2 (mkConst ``Nat.mul) a b
private meta def mkNatEqRefl (e : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) e
private meta def mkNTrans (a b c h1 h2 : Expr) : Expr := mkAppN (mkConst ``AstMetric.nat_nle_trans) #[a, b, c, h1, h2]
private meta def mkNAddLe (a b c d h1 h2 : Expr) : Expr := mkAppN (mkConst ``AstMetric.nat_nle_add) #[a, b, c, d, h1, h2]
private meta def mkNAddR (a b h c : Expr) : Expr := mkAppN (mkConst ``AstMetric.nat_nle_add_right) #[a, b, h, c]
private meta def astMetricNs : Name := (``AstMetric.astExprM_op_nle).getPrefix

meta def whnfNatLit? (e : Expr) : MetaM (Option Nat) := do
  if let some n := natLit? e then return some n
  return natLit? (← withTransparency .default (whnf e))

meta def mkBleRefl (a b : Nat) : Expr :=
  mkApp3 (mkConst ``AstMetric.nat_nle_of_ble) (mkRawNatLit a) (mkRawNatLit b)
    (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))

meta def mkNatAddExpr (a b : Expr) : MetaM Expr := return mkNAdd a b
meta def mkLeRefl (e : Expr) : Expr := mkApp (mkConst ``Nat.le_refl) e

meta def decKnownBool? (decExpr : Expr) : MetaM (Option Bool) := do
  let decWhnf ← withTransparency .default (whnf decExpr)
  if decWhnf.isAppOf ``Decidable.isTrue then return some true
  if decWhnf.isAppOf ``Decidable.isFalse then return some false
  if decWhnf.isAppOfArity ``Decidable.intro 3 then
    let bWhnf ← withTransparency .default (whnf (decWhnf.getArg! 1))
    if bWhnf.isConstOf ``Bool.true then return some true
    if bWhnf.isConstOf ``Bool.false then return some false
  return none

private meta def unfoldConstOnce? (e fn : Expr) (nm : Name) (args : Array Expr) : MetaM (Option Expr) := do
  if let some e' ← unfoldDefinition? e then
    let e' := e'.headBeta; if e' != e then return some e'
  if ← isMatcher nm then
    if let some (.defnInfo di) := (← getEnv).find? nm then
      let e' := (mkAppN (di.value.instantiateLevelParams di.levelParams fn.constLevels!) args).headBeta
      if e' != e then return some e'
  let e' ← withTransparency .default (whnfCore e)
  return if e' != e then some e' else none

private meta def isNatArithHead (e : Expr) : Bool :=
  match e.getAppFn.constName? with
  | some ``HAdd.hAdd | some ``Add.add | some ``Nat.add | some ``HMul.hMul | some ``Mul.mul | some ``Nat.mul
  | some ``HSub.hSub | some ``Sub.sub | some ``Nat.sub | some ``HDiv.hDiv | some ``Div.div | some ``Nat.div
  | some ``HMod.hMod | some ``Mod.mod | some ``Nat.mod | some ``HPow.hPow | some ``Pow.pow | some ``Nat.pow
  | some ``Nat.succ | some ``Max.max | some ``Min.min => true
  | _ => false

private meta def splitNatArithOp? (e : Expr) : Option (Name × (Nat → Nat → Nat) × Expr × Expr) :=
  let a := e.getAppArgs
  let pair (lem : Name) (op : Nat → Nat → Nat) (i : Nat) := some (lem, op, a[i]!, a[i + 1]!)
  match e.getAppFn.constName?, a.size with
  | some ``HAdd.hAdd, 6 => pair ``AstMetric.nat_eq_add (· + ·) 4 | some ``Nat.add, 2 => pair ``AstMetric.nat_eq_add (· + ·) 0
  | some ``HMul.hMul, 6 => pair ``AstMetric.nat_eq_mul (· * ·) 4 | some ``Nat.mul, 2 => pair ``AstMetric.nat_eq_mul (· * ·) 0
  | some ``HSub.hSub, 6 => pair ``AstMetric.nat_eq_sub (· - ·) 4 | some ``Nat.sub, 2 => pair ``AstMetric.nat_eq_sub (· - ·) 0
  | some ``HDiv.hDiv, 6 => pair ``AstMetric.nat_eq_div (· / ·) 4 | some ``Nat.div, 2 => pair ``AstMetric.nat_eq_div (· / ·) 0
  | some ``HMod.hMod, 6 => pair ``AstMetric.nat_eq_mod (· % ·) 4 | some ``Nat.mod, 2 => pair ``AstMetric.nat_eq_mod (· % ·) 0
  | some ``HPow.hPow, 6 => pair ``AstMetric.nat_eq_pow (· ^ ·) 4 | some ``Nat.pow, 2 => pair ``AstMetric.nat_eq_pow (· ^ ·) 0
  | some ``Max.max, 4   => pair ``AstMetric.nat_eq_max max 2     | some ``Min.min, 4 => pair ``AstMetric.nat_eq_min min 2
  | _, _ => none

private meta partial def unfoldNonArithStep? (e : Expr) : MetaM (Option Expr) := do
  let e := e.consumeMData
  if e.isLet then return some (e.letBody!.instantiate1 e.letValue!).headBeta
  let fn := e.getAppFn.consumeMData; let args := e.getAppArgs
  if fn.isLambda then return some e.headBeta
  if fn.isLet then return some (mkAppN (fn.letBody!.instantiate1 fn.letValue!) args).headBeta
  if isNatArithHead e then return none
  if let .proj s idx inner := fn then
    let mut cur := inner.consumeMData
    for _ in [:8] do
      let p := Expr.proj s idx cur; let fn' ← withTransparency .default (whnfCore p)
      if fn' != p then return some (mkAppN fn' args).headBeta
      let some nxt ← unfoldNonArithStep? cur | break
      cur := nxt.consumeMData
    return none
  if fn.isConstOf ``ite && args.size == 5 then
    return match ← decKnownBool? args[2]! with | some true => some args[3]! | some false => some args[4]! | none => none
  if fn.isConstOf ``cond && args.size == 4 then
    let cW ← withTransparency .default (whnf args[1]!)
    return if cW.isConstOf ``Bool.true then some args[2]! else if cW.isConstOf ``Bool.false then some args[3]! else none
  if let .const nm _ := fn then return ← unfoldConstOnce? e fn nm args
  return none

private meta partial def synthNatEq? (e : Expr) (fuel : Nat := 48) : MetaM (Option (Nat × Expr)) := do
  if fuel == 0 then return none
  let e := e.consumeMData
  if let some n := natLit? e then return some (n, mkNatEqRefl (mkRawNatLit n))
  if !e.hasFVar then
    let w ← withTransparency .default (whnf e)
    return (natLit? w).map fun n => (n, mkNatEqRefl (mkRawNatLit n))
  if let some (lem, op, a, b) := splitNatArithOp? e then
    let some (na, ha) ← synthNatEq? a (fuel - 1) | return none
    let some (nb, hb) ← synthNatEq? b (fuel - 1) | return none
    let n := op na nb; let nl := mkRawNatLit n
    if ha.isAppOf ``Eq.refl && hb.isAppOf ``Eq.refl && !a.hasFVar && !b.hasFVar then return some (n, mkNatEqRefl nl)
    return some (n, mkAppN (mkConst lem) #[a, b, mkRawNatLit na, mkRawNatLit nb, nl, ha, hb, mkNatEqRefl nl])
  if e.isAppOfArity ``Nat.succ 1 then
    let a := e.getArg! 0
    let some (na, ha) ← synthNatEq? a (fuel - 1) | return none
    let nl := mkRawNatLit (na + 1)
    return some (na + 1, mkAppN (mkConst ``AstMetric.nat_eq_succ) #[a, mkRawNatLit na, nl, ha, mkNatEqRefl nl])
  if let some e' ← unfoldNonArithStep? e then return ← synthNatEq? e' (fuel - 1)
  return none

private meta def splitLitAdd? (e : Expr) : Option (Nat × Expr) :=
  if e.isAppOfArity ``Nat.add 2 then (natLit? (e.getArg! 0)).map (·, e.getArg! 1) else none

private meta partial def lowerBoundConst (e : Expr) : Option (Nat × Expr) :=
  let e := e.consumeMData
  if let some n := natLit? e then if n > 0 then some (n, mkLeRefl (mkRawNatLit n)) else none
  else if let some (a, b) := splitNatAdd e then
    match lowerBoundConst a, lowerBoundConst b with
    | some (na, ha), some (nb, hb) => some (na + nb, mkNAddLe (mkRawNatLit na) a (mkRawNatLit nb) b ha hb)
    | some (na, ha), none => some (na, mkNTrans (mkRawNatLit na) a (mkNAdd a b) ha (mkApp2 (mkConst ``AstMetric.nat_nle_add_left_self) a b))
    | none, some (nb, hb) => some (nb, mkNTrans (mkRawNatLit nb) b (mkNAdd a b) hb (mkApp2 (mkConst ``AstMetric.nat_nle_add_right_self) a b))
    | none, none => none
  else if e.isAppOfArity ``Nat.mul 2 || e.isAppOfArity ``HMul.hMul 6 then
    let (a, b) := if e.isAppOfArity ``Nat.mul 2 then (e.getArg! 0, e.getArg! 1) else (e.getArg! 4, e.getArg! 5)
    match lowerBoundConst a, lowerBoundConst b with
    | some (na, ha), some (nb, hb) => some (na * nb, mkAppN (mkConst ``AstMetric.nat_nle_mul) #[mkRawNatLit na, a, mkRawNatLit nb, b, ha, hb])
    | _, _ => none
  else if e.isAppOfArity ``Max.max 4 then
    let (a, b) := (e.getArg! 2, e.getArg! 3)
    let pickL (na : Nat) (ha : Expr) := some (na, mkNTrans (mkRawNatLit na) a e ha (mkApp2 (mkConst ``AstMetric.nat_nle_max_left) a b))
    let pickR (nb : Nat) (hb : Expr) := some (nb, mkNTrans (mkRawNatLit nb) b e hb (mkApp2 (mkConst ``AstMetric.nat_nle_max_right) a b))
    match lowerBoundConst a, lowerBoundConst b with
    | some (na, ha), some (nb, hb) => if na ≥ nb then pickL na ha else pickR nb hb
    | some (na, ha), none => pickL na ha
    | none, some (nb, hb) => pickR nb hb
    | none, none => none
  else none

meta def combineAdd2 (e1 e2 : Expr) : MetaM (Expr × Expr) := do
  match natLit? e1, natLit? e2 with
  | some n1, some n2 => let s := mkRawNatLit (n1 + n2); return (s, mkLeRefl s)
  | some 0, none => return (e2, mkApp (mkConst ``AstMetric.nat_nle_zero_add) e2)
  | none, some 0 => return (e1, mkApp (mkConst ``AstMetric.nat_nle_add_zero) e1)
  | some c1, none =>
      if let some (c2, x) := splitLitAdd? e2 then
        let s := mkRawNatLit (c1 + c2)
        return (mkNAdd s x, mkAppN (mkConst ``AstMetric.nat_nle_add_assoc_lit) #[mkRawNatLit c1, mkRawNatLit c2, x, s, mkNatEqRefl s])
      let s := mkNAdd e1 e2; return (s, mkLeRefl s)
  | none, some c2 =>
      if let some (c1, x) := splitLitAdd? e1 then
        let s := mkRawNatLit (c1 + c2)
        return (mkNAdd s x, mkAppN (mkConst ``AstMetric.nat_nle_add_lit_right) #[mkRawNatLit c1, x, mkRawNatLit c2, s, mkNatEqRefl s])
      return (mkNAdd (mkRawNatLit c2) e1, mkApp2 (mkConst ``AstMetric.nat_nle_add_comm_lit) e1 (mkRawNatLit c2))
  | none, none =>
      match splitLitAdd? e1, splitLitAdd? e2 with
      | some (c1, x), some (c2, y) =>
          let s := mkRawNatLit (c1 + c2)
          return (mkNAdd s (mkNAdd x y), mkAppN (mkConst ``AstMetric.nat_nle_add_lit_add) #[mkRawNatLit c1, x, mkRawNatLit c2, y, s, mkNatEqRefl s])
      | some (c1, x), none => return (mkNAdd (mkRawNatLit c1) (mkNAdd x e2), mkApp3 (mkConst ``AstMetric.nat_nle_add_lit_sym) (mkRawNatLit c1) x e2)
      | none, some (c2, y) => return (mkNAdd (mkRawNatLit c2) (mkNAdd e1 y), mkApp3 (mkConst ``AstMetric.nat_nle_add_sym_lit) e1 (mkRawNatLit c2) y)
      | none, none => let s := mkNAdd e1 e2; return (s, mkLeRefl s)

meta def combineAdd3 (c a b : Expr) : MetaM (Expr × Expr) := do
  match natLit? c, natLit? a, natLit? b with
  | some nc, some na, some nb => let s := mkRawNatLit (nc + na + nb); return (s, mkLeRefl s)
  | some nc, some na, none => combineAdd2 (mkRawNatLit (nc + na)) b
  | _, _, _ =>
      let (ab, hab) ← combineAdd2 c a; let (res, hres) ← combineAdd2 ab b
      if hab.isAppOf ``Nat.le_refl then return (res, hres)
      if hres.isAppOf ``Nat.le_refl then return (res, mkNAddR (mkNAdd c a) ab hab b)
      return (res, mkNTrans (mkNAdd (mkNAdd c a) b) (mkNAdd ab b) res (mkNAddR (mkNAdd c a) ab hab b) hres)

meta def combineAdd4 (c a b d : Expr) : MetaM (Expr × Expr) := do
  match natLit? c, natLit? a, natLit? b, natLit? d with
  | some nc, some na, some nb, some nd => let s := mkRawNatLit (nc + na + nb + nd); return (s, mkLeRefl s)
  | some nc, some na, some nb, none => combineAdd2 (mkRawNatLit (nc + na + nb)) d
  | _, _, _, _ =>
      let (cab, hcab) ← combineAdd3 c a b; let (res, hres) ← combineAdd2 cab d
      if hcab.isAppOf ``Nat.le_refl then return (res, hres)
      if hres.isAppOf ``Nat.le_refl then return (res, mkNAddR (mkNAdd (mkNAdd c a) b) cab hcab d)
      return (res, mkNTrans (mkNAdd (mkNAdd (mkNAdd c a) b) d) (mkNAdd cab d) res (mkNAddR (mkNAdd (mkNAdd c a) b) cab hcab d) hres)

meta def combineMax2 (b1 b2 : Expr) : MetaM (Expr × Expr × Expr) := do
  match natLit? b1, natLit? b2 with
  | some n1, some n2 => let m := max n1 n2; return (mkRawNatLit m, mkBleRefl n1 m, mkBleRefl n2 m)
  | some 0, none => return (b2, mkApp (mkConst ``Nat.zero_le) b2, mkLeRefl b2)
  | none, some 0 => return (b1, mkLeRefl b1, mkApp (mkConst ``Nat.zero_le) b1)
  | some n1, none =>
      if let some (lb2, hlb2) := lowerBoundConst b2 then
        if n1 ≤ lb2 then return (b2, mkNTrans (mkRawNatLit n1) (mkRawNatLit lb2) b2 (mkBleRefl n1 lb2) hlb2, mkLeRefl b2)
  | none, some n2 =>
      if let some (lb1, hlb1) := lowerBoundConst b1 then
        if n2 ≤ lb1 then return (b1, mkLeRefl b1, mkNTrans (mkRawNatLit n2) (mkRawNatLit lb1) b1 (mkBleRefl n2 lb1) hlb1)
  | none, none =>
      if b1 == b2 then return (b1, mkLeRefl b1, mkLeRefl b2)
      if let (some (c1, x1), some (c2, x2)) := (splitLitAdd? b1, splitLitAdd? b2) then
        if x1 == x2 then
          if c1 ≤ c2 then return (b2, mkNAddR (mkRawNatLit c1) (mkRawNatLit c2) (mkBleRefl c1 c2) x1, mkLeRefl b2)
          else return (b1, mkLeRefl b1, mkNAddR (mkRawNatLit c2) (mkRawNatLit c1) (mkBleRefl c2 c1) x1)
  return (← mkAppM ``Max.max #[b1, b2], mkApp2 (mkConst ``AstMetric.nat_nle_max_left) b1 b2, mkApp2 (mkConst ``AstMetric.nat_nle_max_right) b1 b2)

meta def combineMul (k e : Expr) : MetaM (Expr × Expr) := do
  match (← whnfNatLit? k), natLit? e with
  | some nk, some ne =>
      let p := mkRawNatLit (nk * ne)
      if k.hasFVar then
        if let some (_, hk) ← synthNatEq? k then
          let heq := mkAppN (mkConst ``AstMetric.nat_eq_mul) #[k, e, mkRawNatLit nk, mkRawNatLit ne, p, hk, mkNatEqRefl (mkRawNatLit ne), mkNatEqRefl p]
          return (p, mkApp3 (mkConst ``AstMetric.nat_nle_of_eq) (mkNMul k e) p heq)
      return (p, mkLeRefl p)
  | some 0, none => return (mkRawNatLit 0, mkApp (mkConst ``AstMetric.nat_nle_zero_mul) e)
  | none, some 0 => return (mkRawNatLit 0, mkApp (mkConst ``AstMetric.nat_nle_mul_zero) k)
  | some 1, none => return (e, mkApp (mkConst ``AstMetric.nat_nle_one_mul) e)
  | _, _ => let p := mkNMul k e; return (p, mkLeRefl p)

private meta def combineNAddMulCore (preLhs preRes prePrf k b : Expr) : MetaM (Expr × Expr) := do
  let (kb, hkb) ← combineMul k b; let (res, hres) ← combineAdd2 preRes kb
  if prePrf.isAppOf ``Nat.le_refl && hkb.isAppOf ``Nat.le_refl then return (res, hres)
  let hadd := mkNAddLe preLhs preRes (mkNMul k b) kb prePrf hkb
  if hres.isAppOf ``Nat.le_refl then return (res, hadd)
  return (res, mkNTrans (mkNAdd preLhs (mkNMul k b)) (mkNAdd preRes kb) res hadd hres)

meta def combineAddMulCore (preRes prePrf k b : Expr) : MetaM (Expr × Expr) := do
  let (kb, hkb) ← combineMul k b; let (res, hres) ← combineAdd2 preRes kb
  return (res, ← mkAppM ``Nat.le_trans #[← mkAppM ``Nat.add_le_add #[prePrf, hkb], hres])

meta def combineAdd2Mul (c a k b : Expr) : MetaM (Expr × Expr) := do
  let (ca, hca) ← combineAdd2 c a; combineNAddMulCore (mkNAdd c a) ca hca k b

meta def combineAdd3Mul (c a d k b : Expr) : MetaM (Expr × Expr) := do
  let (cad, hcad) ← combineAdd3 c a d; combineNAddMulCore (mkNAdd (mkNAdd c a) d) cad hcad k b

meta def combineAdd2MulAdd (c l k p mk : Expr) : MetaM (Expr × Expr) := do
  let (pm, hpm) ← combineAdd2 p mk; let (kpm, hkpm) ← combineMul k pm
  let hkpm' := mkNTrans (mkNMul k (mkNAdd p mk)) (mkNMul k pm) kpm (mkAppN (mkConst ``AstMetric.nat_nle_mul_left) #[k, mkNAdd p mk, pm, hpm]) hkpm
  let (cl, hcl) ← combineAdd2 c l; let (res, hres) ← combineAdd2 cl kpm
  return (res, mkNTrans (mkNAdd (mkNAdd c l) (mkNMul k (mkNAdd p mk))) (mkNAdd cl kpm) res (mkNAddLe (mkNAdd c l) cl (mkNMul k (mkNAdd p mk)) kpm hcl hkpm') hres)

/-! ## §2. Metric Context & DAG Memoization State -/

inductive MetricKind where
  | exprM (hdr : Array Expr) (sp : Expr)
  | compM (hdr : Array Expr) (sp : Expr)
  | exprQF (hdr : Array Expr) (qOp spT spM hTM : Expr)
  | compQF (hdr : Array Expr) (qOp spT spM hTM : Expr)
  | exprW (hdr : Array Expr) (sp : Expr)
  | compW (hdr : Array Expr) (sp : Expr)

meta def MetricKind.tag : MetricKind → Nat
  | .exprM _ _ => 0 | .compM _ _ => 1 | .exprQF _ _ _ _ _ => 2 | .compQF _ _ _ _ _ => 3 | .exprW _ _ => 4 | .compW _ _ => 5
meta def MetricKind.isWork : MetricKind → Bool | .exprW _ _ | .compW _ _ => true | _ => false
meta def MetricKind.isComp : MetricKind → Bool | .compM _ _ | .compQF _ _ _ _ _ | .compW _ _ => true | _ => false
meta def MetricKind.header : MetricKind → Array Expr
  | .exprM h _ | .compM h _ | .exprQF h _ _ _ _ | .compQF h _ _ _ _ | .exprW h _ | .compW h _ => h
meta def MetricKind.specForNode : MetricKind → Expr
  | .exprM _ sp | .compM _ sp | .exprW _ sp | .compW _ sp | .exprQF _ _ _ sp _ | .compQF _ _ _ sp _ => sp
meta def MetricKind.memoKey (k : MetricKind) (ast : Expr) : Nat × Expr × Expr :=
  match k with
  | .exprM _ sp | .compM _ sp | .exprW _ sp | .compW _ sp => (k.tag, sp, ast)
  | .exprQF _ qOp spT spM _ | .compQF _ qOp spT spM _ => (k.tag, mkApp2 qOp spT spM, ast)
meta def MetricKind.toExprKind : MetricKind → MetricKind
  | .exprM h s | .compM h s => .exprM h s | .exprQF h q t m l | .compQF h q t m l => .exprQF h q t m l | .exprW h s | .compW h s => .exprW h s
meta def MetricKind.mkAppOn (k : MetricKind) (ast : Expr) : MetaM Expr :=
  let pfx := k.header[:5].toArray.map some
  match k with
  | .exprM _ sp => mkAppOptM ``astExprM (pfx ++ #[some sp, none, none, some ast])
  | .compM _ sp => mkAppOptM ``astCompM (pfx ++ #[some sp, none, none, some ast])
  | .exprQF _ qOp spT spM _ => mkAppOptM ``astExprQF (pfx ++ #[some qOp, some spT, some spM, none, none, some ast])
  | .compQF _ qOp spT spM _ => mkAppOptM ``astCompQF (pfx ++ #[some qOp, some spT, some spM, none, none, some ast])
  | .exprW _ sp => mkAppOptM ``astExprW (pfx ++ #[some sp, none, none, some ast])
  | .compW _ sp => mkAppOptM ``astCompW (pfx ++ #[some sp, none, none, some ast])

meta structure MetaConstTbl where
  cVar : Nat
  cUnit : Nat
  cBool : Nat
  cNat : Option Nat
  cNone : Nat
  cNil : Nat
  cNot : Nat
  cFst : Nat
  cSnd : Nat
  cInl : Nat
  cInr : Nat
  cSome : Nat
  cLen : Nat
  cTconst : Nat
  cMulK : Option Nat
  cDivK : Option Nat
  cModK : Option Nat
  cAdd : Nat
  cSub : Nat
  cLt : Nat
  cEqN : Nat
  cAnd : Nat
  cPair : Nat
  cCons : Nat
  cTake : Nat
  cTget : Nat
  cLetE : Nat
  cAppendL : Option Nat
  cFindB : Option Nat
  cAnyB : Option Nat
  cMapB : Option Nat
  cIte : Nat
  cCaseOpt : Nat
  cCaseSum : Nat
  cTset : Nat
  cFoldrB : Option Nat

private meta def tightMetaConstTbl : MetaConstTbl where
  cVar := 6; cUnit := 4; cBool := 4; cNat := some 4; cNone := 4; cNil := 11
  cNot := 8; cFst := 9; cSnd := 9; cInl := 16; cInr := 16; cSome := 16; cLen := 5; cTconst := 13
  cMulK := some 8; cDivK := some 8; cModK := some 8
  cAdd := 10; cSub := 10; cLt := 11; cEqN := 15; cAnd := 10; cPair := 18
  cCons := 28; cTake := 19; cTget := 26; cLetE := 6
  cAppendL := some 37; cFindB := some 49; cAnyB := some 52; cMapB := some 52
  cIte := 6; cCaseOpt := 21; cCaseSum := 39; cTset := 52; cFoldrB := some 38

private meta def macroMetaConstTbl : MetaConstTbl where
  cVar := 6; cUnit := 4; cBool := 4; cNat := some 4; cNone := 4; cNil := 11
  cNot := 20; cFst := 21; cSnd := 21; cInl := 28; cInr := 28; cSome := 28; cLen := 17; cTconst := 25
  cMulK := some 20; cDivK := some 20; cModK := some 20
  cAdd := 34; cSub := 34; cLt := 35; cEqN := 39; cAnd := 34; cPair := 42
  cCons := 52; cTake := 43; cTget := 50; cLetE := 6
  cAppendL := some 61; cFindB := some 59; cAnyB := some 59; cMapB := some 64
  cIte := 18; cCaseOpt := 33; cCaseSum := 51; cTset := 88; cFoldrB := some 181

private meta def varCountMetaConstTbl : MetaConstTbl where
  cVar := 1; cUnit := 0; cBool := 0; cNat := some 0; cNone := 0; cNil := 0
  cNot := 0; cFst := 0; cSnd := 0; cInl := 0; cInr := 0; cSome := 0; cLen := 0; cTconst := 0
  cMulK := some 0; cDivK := some 0; cModK := some 0
  cAdd := 0; cSub := 0; cLt := 0; cEqN := 0; cAnd := 0; cPair := 0
  cCons := 0; cTake := 0; cTget := 0; cLetE := 0
  cAppendL := some 0; cFindB := some 0; cAnyB := some 0; cMapB := some 0
  cIte := 0; cCaseOpt := 0; cCaseSum := 0; cTset := 0; cFoldrB := some 0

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
  exprZeroMemo : Std.HashMap Expr (Option Expr) := {}
  nonOpZeroMemo : Std.HashMap Expr (Option Expr) := {}
  nonOpLeMemo : Std.HashMap Expr (Option (MetaConstTbl × Expr × Expr)) := {}
  constOpMemo : Std.HashMap Expr (Option (Nat × Expr)) := {}
  tinyAliasHeads : Std.HashMap Name (Option (Nat × Bool)) := {}
  opPredTrueMemo : Std.HashMap Expr Bool := {}
  qOpFalseBoolMemo : Std.HashMap Expr Bool := {}
  qOpFalseMemo : Std.HashMap Expr Expr := {}
  specLvls : Std.HashMap Expr (List Level) := {}
  freshIdx : Nat := 0
  visitCount : Nat := 0
  lamUnfoldCount : Nat := 0

abbrev AstM := StateRefT AstState MetaM

private meta def getSpecLvls (sp : Expr) : AstM (List Level) := do
  if let some lvls := (← get).specLvls.get? sp then return lvls
  let lvls := (← withTransparency .reducible (whnf (← inferType sp))).getAppFn.constLevels!
  modify fun s => { s with specLvls := s.specLvls.insert sp lvls }; return lvls

meta def withLatestCtx {α : Type} (k : AstM α) : AstM α := do
  let st ← get; let cur ← getLCtx
  if st.branchDecls.isEmpty then
    if cur.decls.size == st.hoistLCtx.decls.size then return ← k
    withLCtx st.hoistLCtx (← getLocalInstances) k
  else
    if cur.decls.size == st.hoistLCtx.decls.size + st.branchDecls.size && cur.contains st.branchDecls.back!.1 then return ← k
    withLCtx (st.branchDecls.foldl (init := st.hoistLCtx) fun lc (id, nm, ty) => lc.mkLocalDecl id nm ty) (← getLocalInstances) k

meta def canHoist (e : Expr) : AstM Bool := do
  let st ← get
  return st.branchDecls.isEmpty || !e.hasAnyFVar (fun fv => st.branchDecls.any (fun (id, _, _) => id == fv))

meta def hoistProof (prop prf : Expr) : AstM Expr := do
  let st ← get; let fvId ← mkFreshFVarId; let name := Name.mkSimple s!"_autoAst_{st.freshIdx}"
  modify fun s => { s with hoistLCtx := s.hoistLCtx.mkLocalDecl fvId name prop
                           hoisted := s.hoisted.push (fvId, name, prop, prf), freshIdx := s.freshIdx + 1 }
  return mkFVar fvId

private meta def wrapId (prop prf : Expr) : Expr := mkApp2 (mkConst ``id [Level.zero]) prop prf

/-- Exact tree use count (capped at 2) in O(|DAG|) time: every compound DAG node is expanded
    at most twice, so `fvarCount[id] == 1` iff `id` has a unique path occurrence. -/
private meta def addReachableUses (targetSet : Std.HashSet FVarId) (e : Expr)
    (visitCount : Std.HashMap Expr Nat) (fvarCount : Std.HashMap FVarId Nat) :
    Std.HashMap Expr Nat × Std.HashMap FVarId Nat := Id.run do
  if !e.hasFVar then return (visitCount, fvarCount)
  let mut vc := visitCount
  let mut fc := fvarCount
  let mut stack : Array Expr := #[e]
  while !stack.isEmpty do
    let cur := stack.back!
    stack := stack.pop
    if !cur.hasFVar then continue
    match cur with
    | .fvar id =>
        if targetSet.contains id then
          let c := fc.getD id 0
          if c < 2 then fc := fc.insert id (c + 1)
    | _ =>
        let v := vc.getD cur 0
        if v >= 2 then continue
        vc := vc.insert cur (v + 1)
        match cur with
        | .app f a => stack := stack.push a; stack := stack.push f
        | .lam _ t b _ | .forallE _ t b _ => stack := stack.push b; stack := stack.push t
        | .letE _ t v b _ => stack := stack.push b; stack := stack.push v; stack := stack.push t
        | .mdata _ b | .proj _ _ b => stack := stack.push b
        | _ => pure ()
  return (vc, fc)

private meta def optMaxNat (a b : Option Nat) : Option Nat :=
  match a, b with
  | none, x | x, none => x
  | some x, some y => some (max x y)

private meta def maxDepLvlMemo (multiLvl : Std.HashMap FVarId Nat)
    (singleMaxLvl : Std.HashMap FVarId (Option Nat))
    (memo : Std.HashMap Expr (Option Nat)) (e : Expr) :
    Option Nat × Std.HashMap Expr (Option Nat) := Id.run do
  if !e.hasFVar then return (none, memo)
  if let some hit := memo.get? e then return (hit, memo)
  let mut m := memo
  let mut stack : Array (Expr × Bool) := #[(e, false)]
  while !stack.isEmpty do
    let (cur, done) := stack.back!
    stack := stack.pop
    if !cur.hasFVar || m.contains cur then continue
    if !done then
      match cur with
      | .fvar id =>
          let r := match multiLvl.get? id with
            | some l => some l
            | none => singleMaxLvl.getD id none
          m := m.insert cur r
      | .app f a =>
          stack := stack.push (cur, true)
          if f.hasFVar && !m.contains f then stack := stack.push (f, false)
          if a.hasFVar && !m.contains a then stack := stack.push (a, false)
      | .lam _ t b _ | .forallE _ t b _ =>
          stack := stack.push (cur, true)
          if t.hasFVar && !m.contains t then stack := stack.push (t, false)
          if b.hasFVar && !m.contains b then stack := stack.push (b, false)
      | .letE _ t v b _ =>
          stack := stack.push (cur, true)
          if t.hasFVar && !m.contains t then stack := stack.push (t, false)
          if v.hasFVar && !m.contains v then stack := stack.push (v, false)
          if b.hasFVar && !m.contains b then stack := stack.push (b, false)
      | .mdata _ b | .proj _ _ b =>
          stack := stack.push (cur, true)
          if b.hasFVar && !m.contains b then stack := stack.push (b, false)
      | _ => m := m.insert cur none
    else
      let r := match cur with
        | .app f a => optMaxNat (m.getD f none) (m.getD a none)
        | .lam _ t b _ | .forallE _ t b _ => optMaxNat (m.getD t none) (m.getD b none)
        | .letE _ t v b _ => optMaxNat (optMaxNat (m.getD t none) (m.getD v none)) (m.getD b none)
        | .mdata _ b | .proj _ _ b => m.getD b none
        | _ => none
      m := m.insert cur r
  return (m.getD e none, m)

private meta def substFVarsMemo (map : Std.HashMap FVarId Expr)
    (memo : Std.HashMap Expr Expr) (e : Expr) : Expr × Std.HashMap Expr Expr := Id.run do
  if map.isEmpty || !e.hasFVar then return (e, memo)
  if let some hit := memo.get? e then return (hit, memo)
  let mut m := memo
  let mut stack : Array (Expr × Bool) := #[(e, false)]
  while !stack.isEmpty do
    let (cur, done) := stack.back!
    stack := stack.pop
    if !cur.hasFVar || m.contains cur then continue
    if !done then
      match cur with
      | .fvar id =>
          m := m.insert cur (map.getD id cur)
      | .app f a =>
          stack := stack.push (cur, true)
          if f.hasFVar && !m.contains f then stack := stack.push (f, false)
          if a.hasFVar && !m.contains a then stack := stack.push (a, false)
      | .lam _ t b _ | .forallE _ t b _ =>
          stack := stack.push (cur, true)
          if t.hasFVar && !m.contains t then stack := stack.push (t, false)
          if b.hasFVar && !m.contains b then stack := stack.push (b, false)
      | .letE _ t v b _ =>
          stack := stack.push (cur, true)
          if t.hasFVar && !m.contains t then stack := stack.push (t, false)
          if v.hasFVar && !m.contains v then stack := stack.push (v, false)
          if b.hasFVar && !m.contains b then stack := stack.push (b, false)
      | .mdata _ b | .proj _ _ b =>
          stack := stack.push (cur, true)
          if b.hasFVar && !m.contains b then stack := stack.push (b, false)
      | _ => m := m.insert cur cur
    else
      let getR (x : Expr) : Expr := if !x.hasFVar then x else m.getD x x
      let r := match cur with
        | .app f a => cur.updateApp! (getR f) (getR a)
        | .lam _ t b _ => cur.updateLambdaE! (getR t) (getR b)
        | .forallE _ t b _ => cur.updateForallE! (getR t) (getR b)
        | .letE _ t v b _ => cur.updateLetE! (getR t) (getR v) (getR b)
        | .mdata _ b => cur.updateMData! (getR b)
        | .proj _ _ b => cur.updateProj! (getR b)
        | _ => cur
      m := m.insert cur r
  return (m.getD e e, m)

private meta partial def assignAndProjs (hoisted : Array (FVarId × Name × Expr × Expr))
    (idxs : Array Nat) (lo hi : Nat) (path : Expr) (pm : Std.HashMap FVarId Expr) :
    Std.HashMap FVarId Expr :=
  if hi - lo <= 1 then
    pm.insert hoisted[idxs[lo]!]!.1 path
  else
    let mid := (lo + hi) / 2
    let pm := assignAndProjs hoisted idxs lo mid (Expr.proj ``And 0 path) pm
    assignAndProjs hoisted idxs mid hi (Expr.proj ``And 1 path) pm

private meta partial def buildAndTree (payloads : Array (Expr × Expr)) (lo hi : Nat) :
    Expr × Expr :=
  if hi - lo <= 1 then
    payloads[lo]!
  else
    let mid := (lo + hi) / 2
    let (pL, hL) := buildAndTree payloads lo mid
    let (pR, hR) := buildAndTree payloads mid hi
    (mkApp2 (mkConst ``And) pL pR, mkApp4 (mkConst ``And.intro) pL pR hL hR)

/-- Eliminate dead hoists (`c == 0`), inline single-use hoists (`c == 1`) with `@id prop prf`
    type-annotation firewalls (zero `letE` binder / zero de Bruijn shift), and pack multi-use
    hoists (`c >= 2`) by topological dependency level into one `letE` per level via a balanced
    binary `And` tree with `Expr.proj ``And 0/1` projections. -/
meta def wrapHoisted (hoisted : Array (FVarId × Name × Expr × Expr)) (body : Expr) : Expr :=
  if hoisted.isEmpty then body
  else Id.run do
    let n := hoisted.size
    let mut targetSet : Std.HashSet FVarId := {}
    for (fvId, _, _, _) in hoisted do
      targetSet := targetSet.insert fvId
    let (vc0, fc0) := addReachableUses targetSet body {} {}
    let mut vc := vc0
    let mut fc := fc0
    for idx in [:n] do
      let k := n - 1 - idx
      let (fvId, _, prop, prf) := hoisted[k]!
      if fc.getD fvId 0 > 0 then
        let (vc1, fc1) := addReachableUses targetSet prop vc fc
        let (vc2, fc2) := addReachableUses targetSet prf vc1 fc1
        vc := vc2
        fc := fc2
    let mut multiLvl : Std.HashMap FVarId Nat := {}
    let mut singleMaxLvl : Std.HashMap FVarId (Option Nat) := {}
    let mut depMemo : Std.HashMap Expr (Option Nat) := {}
    let mut levels : Array (Array Nat) := #[]
    let mut hasAny := false
    for k in [:n] do
      let (fvId, _, prop, prf) := hoisted[k]!
      let c := fc.getD fvId 0
      if c == 0 then continue
      hasAny := true
      let (lp, dm1) := maxDepLvlMemo multiLvl singleMaxLvl depMemo prop
      let (lr, dm2) := maxDepLvlMemo multiLvl singleMaxLvl dm1 prf
      depMemo := dm2
      let dLvl := optMaxNat lp lr
      if c == 1 then
        singleMaxLvl := singleMaxLvl.insert fvId dLvl
      else
        let myLvl := match dLvl with | none => 0 | some l => l + 1
        multiLvl := multiLvl.insert fvId myLvl
        while levels.size <= myLvl do
          levels := levels.push #[]
        levels := levels.set! myLvl (levels[myLvl]!.push k)
    if !hasAny then return body
    let numLevels := levels.size
    let mut lvlFvIds : Array FVarId := Array.mkEmpty numLevels
    let mut substMap : Std.HashMap FVarId Expr := {}
    for l in [:numLevels] do
      let idxs := levels[l]!
      let lvlFvId := hoisted[idxs[0]!]!.1
      lvlFvIds := lvlFvIds.push lvlFvId
      substMap := assignAndProjs hoisted idxs 0 idxs.size (mkFVar lvlFvId) substMap
    let mut substMemo : Std.HashMap Expr Expr := {}
    let mut multiPayloads : Std.HashMap Nat (Name × Expr × Expr) := {}
    for k in [:n] do
      let (fvId, nm, prop, prf) := hoisted[k]!
      let c := fc.getD fvId 0
      if c == 0 then continue
      let (prop', sm1) := substFVarsMemo substMap substMemo prop
      let (prf', sm2) := substFVarsMemo substMap sm1 prf
      substMemo := sm2
      if c == 1 then
        substMap := substMap.insert fvId (wrapId prop' prf')
      else
        multiPayloads := multiPayloads.insert k (nm, prop', prf')
    let (body', _) := substFVarsMemo substMap substMemo body
    if numLevels == 0 then return body'
    let lvlFVars := lvlFvIds.map mkFVar
    let mut acc := body'.abstract lvlFVars
    for idx in [:numLevels] do
      let l := numLevels - 1 - idx
      let idxs := levels[l]!
      if idxs.size == 1 then
        let (nm, prop', prf') := multiPayloads.get! idxs[0]!
        acc := Expr.letE nm (prop'.abstractRange l lvlFVars) (prf'.abstractRange l lvlFVars) acc true
      else
        let payloads := idxs.map fun k =>
          let (_, prop', prf') := multiPayloads.get! k
          (prop', prf')
        let (conjProp, conjPrf) := buildAndTree payloads 0 payloads.size
        let nm := Name.mkSimple s!"_astLvl_{l}"
        acc := Expr.letE nm (conjProp.abstractRange l lvlFVars) (conjPrf.abstractRange l lvlFVars) acc true
    return acc

private meta def abstractFVars (fvs : Array (FVarId × Name × Expr)) (e : Expr) : Expr :=
  fvs.reverse.foldl (init := e) fun acc (fvId, bName, bTy) => Expr.lam bName bTy (acc.abstract #[mkFVar fvId]) .default

private meta def withBranchBinders {α : Type} (n : Nat) (fnExpr : Expr) (f : Expr → AstM α) : AstM (Array (FVarId × Name × Expr) × α) := do
  let mut cur := fnExpr.consumeMData; let mut fvs : Array (FVarId × Name × Expr) := #[]
  for _ in [:n] do
    let fvId ← mkFreshFVarId
    let (bName, bTy, next) ← if cur.isLambda then pure (cur.bindingName!, cur.bindingDomain!, (cur.bindingBody!.instantiate1 (mkFVar fvId)).consumeMData)
      else withLatestCtx do
        let ty ← withTransparency .default (whnf (← inferType cur))
        unless ty.isForall do throwError "auto_ast: expected function type for branch minor, got:{indentD ty}"
        return (ty.bindingName!, ty.bindingDomain!, mkApp cur (mkFVar fvId))
    fvs := fvs.push (fvId, bName, bTy)
    modify fun s => { s with branchDecls := s.branchDecls.push (fvId, bName, bTy) }
    cur := next
  let res ← f cur
  modify fun s => { s with branchDecls := s.branchDecls.shrink (s.branchDecls.size - fvs.size) }
  return (fvs, res)

meta def withBranchArity (n : Nat) (fnExpr : Expr) (f : Expr → AstM (Expr × Expr)) : AstM (Expr × Expr) := do
  let (fvs, (b, h)) ← withBranchBinders n fnExpr f
  if b.hasAnyFVar (fun fv => fvs.any (fun (id, _, _) => id == fv)) then throwError "auto_ast: branch bound depends on branch-local variable"
  return (b, abstractFVars fvs h)

private meta def isAstExprOrCompFast (e : Expr) : MetaM Bool := do
  let fn := (← inferType e).getAppFn
  return fn.isConstOf ``ReductionDsl.Expr || fn.isConstOf ``ReductionDsl.Comp

/-- Match `(fun (x₁ : Var ...) ... (x_k : Var ...) => body) a₁ ... a_k`, optionally wrapped inside
    `Comp`/`Expr`-transformer applications `F₁ ... (F_m ((fun x => body) vArgs))` (e.g.
    `liftPrimComp`, `mapComp`, `reSampC`). Keeping `x` un-substituted avoids quadratic copying
    of nested `letV`/`bindV` continuations and their `Ext.step` chains. -/
private meta def splitVarLamApp? (e : Expr) : MetaM (Option (Array Expr × Expr × Array Expr)) := do
  let mut cur := e.consumeMData
  let mut wrappers : Array Expr := #[]
  for _ in [:5] do
    let fn := cur.getAppFn.consumeMData
    let args := cur.getAppArgs
    if fn.isLambda && args.size ≥ 1 then
      let mut nVar := 0; let mut curFn := fn
      while nVar < args.size && curFn.isLambda do
        let dom := curFn.bindingDomain!
        if !dom.hasLooseBVars then
          let domTy ← withTransparency .reducible (whnf dom)
          if domTy.isAppOf ``ReductionDsl.Var then
            nVar := nVar + 1; curFn := curFn.bindingBody!
          else break
        else break
      if nVar == args.size then
        return some (wrappers, fn, args)
      return none
    if let some nm := fn.constName? then
      if args.size ≥ 1 then
        if nm == ``ReductionDsl.Expr.renameM || nm == ``ReductionDsl.Comp.renameM ||
           nm == ``ite || nm == ``dite || nm == ``cond ||
           nm.getString! == "casesOn" || nm.getString! == "recOn" || nm.getString! == "rec" then
          return none
        if nm.getPrefix == ``ReductionDsl.Expr || nm.getPrefix == ``ReductionDsl.Comp then
          if let some (.ctorInfo _) := (← getEnv).find? nm then return none
        let last := args.back!.consumeMData
        if ← isAstExprOrCompFast last then
          wrappers := wrappers.push (mkAppN fn (args[:args.size - 1].toArray))
          cur := last
          continue
    return none
  return none

private meta def getIndElimInfo? (nm : Name) (args : Array Expr) :
    MetaM (Option (InductiveVal × Bool × Nat × Nat × Nat × Nat)) := do
  let sfx := nm.getString!
  if sfx != "casesOn" && sfx != "rec" then return none
  let isRec := sfx == "rec"
  let some (.inductInfo indInfo) := (← getEnv).find? nm.getPrefix | return none
  let numParams := indInfo.numParams; let numMinors := indInfo.ctors.length
  if (!isRec || !indInfo.isRec) && indInfo.numIndices == 0 && numMinors ≥ 1 &&
      args.size == numParams + 1 + numMinors + 1 then
    let majorIdx := if isRec then numParams + 1 + numMinors else numParams + 1
    let minorStart := if isRec then numParams + 1 else numParams + 2
    return some (indInfo, isRec, numParams, numMinors, majorIdx, minorStart)
  return none

private meta def mkIndElimProof (fn : Expr) (nm : Name) (args : Array Expr)
    (isRec : Bool) (numParams majorIdx : Nat) (motive : Expr) (prfMinors : Array Expr) : Expr :=
  let lvls := fn.constLevels!
  let lvlsProp := if lvls.isEmpty then lvls else Level.zero :: lvls.tail!
  let pfx := (args[:numParams].toArray).push motive
  let rest := if isRec then prfMinors.push args[majorIdx]! else #[args[majorIdx]!] ++ prfMinors
  mkAppN (mkConst nm lvlsProp) (pfx ++ rest)

meta def isAstExprOrComp (e : Expr) : MetaM Bool := do
  let fn := (← inferType e).getAppFn
  return fn.isConstOf ``ReductionDsl.Expr || fn.isConstOf ``ReductionDsl.Comp

meta partial def unfoldHeadOne? (e : Expr) : MetaM (Option Expr) := do
  let e := e.consumeMData
  if e.isLet then return some (e.letBody!.instantiate1 e.letValue!)
  let fn := e.getAppFn.consumeMData; let args := e.getAppArgs
  if fn.isLambda then return some e.headBeta
  if fn.isLet then return some (mkAppN (fn.letBody!.instantiate1 fn.letValue!) args).headBeta
  if let .proj s idx inner := fn then
    let mut cur := inner.consumeMData
    for _ in [:6] do
      let p := Expr.proj s idx cur; let fn' ← withTransparency .default (whnfCore p)
      if fn' != p then return some (mkAppN fn' args).headBeta
      let some nxt ← unfoldHeadOne? cur | break
      cur := nxt.consumeMData
    return none
  if let .const nm _ := fn then
    if nm == ``ReductionDsl.Expr.renameM || nm == ``ReductionDsl.Comp.renameM || nm == ``ite || nm == ``dite || nm == ``cond ||
       nm.getString! == "casesOn" || nm.getString! == "recOn" || nm.getString! == "rec" then return none
    if nm.getPrefix == ``ReductionDsl.Expr || nm.getPrefix == ``ReductionDsl.Comp then
      if let some (.ctorInfo _) := (← getEnv).find? nm then return none
    if let some e' ← unfoldConstOnce? e fn nm args then return some e'
    if args.size > 0 then
      let lastIdx := args.size - 1; let mut curLast := args[lastIdx]!.consumeMData
      if ← isAstExprOrComp curLast then
        for _ in [:8] do
          let lFn := curLast.getAppFn.consumeMData
          let nextLast? ← if lFn.isConstOf ``ReductionDsl.Expr.renameM || lFn.isConstOf ``ReductionDsl.Comp.renameM then
            let w ← withTransparency .default (whnfCore curLast)
            if w != curLast then pure (some w)
            else
              let rArgs := curLast.getAppArgs
              if rArgs.size > 0 then
                match ← unfoldHeadOne? rArgs.back! with
                | some inner' => pure (some (← withTransparency .default (whnfCore (mkAppN lFn (rArgs.set! (rArgs.size - 1) inner')))))
                | none => pure none
              else pure none
          else unfoldHeadOne? curLast
          let some nextLast := nextLast? | break
          curLast := nextLast.consumeMData
          let e1 := mkAppN fn (args.set! lastIdx curLast); let e2 ← withTransparency .default (whnfCore e1)
          if e2 != e1 then return some e2
  return none

private meta def splitBinNat? (e : Expr) : Option (Bool × Expr × Expr) :=
  match e.getAppFn.constName?, e.getAppArgs.size with
  | some ``HAdd.hAdd, 6 => some (true, e.getArg! 4, e.getArg! 5) | some ``Nat.add, 2 => some (true, e.getArg! 0, e.getArg! 1)
  | some ``HMul.hMul, 6 => some (false, e.getArg! 4, e.getArg! 5) | some ``Nat.mul, 2 => some (false, e.getArg! 0, e.getArg! 1)
  | _, _ => none

meta partial def evalNat? (e : Expr) : MetaM (Option Nat) := do
  let e := e.consumeMData
  if let some n := natLit? e then return some n
  if let some (isAdd, x, y) := splitBinNat? e then
    if let (some a, some b) := (← evalNat? x, ← evalNat? y) then return some (if isAdd then a + b else a * b)
  if e.isAppOfArity ``Nat.succ 1 then return (← evalNat? (e.getArg! 0)).map (· + 1)
  let w ← withTransparency .default (whnf e)
  if let some n := natLit? w then return some n
  if w != e && ((splitBinNat? w).isSome || w.isAppOfArity ``Nat.succ 1) then return ← evalNat? w
  return none

meta def evalCost (cExpr : Expr) : AstM (Expr × Expr) := do
  if let some hit := (← get).costMemo.get? cExpr then return hit
  if let some hit := (← get).localBounds.get? cExpr then
    modify fun s => { s with costMemo := s.costMemo.insert cExpr hit }; return hit
  let hoistLit (n : Nat) (prf : Expr) : AstM (Expr × Expr) := do
    let l := mkRawNatLit n
    if ← canHoist cExpr then return (l, ← hoistProof (mkNleProp cExpr l) prf)
    return (l, prf)
  let mkLit (n : Nat) := hoistLit n (mkLeRefl (mkRawNatLit n))
  let res ← do
    if let some (n, hEq) ← synthNatEq? cExpr then
      let l := mkRawNatLit n
      hoistLit n (if hEq.isAppOf ``Eq.refl then mkLeRefl l else mkApp3 (mkConst ``AstMetric.nat_nle_of_eq) cExpr l hEq)
    else if let some n ← evalNat? cExpr then mkLit n
    else
      let projHit? ← match cExpr with
        | .app projFn arg => pure ((← get).localBounds.get? (mkApp (← withTransparency .default (whnf projFn)) arg).headBeta)
        | _ => pure none
      if let some hit := projHit? then pure hit
      else
        let w ← withTransparency .default (whnf cExpr)
        if let some n := natLit? w then mkLit n
        else if let some hit := (← get).localBounds.get? w then pure hit
        else
          try
            let (r, _) ← dsimp w (← Simp.mkContext)
            if let some n := natLit? r then mkLit n
            else if let some hit := (← get).localBounds.get? r then pure hit
            else if r != cExpr && (← canHoist cExpr) && (← canHoist r) then pure (r, ← hoistProof (mkNleProp cExpr r) (mkLeRefl r))
            else pure (r, mkLeRefl r)
          catch _ => pure (w, mkLeRefl w)
  modify fun s => { s with costMemo := s.costMemo.insert cExpr res }; return res

meta def evalSpecField (sp : Expr) (projName : Name) (extraArg? : Option Expr := none) : AstM (Expr × Expr) := do
  let base ← mkAppM projName #[sp]; evalCost (match extraArg? with | some a => mkApp base a | none => base)

private meta def evalSpecFieldHdr (lvls : List Level) (hdr : Array Expr) (sp : Expr) (projName : Name) (extraArg? : Option Expr := none) : AstM (Expr × Expr) := do
  let base := mkAppN (mkConst projName lvls) (hdr[:5].toArray.push sp); evalCost (match extraArg? with | some a => mkApp base a | none => base)

/-! ## §3. `exprQFree` Synthesis -/

meta def mkQFreeProp (S O qOp e : Expr) : MetaM Expr := do
  mkEq (← mkAppOptM ``exprQFree #[some S, some O, some qOp, none, none, some e]) (mkConst ``Bool.true)

private meta def qfCtorLem? (nm : Name) : Option (Name × Nat) :=
  if nm.getPrefix != ``ReductionDsl.Expr then none
  else
    let s := nm.getString!
    let ar? := match s with
      | "var" | "unit" | "bool" | "nat" | "none" | "nil" => some 0
      | "not" | "fst" | "snd" | "inl" | "inr" | "some" | "len" | "tconst" | "mulK" | "divK" | "modK" => some 1
      | "add" | "sub" | "lt" | "eqN" | "and" | "pair" | "cons" | "take" | "tget" | "letE"
      | "appendL" | "findB" | "anyB" | "mapB" => some 2
      | "ite" | "caseOpt" | "caseSum" | "tset" | "foldrB" => some 3
      | _ => none
    ar?.map fun ar => (Name.mkStr astMetricNs (if s == "ite" then "exprQFree_ite_ctor_true" else s!"exprQFree_{s}_true"), ar)

private meta def rflBoolTrue : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)

private meta inductive RecOpMode where
  | forbidOp
  | boolTrue (pred : Expr)
  | boolFalse (qOp : Expr)
  | constZero
  | constVal (c : Nat)

private meta def checkOpPredTrue (pred o : Expr) : AstM Bool := do
  let app := mkApp pred o
  if let some b := (← get).opPredTrueMemo.get? app then return b
  let b := (← withTransparency .default (whnf app)).isConstOf ``Bool.true
  modify fun s => { s with opPredTrueMemo := s.opPredTrueMemo.insert app b }
  return b

private meta def checkQOpFalse (qOp o : Expr) : AstM Bool := do
  let app := mkApp qOp o
  if let some b := (← get).qOpFalseBoolMemo.get? app then return b
  let b := (← withTransparency .default (whnf app)).isConstOf ``Bool.false
  modify fun s => { s with qOpFalseBoolMemo := s.qOpFalseBoolMemo.insert app b }
  return b

private meta def evalOpInMode (mode : RecOpMode) (o : Expr) : AstM (Option Nat) := do
  match mode with
  | .forbidOp => return none
  | .constZero => return some 0
  | .constVal c => return some c
  | .boolTrue pred => return if ← checkOpPredTrue pred o then some 0 else none
  | .boolFalse qOp => return if ← checkQOpFalse qOp o then some 0 else none

private meta def isSmallPureBody (e : Expr) : Bool := Id.run do
  let mut stack : Array Expr := #[e]
  let mut count : Nat := 0
  while !stack.isEmpty do
    if count ≥ 40 then return false
    let cur := stack.back!; stack := stack.pop
    count := count + 1
    match cur with
    | .lam .. | .letE .. | .mvar .. => return false
    | .const nm _ =>
        let s := nm.getString!
        if s == "casesOn" || s == "rec" || s == "recOn" then return false
    | .app f a => stack := stack.push a; stack := stack.push f
    | .mdata _ b | .proj _ _ b => stack := stack.push b
    | _ => pure ()
  return true

/-- Returns `some (minArgs, isVarOnly)` for tiny non-recursive `Expr` aliases such as `Expr.v0`,
    `AuthPrf.v`, `SimFig8State.eLet`, `natEq`, `boolOr`, `aNone`, `eMapOpt`. -/
private meta def getTinyAliasInfo? (nm : Name) : AstM (Option (Nat × Bool)) := do
  if let some cached := (← get).tinyAliasHeads.get? nm then return cached
  let env ← getEnv
  let computed : Option (Nat × Bool) := match env.find? nm with
    | some (.defnInfo di) =>
        let isRed := match di.hints with | .opaque => false | _ => true
        if di.safety == .safe && isRed then
          Id.run do
            let mut cur := di.value.consumeMData
            let mut n := 0
            while cur.isLambda do
              n := n + 1
              cur := cur.bindingBody!.consumeMData
            let head := cur.getAppFn.consumeMData
            if let some hNm := head.constName? then
              if hNm == ``ReductionDsl.Expr.var then
                return some (n, true)
              if hNm.getPrefix == ``ReductionDsl.Expr then
                if let some (.ctorInfo _) := env.find? hNm then
                  if isSmallPureBody cur then
                    return some (n, false)
            return none
        else none
    | _ => none
  modify fun s => { s with tinyAliasHeads := s.tinyAliasHeads.insert nm computed }
  return computed

private meta partial def evalExprRecAux (tbl? : Option MetaConstTbl) (mode : RecOpMode)
    (isWork : Bool) (e : Expr) (nodes ops : Nat) : AstM (Option (Nat × Nat × Nat × Bool × Bool)) := do
  if nodes ≥ 128 then return none
  let e := e.consumeMData
  if e.isLet then return none
  let fn := e.getAppFn.consumeMData
  let some nm := fn.constName? | return none
  let args := e.getAppArgs
  let a (i : Nat) := args[args.size - i]!
  let getOpt (f : MetaConstTbl → Option Nat) : Option Nat :=
    match tbl? with | none => some 0 | some t => f t
  let getVal (f : MetaConstTbl → Nat) : Nat :=
    match tbl? with | none => 0 | some t => f t
  if nm.getPrefix == ``ReductionDsl.Expr then
    match nm.getString! with
    | "var" => return some (getVal (·.cVar), nodes + 1, ops, false, false)
    | "unit" => return some (getVal (·.cUnit), nodes + 1, ops, false, false)
    | "bool" => return some (getVal (·.cBool), nodes + 1, ops, false, false)
    | "none" => return some (getVal (·.cNone), nodes + 1, ops, false, false)
    | "nil" => return some (getVal (·.cNil), nodes + 1, ops, false, false)
    | "nat" =>
        let some c := getOpt (·.cNat) | return none
        return some (c, nodes + 1, ops, false, false)
    | "op" =>
        if args.size < 4 || ops ≥ 16 then return none
        let some co ← evalOpInMode mode (a 2) | return none
        let some (c1, n1, o1, w1, _) ← evalExprRecAux tbl? mode isWork (a 1) (nodes + 1) (ops + 1) | return none
        return some (co + c1, n1, o1, w1, true)
    | "not" | "fst" | "snd" | "inl" | "inr" | "some" | "len" | "tconst" =>
        if args.size < 4 then return none
        let some (c1, n1, o1, w1, ho1) ← evalExprRecAux tbl? mode isWork (a 1) (nodes + 1) ops | return none
        let c := match nm.getString! with
          | "not" => getVal (·.cNot) | "fst" => getVal (·.cFst) | "snd" => getVal (·.cSnd)
          | "inl" => getVal (·.cInl) | "inr" => getVal (·.cInr) | "some" => getVal (·.cSome)
          | "len" => getVal (·.cLen) | _ => getVal (·.cTconst)
        return some (c + c1, n1, o1, w1, ho1)
    | "mulK" | "divK" | "modK" =>
        if args.size < 5 then return none
        let some c := getOpt (match nm.getString! with | "mulK" => (·.cMulK) | "divK" => (·.cDivK) | _ => (·.cModK)) | return none
        let some (c1, n1, o1, w1, ho1) ← evalExprRecAux tbl? mode isWork (a 1) (nodes + 1) ops | return none
        return some (c + c1, n1, o1, w1, ho1)
    | "add" | "sub" | "lt" | "eqN" | "and" | "pair" | "cons" | "take" | "tget" | "letE" =>
        if args.size < 5 then return none
        let some (c1, n1, o1, w1, ho1) ← evalExprRecAux tbl? mode isWork (a 2) (nodes + 1) ops | return none
        let some (c2, n2, o2, w2, ho2) ← evalExprRecAux tbl? mode isWork (a 1) n1 o1 | return none
        let c := match nm.getString! with
          | "add" => getVal (·.cAdd) | "sub" => getVal (·.cSub) | "lt" => getVal (·.cLt)
          | "eqN" => getVal (·.cEqN) | "and" => getVal (·.cAnd) | "pair" => getVal (·.cPair)
          | "cons" => getVal (·.cCons) | "take" => getVal (·.cTake) | "tget" => getVal (·.cTget)
          | _ => getVal (·.cLetE)
        return some (c + c1 + c2, n2, o2, w1 || w2, ho1 || ho2)
    | "appendL" =>
        if args.size < 7 then return none
        let some c := getOpt (·.cAppendL) | return none
        let some (c1, n1, o1, w1, ho1) ← evalExprRecAux tbl? mode isWork (a 2) (nodes + 1) ops | return none
        let some (c2, n2, o2, w2, ho2) ← evalExprRecAux tbl? mode isWork (a 1) n1 o1 | return none
        return some (c + c1 + c2, n2, o2, w1 || w2, ho1 || ho2)
    | "findB" | "anyB" | "mapB" =>
        if args.size < 7 then return none
        let some c := getOpt (match nm.getString! with | "findB" => (·.cFindB) | "anyB" => (·.cAnyB) | _ => (·.cMapB)) | return none
        let kMul? ← if isWork && tbl?.isSome then pure (natLit? (a 3)) else pure (some 1)
        let some nk := kMul? | return none
        let some (c1, n1, o1, w1, ho1) ← evalExprRecAux tbl? mode isWork (a 2) (nodes + 1) ops | return none
        let some (c2, n2, o2, w2, ho2) ← evalExprRecAux tbl? mode isWork (a 1) n1 o1 | return none
        return some (c + c1 + (if isWork && tbl?.isSome then nk * c2 else c2), n2, o2, w1 || w2, ho1 || ho2)
    | "ite" | "caseOpt" | "caseSum" | "tset" =>
        if args.size < 7 then return none
        let some (c1, n1, o1, w1, ho1) ← evalExprRecAux tbl? mode isWork (a 3) (nodes + 1) ops | return none
        let some (c2, n2, o2, w2, ho2) ← evalExprRecAux tbl? mode isWork (a 2) n1 o1 | return none
        let some (c3, n3, o3, w3, ho3) ← evalExprRecAux tbl? mode isWork (a 1) n2 o2 | return none
        let s := nm.getString!
        let c := match s with
          | "ite" => getVal (·.cIte) | "caseOpt" => getVal (·.cCaseOpt)
          | "caseSum" => getVal (·.cCaseSum) | _ => getVal (·.cTset)
        let tot := if isWork && s != "tset" then c + c1 + max c2 c3 else c + c1 + c2 + c3
        return some (tot, n3, o3, w1 || w2 || w3, ho1 || ho2 || ho3)
    | "foldrB" =>
        if args.size < 9 then return none
        let some c := getOpt (·.cFoldrB) | return none
        let kMul? ← if isWork && tbl?.isSome then pure (natLit? (a 4)) else pure (some 1)
        let some nk := kMul? | return none
        let some (c1, n1, o1, w1, ho1) ← evalExprRecAux tbl? mode isWork (a 3) (nodes + 1) ops | return none
        let some (c2, n2, o2, w2, ho2) ← evalExprRecAux tbl? mode isWork (a 2) n1 o1 | return none
        let some (c3, n3, o3, w3, ho3) ← evalExprRecAux tbl? mode isWork (a 1) n2 o2 | return none
        return some (c + c1 + c2 + (if isWork && tbl?.isSome then nk * c3 else c3), n3, o3, w1 || w2 || w3, ho1 || ho2 || ho3)
    | _ => pure ()
  if let some (minArgs, isVar) ← getTinyAliasInfo? nm then
    if args.size ≥ minArgs then
      if isVar then
        return some (getVal (·.cVar), nodes + 1, ops, true, false)
      else if let some e' ← unfoldConstOnce? e fn nm args then
        if let some (c, n1, o1, _, ho1) ← evalExprRecAux tbl? mode isWork e' (nodes + 1) ops then
          return some (c, n1, o1, true, ho1)
  return none

private meta def evalExprRec? (tbl? : Option MetaConstTbl) (mode : RecOpMode) (isWork : Bool) (e : Expr) :
    AstM (Option (Nat × Nat × Bool × Bool)) := do
  return (← evalExprRecAux tbl? mode isWork e 0 0).map fun (c, n, _, w, ho) => (c, n, w, ho)

meta partial def synthQFree (S O qOp e : Expr) : AstM (Option Expr) := withLatestCtx do
  let e := e.consumeMData
  if let some hit := (← get).qfMemo.get? e then return hit
  if let some prf := (← get).localQF.get? e then return some prf
  let mut cur := e; let mut steps := 0; let mut res : Option Expr := none
  while steps < 64 do
    steps := steps + 1
    if let some (_, nodes, hasWrap, hasOp) ← evalExprRec? none (.boolFalse qOp) false cur then
      if nodes ≥ 2 || hasWrap || hasOp then
        let curTy ← withTransparency .reducible (whnf (← inferType cur))
        if curTy.isAppOfArity ``ReductionDsl.Expr 4 then
          let lem := if hasOp then ``AstMetric.exprQFree_of_rec else ``AstMetric.exprQFree_of_opFree
          res := some (mkAppN (mkConst lem)
            #[S, O, qOp, curTy.getArg! 2, curTy.getArg! 3, cur, rflBoolTrue])
          break
    if cur.isLet then
      let val := cur.letValue!.consumeMData
      if cur.letType!.isAppOf ``ReductionDsl.Expr && ((← get).qfMemo.get? val).isNone then
        if let some vPrf ← synthQFree S O qOp val then
          if ← canHoist val then
            let fv ← withLatestCtx (do hoistProof (← mkQFreeProp S O qOp val) vPrf)
            modify fun s => { s with qfMemo := s.qfMemo.insert val (some fv) }
      cur := (cur.letBody!.instantiate1 cur.letValue!).consumeMData; continue
    let fn := cur.getAppFn; let args := cur.getAppArgs
    if let some (wrappers, lFn, lArgs) ← splitVarLamApp? cur then
      let rewrap (body : Expr) : Expr := wrappers.foldr (fun pfx acc => mkApp pfx acc) body
      let (fvs, r) ← withBranchBinders lArgs.size lFn (fun body => synthQFree S O qOp (rewrap body))
      if let some h := r then
        res := some (mkAppN (abstractFVars fvs h) lArgs)
        break
    match fn.constName? with
    | some ``ReductionDsl.Expr.op =>
        let (o, a) := (args[args.size - 2]!, args.back!); let qApp := mkApp qOp o
        let ho? ← do
          if let some hit := (← get).qOpFalseMemo.get? qApp then pure (some hit)
          else if (← withTransparency .default (whnf qApp)).isConstOf ``Bool.false then
            let rflF := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.false)
            if ← canHoist qApp then
              let fv ← hoistProof (mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Bool) qApp (mkConst ``Bool.false)) rflF
              modify fun s => { s with qOpFalseMemo := s.qOpFalseMemo.insert qApp fv }; pure (some fv)
            else pure (some rflF)
          else pure none
        if let some ho := ho? then
          if let some ha ← synthQFree S O qOp a then
            res := some (mkAppN (mkConst ``exprQFree_op_true) (#[S, O, qOp] ++ args[2:].toArray ++ #[ho, ha]))
        break
    | some ``ReductionDsl.Expr.renameM =>
        let rInner := args.back!
        if let some ha ← synthQFree S O qOp rInner then
          res := some (← if args.size == 7 then pure (mkAppN (mkConst ``exprQFree_renameM_true) (#[S, O, qOp] ++ args[2:].toArray ++ #[ha]))
            else withLatestCtx do
              mkAppOptM ``exprQFree_renameM_true #[some S, some O, some qOp, none, some args[args.size - 4]!,
                some args[args.size - 3]!, none, some rInner, some (wrapId (← mkQFreeProp S O qOp rInner) ha)])
        break
    | some ``ite =>
        if args.size == 5 then
          match ← decKnownBool? args[2]! with
          | some true => cur := args[3]!; continue | some false => cur := args[4]!; continue | none => pure ()
          if let some h1 ← synthQFree S O qOp args[3]! then if let some h2 ← synthQFree S O qOp args[4]! then
            res := some (← withLatestCtx do mkAppOptM ``exprQFree_ite_true #[some S, some O, some qOp, none, none,
              some args[1]!, some args[2]!, some args[3]!, some args[4]!, some h1, some h2])
        break
    | some ``cond =>
        if args.size == 4 then
          let cWhnf ← withTransparency .default (whnf args[1]!)
          if cWhnf.isConstOf ``Bool.true then cur := args[2]!; continue
          if cWhnf.isConstOf ``Bool.false then cur := args[3]!; continue
          if let some h1 ← synthQFree S O qOp args[2]! then if let some h2 ← synthQFree S O qOp args[3]! then
            res := some (← withLatestCtx do mkAppOptM ``exprQFree_cond_true #[some S, some O, some qOp, none, none,
              some args[1]!, some args[2]!, some args[3]!, some h1, some h2])
        break
    | some nm =>
        if let some (lem, ar) := qfCtorLem? nm then
          let mut childPrfs : Array Expr := #[]; let mut ok := true
          for i in [:ar] do
            match ← synthQFree S O qOp args[args.size - ar + i]! with
            | some h => childPrfs := childPrfs.push h | none => ok := false; break
          if ok then res := some (mkAppN (mkConst lem) (#[S, O, qOp] ++ args[2:].toArray ++ childPrfs))
          break
        let sfx := nm.getString!
        if sfx == "rec" || sfx == "casesOn" then
          let curReduced ← withTransparency .default (whnfCore cur)
          if curReduced != cur then cur := curReduced; continue
          if let some (indInfo, isRec, numParams, numMinors, majorIdx, minorStart) ← getIndElimInfo? nm args then
            let env ← getEnv; let mut prfMinors : Array Expr := #[]; let mut allOk := true
            for i in [:numMinors] do
              let numFields := match env.find? indInfo.ctors[i]! with | some (.ctorInfo ci) => ci.numFields | _ => 0
              let (fvs, r) ← withBranchBinders numFields args[minorStart + i]! (synthQFree S O qOp)
              match r with | some h => prfMinors := prfMinors.push (abstractFVars fvs h) | none => allOk := false; break
            if allOk then
              res := some (← withLatestCtx do
                let motive ← withLocalDeclD `_v (← inferType args[majorIdx]!) fun v => do
                  mkLambdaFVars #[v] (← mkQFreeProp S O qOp (mkAppN fn (args.set! majorIdx v)))
                return mkIndElimProof fn nm args isRec numParams majorIdx motive prfMinors)
          break
        if let some cur' ← unfoldHeadOne? cur then cur := cur' else break
    | _ => if let some cur' ← unfoldHeadOne? cur then cur := cur' else break
  if ← canHoist e then
    if let some prf := res then
      let eFn := e.getAppFn
      let isTriv := e.isLet || eFn.isLambda || eFn.isLet
      if e != cur && !isTriv && !prf.isFVar then
        res := some (← withLatestCtx (do hoistProof (← mkQFreeProp S O qOp e) prf))
    modify fun s => { s with qfMemo := s.qfMemo.insert e res }
  return res

meta def synthQFreeTyped (S O qOp e : Expr) : AstM (Option Expr) := do
  let some prf ← synthQFree S O qOp e | return none
  withLatestCtx do
    let ty ← inferType prf
    if ty.isAppOfArity ``Eq 3 && (ty.getArg! 1).isAppOf ``exprQFree then return some prf
    return some (wrapId (← mkQFreeProp S O qOp e) prf)

/-! ## §4. Core O(|DAG|) Metric Synthesizer -/

meta def mkExprLeOfCompLe (hTM : Expr) : MetaM Expr := do
  if (← inferType hTM).isAppOf ``AstCostSpec.ExprLe then return hTM
  mkAppM ``AstCostSpec.CompLe.toExprLe #[hTM]

meta def mkAppQFBase (lem : Name) (prefixArgs astArgs : Array Expr) (nNatBounds : Nat) (explicits : Array Expr) : MetaM Expr := do
  let nBinders ← forallTelescope (← getConstInfo lem).type fun xs _ => pure xs.size
  let nMid := nBinders - prefixArgs.size - astArgs.size - nNatBounds - explicits.size
  mkAppOptM lem (prefixArgs.map some ++ Array.replicate nMid none ++ astArgs.map some ++ Array.replicate nNatBounds none ++ explicits.map some)

meta def mkAppQF (lem : Name) (hdr : Array Expr) (qOp spT spM : Expr) (astArgs : Array Expr) (nNatBounds : Nat) (explicits : Array Expr) : MetaM Expr :=
  mkAppQFBase lem (hdr[:5].toArray ++ #[qOp, spT, spM]) astArgs nNatBounds explicits

meta def mkAppQFLe (lem : Name) (hdr : Array Expr) (qOp spT spM hTM : Expr) (astArgs : Array Expr) (nNatBounds : Nat) (explicits : Array Expr) : MetaM Expr :=
  mkAppQFBase lem (hdr[:5].toArray ++ #[qOp, spT, spM, hTM]) astArgs nNatBounds explicits

meta def exprCtorMeta? (nm : Name) (args : Array Expr) : Option (Name × Name × Option Expr × Array Expr) :=
  if nm.getPrefix != ``ReductionDsl.Expr then none
  else
    let s := nm.getString!; let a (i : Nat) := args[args.size - i]!
    let spec? : Option (Option Expr × Array Expr) := match s with
      | "op" | "mulK" | "divK" | "modK" => some (some (a 2), #[a 1])
      | "not" | "fst" | "snd" | "inl" | "inr" | "some" | "len" | "tconst" => some (none, #[a 1])
      | "add" | "sub" | "lt" | "eqN" | "and" | "pair" | "cons" | "take" | "tget" | "letE" => some (none, #[a 2, a 1])
      | "appendL" | "findB" | "anyB" | "mapB" => some (some (a 3), #[a 2, a 1])
      | "ite" | "caseOpt" | "caseSum" | "tset" => some (none, #[a 3, a 2, a 1])
      | "foldrB" => some (some (a 4), #[a 3, a 2, a 1])
      | _ => none
    spec?.map fun (ex, ch) =>
      (Name.mkStr ``AstCostSpec ("c" ++ s.capitalize), Name.mkStr astMetricNs s!"astExprQF_{s}_le", ex, ch)

meta def isRawExprCtor (e : Expr) : MetaM Bool := do
  if let some nm := e.getAppFn.constName? then
    if nm.getPrefix == ``ReductionDsl.Expr then
      if let some (.ctorInfo _) := (← getEnv).find? nm then return true
  return false

private meta def mkDirect (lvls : List Level) (lem : Name) (hdr spArgs ctorTail natArgs prfArgs : Array Expr) : Expr :=
  mkAppN (mkConst lem lvls) (hdr[:5].toArray ++ spArgs ++ ctorTail ++ natArgs ++ prfArgs)

private meta def exprMWCtorLem (nm : Name) (isWork : Bool) : Name :=
  Name.mkStr astMetricNs s!"astExpr{if isWork then "W" else "M"}_{nm.getString!}_nle"

private meta def exprZeroFields : Array (Name × Nat) :=
  #[("cVar",0),("cUnit",0),("cBool",0),("cNat",1),("cNone",0),("cNil",0),("cOp",2),("cNot",0),("cFst",0),("cSnd",0),
    ("cInl",0),("cInr",0),("cSome",0),("cLen",0),("cTconst",0),("cMulK",1),("cDivK",1),("cModK",1),("cAdd",0),("cSub",0),
    ("cLt",0),("cEqN",0),("cAnd",0),("cPair",0),("cCons",0),("cTake",0),("cTget",0),("cLetE",0),("cAppendL",1),("cFindB",1),
    ("cAnyB",1),("cMapB",1),("cIte",0),("cCaseOpt",0),("cCaseSum",0),("cTset",0),("cFoldrB",1)].map fun (s, k) => (Name.mkStr ``AstCostSpec s, k)

private meta def synthZeroField (lvls : List Level) (hdr : Array Expr) (sp : Expr) (projNm : Name) (kind : Nat) : MetaM (Option Expr) := do
  let base := mkAppN (mkConst projNm lvls) (hdr[:5].toArray.push sp)
  match kind with
  | 0 => return match ← synthNatEq? base with | some (0, h) => some h | _ => none
  | 1 => withLocalDeclD `_k (mkConst ``Nat) fun k => do
      match ← synthNatEq? (mkApp base k) with | some (0, h) => return some (← mkLambdaFVars #[k] h) | _ => return none
  | _ => withLocalDeclD `_o (mkApp2 (mkConst ``ReductionDsl.Ops.Op) hdr[0]! hdr[1]!) fun o => do
      match ← synthNatEq? (mkApp base o) with | some (0, h) => return some (← mkLambdaFVars #[o] h) | _ => return none

private meta def tryZeroExprSpec? (lvls : List Level) (hdr : Array Expr) (sp ast : Expr) (isWork : Bool) : AstM (Option (Expr × Expr)) := do
  let spFn := sp.getAppFn; let spArgs := sp.getAppArgs; let pfx := if isWork then "astExprW" else "astExprM"
  let direct? : Option (Name × Array Expr) := match spFn.constName?, spArgs.size with
    | some ``AstMetric.qWeightSpec, 6   => some (Name.mkStr astMetricNs s!"{pfx}_qWeightSpec_zero", #[spArgs[5]!])
    | some ``AstMetric.sqWeightSpec, 7  => some (Name.mkStr astMetricNs s!"{pfx}_sqWeightSpec_zero", #[spArgs[5]!, spArgs[6]!])
    | some ``AstMetric.smallCtrlSpec, 5 => some (Name.mkStr astMetricNs s!"{pfx}_smallCtrlSpec_zero", #[])
    | some ``AstMetric.loopCtrlSpec, 5  => some (Name.mkStr astMetricNs s!"{pfx}_loopCtrlSpec_zero", #[])
    | _, _ => none
  let mkZero (lem : Name) (mid : Array Expr) : MetaM (Option (Expr × Expr)) := do
    let astTy ← withTransparency .reducible (whnf (← inferType ast))
    if !astTy.isAppOfArity ``ReductionDsl.Expr 4 then return none
    return some (mkRawNatLit 0, mkAppN (mkConst lem lvls) (hdr[:5].toArray ++ mid ++ #[astTy.getArg! 2, astTy.getArg! 3, ast]))
  if let some (lem, extra) := direct? then return ← mkZero lem extra
  let hz? ← match (← get).exprZeroMemo.get? sp with
    | some cached => pure cached
    | none =>
        let built? ← do
          if !(← canHoist sp) then pure none
          else if (← synthZeroField lvls hdr sp ``AstCostSpec.cVar 0).isNone then pure none
          else if (← synthZeroField lvls hdr sp ``AstCostSpec.cOp 2).isNone then pure none
          else if (← synthZeroField lvls hdr sp ``AstCostSpec.cNat 1).isNone then pure none
          else
            let mut prfs : Array Expr := #[]; let mut ok := true
            for (pNm, kd) in exprZeroFields do
              match ← synthZeroField lvls hdr sp pNm kd with | some h => prfs := prfs.push h | none => ok := false; break
            if ok then
              let prop := mkAppN (mkConst ``AstMetric.AstCostSpec.ExprZero lvls) (hdr[:5].toArray.push sp)
              pure (some (← hoistProof prop (mkAppN (mkConst ``AstMetric.AstCostSpec.ExprZero.mk lvls) (hdr[:5].toArray ++ #[sp] ++ prfs))))
            else pure none
        modify fun s => { s with exprZeroMemo := s.exprZeroMemo.insert sp built? }; pure built?
  let some hz := hz? | return none
  mkZero (if isWork then ``AstMetric.astExprW_of_exprZero else ``AstMetric.astExprM_of_exprZero) #[sp, hz]

private meta def nonOpFields : Array (Name × Bool) :=
  #[("cVar",false),("cUnit",false),("cBool",false),("cNat",true),("cNone",false),("cNil",false),
    ("cNot",false),("cFst",false),("cSnd",false),("cInl",false),("cInr",false),("cSome",false),
    ("cLen",false),("cTconst",false),("cMulK",true),("cDivK",true),("cModK",true),
    ("cAdd",false),("cSub",false),("cLt",false),("cEqN",false),("cAnd",false),("cPair",false),
    ("cCons",false),("cTake",false),("cTget",false),("cLetE",false),
    ("cAppendL",true),("cFindB",true),("cAnyB",true),("cMapB",true),
    ("cIte",false),("cCaseOpt",false),("cCaseSum",false),("cTset",false),("cFoldrB",true)].map
    fun (s, isK) => (Name.mkStr ``AstCostSpec s, isK)

private meta def mkOptNatExpr : Option Nat → Expr
  | none => mkApp (mkConst ``Option.none [Level.zero]) (mkConst ``Nat)
  | some n => mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``Nat) (mkRawNatLit n)

private meta def synthNonOpLeField (lvls : List Level) (hdr : Array Expr) (sp : Expr)
    (projNm : Name) (isK : Bool) : MetaM (Option (Nat × Expr)) := do
  let base := mkAppN (mkConst projNm lvls) (hdr[:5].toArray.push sp)
  if !isK then
    match ← synthNatEq? base with
    | some (n, hEq) =>
        let l := mkRawNatLit n
        let hLe := if hEq.isAppOf ``Eq.refl then mkLeRefl l else mkApp3 (mkConst ``AstMetric.nat_nle_of_eq) base l hEq
        return some (n, hLe)
    | none => return none
  else
    withLocalDeclD `_k (mkConst ``Nat) fun k => do
      let appK := mkApp base k
      match ← synthNatEq? appK with
      | some (n, hEq) =>
          let l := mkRawNatLit n
          let hLe := if hEq.isAppOf ``Eq.refl then mkLeRefl l else mkApp3 (mkConst ``AstMetric.nat_nle_of_eq) appK l hEq
          return some (n, ← mkLambdaFVars #[k] hLe)
      | none => return none

private meta def getNonOpZeroProof? (lvls : List Level) (hdr : Array Expr) (sp : Expr) :
    AstM (Option Expr) := do
  if let some cached := (← get).nonOpZeroMemo.get? sp then return cached
  let built? ← do
    let spFn := sp.getAppFn; let spArgs := sp.getAppArgs
    let direct? : Option Expr := match spFn.constName?, spArgs.size with
      | some ``AstMetric.badOpSpec, 6 =>
          some (mkAppN (mkConst ``AstMetric.badOpSpec_nonOpZero lvls) (hdr[:5].toArray.push spArgs[5]!))
      | some ``AstMetric.opWSpec, 6 =>
          some (mkAppN (mkConst ``AstMetric.opWSpec_nonOpZero lvls) (hdr[:5].toArray.push spArgs[5]!))
      | _, _ => none
    if let some hzPrf := direct? then
      if ← canHoist sp then
        let prop := mkAppN (mkConst ``AstMetric.AstCostSpec.NonOpZero lvls) (hdr[:5].toArray.push sp)
        pure (some (← hoistProof prop hzPrf))
      else pure (some hzPrf)
    else if !(← canHoist sp) then pure none
    else if (← synthZeroField lvls hdr sp ``AstCostSpec.cVar 0).isNone then pure none
    else if (← synthZeroField lvls hdr sp ``AstCostSpec.cSnd 0).isNone then pure none
    else if (← synthZeroField lvls hdr sp ``AstCostSpec.cPair 0).isNone then pure none
    else
      let mut prfs : Array Expr := #[]; let mut ok := true
      for (pNm, isK) in nonOpFields do
        match ← synthZeroField lvls hdr sp pNm (if isK then 1 else 0) with
        | some h => prfs := prfs.push h | none => ok := false; break
      if ok then
        let prop := mkAppN (mkConst ``AstMetric.AstCostSpec.NonOpZero lvls) (hdr[:5].toArray.push sp)
        pure (some (← hoistProof prop (mkAppN (mkConst ``AstMetric.AstCostSpec.NonOpZero.mk lvls) (hdr[:5].toArray ++ #[sp] ++ prfs))))
      else pure none
  modify fun s => { s with nonOpZeroMemo := s.nonOpZeroMemo.insert sp built? }
  return built?

private meta def exprZeroCtorLem? (nm : Name) : Option Name :=
  if nm.getPrefix != ``ReductionDsl.Expr then none
  else match nm.getString! with
    | "not" | "fst" | "snd" | "inl" | "inr" | "some" | "len" | "tconst"
    | "add" | "sub" | "lt" | "eqN" | "and" | "pair" | "cons" | "take" | "tget" | "letE"
    | "ite" | "caseOpt" | "caseSum" | "tset" =>
        some (Name.mkStr astMetricNs s!"astExprM_{nm.getString!}_z")
    | _ => none

private meta def getNonOpZero? (lvls : List Level) (hdr : Array Expr) (sp : Expr) (isWork : Bool) :
    AstM (Option (Name × Array Expr)) := do
  let spFn := sp.getAppFn; let spArgs := sp.getAppArgs; let pfx := if isWork then "astExprW" else "astExprM"
  match spFn.constName?, spArgs.size with
  | some ``AstMetric.badOpSpec, 6 => return some (Name.mkStr astMetricNs s!"{pfx}_badOpSpec_of_opFree", #[spArgs[5]!])
  | some ``AstMetric.opWSpec, 6 => return some (Name.mkStr astMetricNs s!"{pfx}_opWSpec_of_opFree", #[spArgs[5]!])
  | _, _ => pure ()
  let some hz ← getNonOpZeroProof? lvls hdr sp | return none
  return some (if isWork then ``AstMetric.astExprW_of_nonOpZero else ``AstMetric.astExprM_of_nonOpZero, #[sp, hz])

private meta def getNonOpLe? (lvls : List Level) (hdr : Array Expr) (sp : Expr) :
    AstM (Option (MetaConstTbl × Expr × Expr)) := do
  if let some cached := (← get).nonOpLeMemo.get? sp then return cached
  let built? ← do
    let spFn := sp.getAppFn; let spArgs := sp.getAppArgs
    let direct? : Option (MetaConstTbl × Expr × Expr) := match spFn.constName?, spArgs.size with
      | some ``AstMetric.tightLenSpec, 8 =>
          some (tightMetaConstTbl, mkConst ``AstMetric.tightExprConstTbl,
            mkAppN (mkConst ``AstMetric.tightLenSpec_nonOpLe lvls) (hdr[:5].toArray ++ #[spArgs[5]!, spArgs[6]!, spArgs[7]!]))
      | some ``AstMetric.macroLenSpec, 8 =>
          some (macroMetaConstTbl, mkConst ``AstMetric.macroExprConstTbl,
            mkAppN (mkConst ``AstMetric.macroLenSpec_nonOpLe lvls) (hdr[:5].toArray ++ #[spArgs[5]!, spArgs[6]!, spArgs[7]!]))
      | some ``AstMetric.varCountSpec, 5 =>
          some (varCountMetaConstTbl, mkConst ``AstMetric.varCountExprConstTbl,
            mkAppN (mkConst ``AstMetric.varCountSpec_nonOpLe lvls) hdr[:5].toArray)
      | _, _ => none
    if let some (tbl, tblExpr, htPrf) := direct? then
      if ← canHoist sp then
        let prop := mkAppN (mkConst ``AstMetric.AstCostSpec.NonOpLe lvls) (hdr[:5].toArray ++ #[sp, tblExpr])
        pure (some (tbl, tblExpr, ← hoistProof prop htPrf))
      else pure (some (tbl, tblExpr, htPrf))
    else if !(← canHoist sp) then pure none
    else
      let mut vals : Array (Option Nat) := Array.mkEmpty 36
      let mut prfs : Array Expr := Array.mkEmpty 36
      let mut ok := true
      for (pNm, isK) in nonOpFields do
        match ← synthNonOpLeField lvls hdr sp pNm isK with
        | some (n, hLe) => vals := vals.push (some n); prfs := prfs.push hLe
        | none =>
            if isK then vals := vals.push none; prfs := prfs.push (mkConst ``True.intro)
            else ok := false; break
      if !ok then pure none
      else
        let v (i : Nat) : Nat := vals[i]!.get!
        let tbl : MetaConstTbl := {
          cVar := v 0, cUnit := v 1, cBool := v 2, cNat := vals[3]!, cNone := v 4, cNil := v 5,
          cNot := v 6, cFst := v 7, cSnd := v 8, cInl := v 9, cInr := v 10, cSome := v 11,
          cLen := v 12, cTconst := v 13, cMulK := vals[14]!, cDivK := vals[15]!, cModK := vals[16]!,
          cAdd := v 17, cSub := v 18, cLt := v 19, cEqN := v 20, cAnd := v 21, cPair := v 22,
          cCons := v 23, cTake := v 24, cTget := v 25, cLetE := v 26,
          cAppendL := vals[27]!, cFindB := vals[28]!, cAnyB := vals[29]!, cMapB := vals[30]!,
          cIte := v 31, cCaseOpt := v 32, cCaseSum := v 33, cTset := v 34, cFoldrB := vals[35]! }
        let mut tblArgs : Array Expr := Array.mkEmpty 36
        for i in [:36] do
          if nonOpFields[i]!.2 then tblArgs := tblArgs.push (mkOptNatExpr vals[i]!)
          else tblArgs := tblArgs.push (mkRawNatLit (v i))
        let tblExpr := mkAppN (mkConst ``AstMetric.ExprConstTbl.mk) tblArgs
        let prop := mkAppN (mkConst ``AstMetric.AstCostSpec.NonOpLe lvls) (hdr[:5].toArray ++ #[sp, tblExpr])
        let htPrf := mkAppN (mkConst ``AstMetric.AstCostSpec.NonOpLe.mk lvls) (hdr[:5].toArray ++ #[sp, tblExpr] ++ prfs)
        pure (some (tbl, tblExpr, ← hoistProof prop htPrf))
  modify fun s => { s with nonOpLeMemo := s.nonOpLeMemo.insert sp built? }
  return built?

private meta def getConstOp? (lvls : List Level) (hdr : Array Expr) (sp : Expr) :
    AstM (Option (Nat × Expr)) := do
  if let some cached := (← get).constOpMemo.get? sp then return cached
  let built? ← do
    if !(← canHoist sp) then pure none
    else
      let base := mkAppN (mkConst ``AstCostSpec.cOp lvls) (hdr[:5].toArray.push sp)
      let opTy := mkApp2 (mkConst ``ReductionDsl.Ops.Op) hdr[0]! hdr[1]!
      withLocalDeclD `_o opTy fun o => do
        let appO := mkApp base o
        match ← synthNatEq? appO with
        | some (c, hEq) =>
            let l := mkRawNatLit c
            let hLe := if hEq.isAppOf ``Eq.refl then mkLeRefl l else mkApp3 (mkConst ``AstMetric.nat_nle_of_eq) appO l hEq
            let lamH ← mkLambdaFVars #[o] hLe
            let prop ← mkForallFVars #[o] (mkNleProp appO l)
            pure (some (c, ← hoistProof prop lamH))
        | none => pure none
  modify fun s => { s with constOpMemo := s.constOpMemo.insert sp built? }
  return built?

private meta def tryOpFreeMetric? (lvls : List Level) (k : MetricKind) (ast : Expr) :
    AstM (Option (Expr × Expr)) := do
  match k with
  | .exprM hdr sp | .exprW hdr sp =>
      let isWork := k.isWork
      let spFn := sp.getAppFn; let spArgs := sp.getAppArgs
      if spFn.isConstOf ``AstMetric.badOpSpec && spArgs.size == 6 then
        let pred := spArgs[5]!
        if let some (_, nodes, hasWrap, hasOp) ← evalExprRec? none (.boolTrue pred) false ast then
          if nodes ≥ 2 || hasWrap || hasOp then
            let astTy ← withTransparency .reducible (whnf (← inferType ast))
            if astTy.isAppOfArity ``ReductionDsl.Expr 4 then
              let pfx := if isWork then "astExprW" else "astExprM"
              let lem := Name.mkStr astMetricNs (if hasOp then s!"{pfx}_badOpSpec_of_allOpsRec" else s!"{pfx}_badOpSpec_of_opFree")
              return some (mkRawNatLit 0, mkAppN (mkConst lem lvls)
                (hdr[:5].toArray ++ #[pred, astTy.getArg! 2, astTy.getArg! 3, ast, rflBoolTrue]))
      if !isWork && spFn.isConstOf ``AstMetric.varCountSpec && spArgs.size == 5 then
        if let some (cost, nodes, hasWrap, hasOp) ← evalExprRec? (some varCountMetaConstTbl) .constZero false ast then
          if nodes ≥ 2 || hasWrap || hasOp then
            let astTy ← withTransparency .reducible (whnf (← inferType ast))
            if astTy.isAppOfArity ``ReductionDsl.Expr 4 then
              let nExpr := mkRawNatLit cost
              return some (nExpr, mkAppN (mkConst ``AstMetric.astExprM_varCountSpec_of_rec lvls)
                (hdr[:5].toArray ++ #[astTy.getArg! 2, astTy.getArg! 3, ast, nExpr, rflBoolTrue]))
      if let some (lem, mid) ← getNonOpZero? lvls hdr sp isWork then
        if let some (_, nodes, hasWrap, _) ← evalExprRec? none .forbidOp false ast then
          if nodes ≥ 2 || hasWrap then
            let astTy ← withTransparency .reducible (whnf (← inferType ast))
            if astTy.isAppOfArity ``ReductionDsl.Expr 4 then
              return some (mkRawNatLit 0, mkAppN (mkConst lem lvls)
                (hdr[:5].toArray ++ mid ++ #[astTy.getArg! 2, astTy.getArg! 3, ast, rflBoolTrue]))
      if let some (tbl, tblExpr, ht) ← getNonOpLe? lvls hdr sp then
        if let some (cost, nodes, hasWrap, _) ← evalExprRec? (some tbl) .forbidOp isWork ast then
          if nodes ≥ 2 || hasWrap then
            let astTy ← withTransparency .reducible (whnf (← inferType ast))
            if astTy.isAppOfArity ``ReductionDsl.Expr 4 then
              let nExpr := mkRawNatLit cost
              let lem := if isWork then ``AstMetric.astExprW_of_nonOpLe else ``AstMetric.astExprM_of_nonOpLe
              return some (nExpr, mkAppN (mkConst lem lvls)
                (hdr[:5].toArray ++ #[sp, tblExpr, ht, astTy.getArg! 2, astTy.getArg! 3, ast, nExpr, rflBoolTrue]))
        if let some (cOpVal, hOp) ← getConstOp? lvls hdr sp then
          if let some (cost, nodes, hasWrap, hasOp) ← evalExprRec? (some tbl) (.constVal cOpVal) isWork ast then
            if hasOp && (nodes ≥ 2 || hasWrap) then
              let astTy ← withTransparency .reducible (whnf (← inferType ast))
              if astTy.isAppOfArity ``ReductionDsl.Expr 4 then
                let nExpr := mkRawNatLit cost
                let lem := if isWork then ``AstMetric.astExprW_of_nonOpLe_constOp else ``AstMetric.astExprM_of_nonOpLe_constOp
                return some (nExpr, mkAppN (mkConst lem lvls)
                  (hdr[:5].toArray ++ #[sp, tblExpr, ht, mkRawNatLit cOpVal, hOp, astTy.getArg! 2, astTy.getArg! 3, ast, nExpr, rflBoolTrue]))
      return none
  | .exprQF hdr qOp spT spM _ =>
      if let some (tbl, tblExpr, ht) ← getNonOpLe? lvls hdr spT then
        if let some (cost, nodes, hasWrap, _) ← evalExprRec? (some tbl) .forbidOp false ast then
          if nodes ≥ 2 || hasWrap then
            let astTy ← withTransparency .reducible (whnf (← inferType ast))
            if astTy.isAppOfArity ``ReductionDsl.Expr 4 then
              let nExpr := mkRawNatLit cost
              return some (nExpr, mkAppN (mkConst ``AstMetric.astExprQF_of_nonOpLe lvls)
                (hdr[:5].toArray ++ #[qOp, spT, spM, tblExpr, ht, astTy.getArg! 2, astTy.getArg! 3, ast, nExpr, rflBoolTrue]))
      return none
  | _ => return none

private meta def hoistAndMemo (k : MetricKind) (ast b prf : Expr) : AstM (Expr × Expr) :=
  withLatestCtx do
    let fv ← hoistProof (mkNleProp (← k.mkAppOn ast) b) prf
    modify fun s => { s with memo := s.memo.insert (k.memoKey ast) (b, fv) }
    return (b, fv)

private meta def mkTightMacroLe? (spT spM hOp : Expr) : MetaM (Option Expr) := do
  let spT' ← withTransparency .reducible (whnf spT); let spM' ← withTransparency .reducible (whnf spM)
  if spT'.isAppOf ``tightLenSpec && spM'.isAppOf ``macroLenSpec then
    let (aT, aM) := (spT'.getAppArgs, spM'.getAppArgs)
    if aT.size == 8 && aM.size == 8 then
      let cand := mkAppN (mkConst ``tightLenSpec_compLe_macroLenSpec spT'.getAppFn.constLevels!)
        #[aT[0]!, aT[1]!, aT[2]!, aT[3]!, aT[4]!, aT[5]!, aM[5]!, aT[6]!, aM[6]!, aT[7]!, aM[7]!, hOp]
      if ← isTypeCorrect cand then return some cand
  return none

private meta def findLeProofAux (spT spM : Expr) (needsComp : Bool) : MetaM (Option Expr) := do
  let tgtComp ← mkAppM ``AstCostSpec.CompLe #[spT, spM]
  let tgtExpr ← mkAppM ``AstCostSpec.ExprLe #[spT, spM]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ← isDefEq ty tgtComp then return some d.toExpr
    if !needsComp then
      if ← isDefEq ty tgtExpr then return some d.toExpr
  let spT' ← withTransparency .reducible (whnf spT); let spM' ← withTransparency .reducible (whnf spM)
  if spT'.isAppOf ``tightLenSpec && spM'.isAppOf ``macroLenSpec then
    let (aT, aM) := (spT'.getAppArgs, spM'.getAppArgs)
    if aT.size == 8 && aM.size == 8 then
      let hopTy ← withLocalDeclD `_o (mkApp2 (mkConst ``ReductionDsl.Ops.Op) aT[0]! aT[1]!) fun o => do
        mkForallFVars #[o] (← mkAppM ``LE.le #[mkApp aT[5]! o, mkApp aM[5]! o])
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        let saved ← saveState
        if ← isDefEq (← instantiateMVars d.type) hopTy then
          if let some cand ← mkTightMacroLe? spT' spM' d.toExpr then
            if ← isDefEq (← inferType cand) tgtComp then return some cand
        restoreState saved
  return none

meta def findLeProof (spT spM : Expr) : MetaM (Option Expr) :=
  findLeProofAux spT spM false

private meta def resolveLeProofAux (spT spM : Expr) (hTMOpt : Option Expr) (needsComp : Bool) :
    MetaM Expr := do
  match hTMOpt with
  | some h =>
      let ty ← inferType h
      let tgtComp ← mkAppM ``AstCostSpec.CompLe #[spT, spM]
      let tgtExpr ← mkAppM ``AstCostSpec.ExprLe #[spT, spM]
      if ty.isAppOf ``AstCostSpec.CompLe || ty.isAppOf ``AstCostSpec.ExprLe then
        if (← isDefEq ty tgtComp) || (!needsComp && (← isDefEq ty tgtExpr)) then return h
        if let some hLocal ← findLeProofAux spT spM needsComp then return hLocal
        throwError "auto_ast: provided proof has type{indentD ty}\nexpected{indentD tgtComp}"
      if let some cand ← mkTightMacroLe? spT spM h then
        if ← isDefEq (← inferType cand) tgtComp then return cand
      if let some hWrapped ← observing? (mkAppM ``tightLenSpec_compLe_macroLenSpec #[h]) then
        if ← isDefEq (← inferType hWrapped) tgtComp then return hWrapped
      if let some hLocal ← findLeProofAux spT spM needsComp then return hLocal
      throwError "auto_ast: provided proof has type{indentD ty}\nexpected `AstCostSpec.CompLe` or `∀ o, opL o ≤ opW o` for{indentD tgtComp}"
  | none =>
      let some h ← findLeProofAux spT spM needsComp |
        throwError "auto_ast: need `AstCostSpec.CompLe` or `∀ o, opL o ≤ opW o` proof (pass `auto_ast [h]`)"
      return h

meta def resolveLeProof (spT spM : Expr) (hTMOpt : Option Expr) : MetaM Expr :=
  resolveLeProofAux spT spM hTMOpt false

meta def parseMetricApp (lhs : Expr) (hTMOpt : Option Expr) : MetaM (Option (MetricKind × Expr)) := do
  let lhs := lhs.consumeMData; let fn := lhs.getAppFn; let args := lhs.getAppArgs
  if args.size ≥ 9 then
    let hdr := args[0:5].toArray; let ast := args.back!
    if fn.isConstOf ``astExprM then return some (.exprM hdr args[5]!, ast)
    if fn.isConstOf ``astCompM then return some (.compM hdr args[5]!, ast)
    if fn.isConstOf ``astExprW then return some (.exprW hdr args[5]!, ast)
    if fn.isConstOf ``astCompW then return some (.compW hdr args[5]!, ast)
    if args.size ≥ 11 && (fn.isConstOf ``astExprQF || fn.isConstOf ``astCompQF) then
      let isComp := fn.isConstOf ``astCompQF
      let hTM ← resolveLeProofAux args[6]! args[7]! hTMOpt isComp
      return some (if isComp then .compQF hdr args[5]! args[6]! args[7]! hTM else .exprQF hdr args[5]! args[6]! args[7]! hTM, ast)
  return none

mutual

meta partial def synthMetric (k : MetricKind) (ast : Expr) : AstM (Expr × Expr) := withLatestCtx do
  let lvls ← getSpecLvls k.specForNode
  match k with
  | .exprM hdr sp => if let some z ← tryZeroExprSpec? lvls hdr sp ast false then return z
  | .exprW hdr sp => if let some z ← tryZeroExprSpec? lvls hdr sp ast true then return z
  | _ => pure ()
  modify fun s => { s with visitCount := s.visitCount + 1 }
  let ast := ast.consumeMData; let key := k.memoKey ast
  if let some hit := (← get).memo.get? key then return hit
  if !(← get).localBounds.isEmpty then
    if let some hit := (← get).localBounds.get? (← k.mkAppOn ast) then return hit
  if let some headNm := ast.getAppFn.constName? then
    if let some cands := (← get).localPolyBounds.get? headNm then
      let mApp ← k.mkAppOn ast
      for (hypExpr, isEq) in cands do
        let saved ← Meta.saveState
        let (mvars, _, body) ← forallMetaTelescopeReducing (← inferType hypExpr)
        let (lhs, rhs) := if isEq then (body.getArg! 1, body.getArg! 2) else (body.getArg! 2, body.getArg! 3)
        if ← withTransparency .reducible (isDefEq lhs mApp) then
          if ← mvars.allM fun mv => mv.mvarId!.isAssigned then
            let prf0 ← instantiateMVars (mkAppN hypExpr mvars)
            let prf ← if isEq then mkAppM ``Nat.le_of_eq #[prf0] else pure prf0
            let rhs' ← instantiateMVars rhs
            if (splitNatAdd rhs').isSome then
              let hTMOpt := match k with
                | .exprQF _ _ _ _ h | .compQF _ _ _ _ h => some h
                | _ => none
              let (bSub, prfSub) ← synthLhs rhs' hTMOpt
              if bSub == rhs' then return (rhs', prf)
              return (bSub, mkNTrans mApp rhs' bSub prf prfSub)
            let rFn := rhs'.getAppFn; let rArgs := rhs'.getAppArgs
            let sub? : Option (MetricKind × Expr) := if rArgs.size ≥ 9 then
              let h := rArgs[0:5].toArray; let sp := rArgs[5]!; let sub := rArgs.back!
              match rFn.constName? with
              | some ``astExprM => some (.exprM h sp, sub) | some ``astCompM => some (.compM h sp, sub)
              | some ``astExprW => some (.exprW h sp, sub) | some ``astCompW => some (.compW h sp, sub) | _ => none
            else none
            if let some (kSub, astSub) := sub? then
              let (bSub, prfSub) ← synthMetric kSub astSub
              return (bSub, mkNTrans mApp rhs' bSub prf prfSub)
            return (rhs', prf)
        saved.restore
  let letParts? : Option (Expr × Expr × Expr) :=
    if ast.isLet then some (ast.letValue!.consumeMData, ast.letType!.consumeMData, ast.letBody!.instantiate1 ast.letValue!)
    else if ast.isAppOfArity `letFun 4 then
      let val := (ast.getArg! 2).consumeMData; some (val, (ast.getArg! 0).consumeMData, (mkApp (ast.getArg! 3) val).headBeta)
    else none
  if let some (val, valTy, body) := letParts? then
    let vArgs := valTy.getAppArgs
    let valKind? ←
      if valTy.isAppOfArity ``ReductionDsl.Expr 4 then
        pure (if ← withTransparency .reducible (isDefEq vArgs[1]! k.header[1]!) then some k.toExprKind else none)
      else if k.isComp && valTy.isAppOfArity ``ReductionDsl.Comp 7 then
        pure (if (← withTransparency .reducible (isDefEq vArgs[1]! k.header[1]!)) &&
                 (← withTransparency .reducible (isDefEq vArgs[4]! k.header[4]!)) then some k else none)
      else pure none
    if let some vk := valKind? then
      if ((← get).memo.get? (vk.memoKey val)).isNone && (← canHoist val) then
        let v0 := (← get).visitCount; let (vb, vPrf) ← synthMetric vk val
        if (← get).visitCount - v0 ≥ 16 then let _ ← hoistAndMemo vk val vb vPrf
    return ← synthMetric k body
  if let some res ← tryOpFreeMetric? lvls k ast then return res
  if let .exprQF hdr qOp spT spM _ := k then
    if let some hqf ← synthQFree hdr[0]! hdr[1]! qOp ast then
      let v0 := (← get).visitCount; let (b, ht) ← synthMetric (.exprM hdr spT) ast; let v1 := (← get).visitCount
      let prf ← withLatestCtx do
        let astTy ← withTransparency .reducible (whnf (← inferType ast))
        if astTy.isAppOfArity ``ReductionDsl.Expr 4 then
          return mkAppN (mkConst ``AstMetric.astExprQF_of_qFree_nle lvls) (hdr[:5].toArray ++ #[qOp, spT, spM, astTy.getArg! 2, astTy.getArg! 3, ast, b, hqf, ht])
        mkAppOptM ``AstMetric.astExprQF_of_qFree_nle (hdr[:5].toArray.map some ++ #[some qOp, some spT, some spM, none, none, some ast, some b, some hqf, some ht])
      if v1 - v0 ≥ 8 then if !(← isRawExprCtor ast) then if ← canHoist ast then return ← hoistAndMemo k ast b prf
      return (b, prf)
  let fn := ast.getAppFn; let args := ast.getAppArgs
  if fn.isConstOf ``ReductionDsl.Expr.renameM || fn.isConstOf ``ReductionDsl.Comp.renameM then
    let isE := fn.isConstOf ``ReductionDsl.Expr.renameM; let inner := args.back!
    let (b, h) ← synthMetric k inner
    return ← withLatestCtx do
      let hdr := k.header
      let (lem, spArgs) := match k with
        | .exprM _ sp => (``AstMetric.astExprM_renameM_nle, #[sp])
        | .exprQF _ qOp spT spM _ => (``AstMetric.astExprQF_renameM_nle, #[qOp, spT, spM])
        | .exprW _ sp => (``AstMetric.astExprW_renameM_nle, #[sp])
        | .compM _ sp => (``AstMetric.astCompM_renameM_nle, #[sp])
        | .compQF _ qOp spT spM _ => (``AstMetric.astCompQF_renameM_nle, #[qOp, spT, spM])
        | .compW _ sp => (``AstMetric.astCompW_renameM_nle, #[sp])
      if (isE && args.size == 7) || (!isE && args.size == 10) then
        return (b, mkDirect lvls lem hdr spArgs (if isE then args[2:] else args[5:]).toArray #[b] #[h])
      let optTail := #[none, some args[args.size - 4]!, some args[args.size - 3]!, none, some inner, some b, some h]
      return (b, ← mkAppOptM lem ((hdr[:5].toArray ++ spArgs).map some ++ optTail))
  if fn.isConstOf ``ite && args.size == 5 then
    match ← decKnownBool? args[2]! with
    | some true => return ← synthMetric k args[3]! | some false => return ← synthMetric k args[4]! | none => pure ()
  if fn.isConstOf ``dite && args.size == 5 then
    if (← decKnownBool? args[2]!).isSome then
      if let some ast' ← unfoldDefinition? ast then
        let ast'' ← withTransparency .default (whnfCore ast')
        if ast'' != ast then return ← synthMetric k ast''
  if fn.isConstOf ``cond && args.size == 4 then
    let cW ← withTransparency .default (whnf args[1]!)
    if cW.isConstOf ``Bool.true then return ← synthMetric k args[2]!
    if cW.isConstOf ``Bool.false then return ← synthMetric k args[3]!
  if fn.isConstOf ``ite || fn.isConstOf ``dite || fn.isConstOf ``cond ||
      (fn.constName?.map (fun n => n.getString! == "casesOn" || n.getString! == "rec") |>.getD false) then
    let astReduced ← withTransparency .default (whnfCore ast)
    if astReduced != ast then return ← synthMetric k astReduced
  let synthBranch2 (lem : Name) (tyPfx midArgs : Array Expr) (a1 a2 : Expr) (ar1 ar2 : Nat) : AstM (Expr × Expr) := do
    let (b1, h1) ← if ar1 == 0 then synthMetric k a1 else withBranchArity ar1 a1 (synthMetric k)
    let (b2, h2) ← if ar2 == 0 then synthMetric k a2 else withBranchArity ar2 a2 (synthMetric k)
    withLatestCtx do
      let astTy ← inferType ast
      let fLam ← withLocalDeclD `_x astTy fun x => do mkLambdaFVars #[x] (← k.mkAppOn x)
      let (bm, hm1, hm2) ← combineMax2 b1 b2
      return (bm, ← mkAppOptM lem ((tyPfx ++ #[astTy, fLam] ++ midArgs ++ #[a1, a2, b1, b2, bm, h1, h2, hm1, hm2]).map some))
  match fn.constName?, args.size with
  | some ``ite, 5 => return ← synthBranch2 ``AstMetric.metric_ite_nle #[] #[args[1]!, args[2]!] args[3]! args[4]! 0 0
  | some ``dite, 5 => return ← synthBranch2 ``AstMetric.metric_dite_nle #[] #[args[1]!, args[2]!] args[3]! args[4]! 1 1
  | some ``cond, 4 => return ← synthBranch2 ``AstMetric.metric_cond_nle #[] #[args[1]!] args[2]! args[3]! 0 0
  | some ``Bool.casesOn, 4 =>
      let mW ← withTransparency .reducible (whnf args[1]!)
      if mW.isConstOf ``Bool.false then return ← synthMetric k args[2]!
      if mW.isConstOf ``Bool.true then return ← synthMetric k args[3]!
      return ← synthBranch2 ``AstMetric.metric_bool_casesOn_nle #[] #[args[1]!] args[2]! args[3]! 0 0
  | some ``Option.casesOn, 5 =>
      let mW ← withTransparency .reducible (whnf args[2]!)
      if mW.isAppOf ``Option.none then return ← synthMetric k args[3]!
      if mW.isAppOfArity ``Option.some 2 then return ← synthMetric k (mkApp args[4]! (mW.getArg! 1)).headBeta
      return ← synthBranch2 ``AstMetric.metric_option_casesOn_nle #[args[0]!] #[args[2]!] args[3]! args[4]! 0 1
  | some ``Sum.casesOn, 6 =>
      return ← synthBranch2 ``AstMetric.metric_sum_casesOn_nle #[args[0]!, args[1]!] #[args[3]!] args[4]! args[5]! 1 1
  | _, _ => pure ()
  if let some nm := fn.constName? then
    if let some (indInfo, isRec, numParams, numMinors, majorIdx, minorStart) ← getIndElimInfo? nm args then
      let major := args[majorIdx]!; let majorWhnf ← withTransparency .reducible (whnf major)
      if majorWhnf != major then
        let ast' ← withTransparency .default (whnfCore (mkAppN fn (args.set! majorIdx majorWhnf)))
        if ast' != ast then return ← synthMetric k ast'
      let majorTy ← inferType major; let env ← getEnv; let mut branchRes : Array (Nat × Expr × Expr) := #[]
      for i in [:numMinors] do
        let numFields := match env.find? indInfo.ctors[i]! with | some (.ctorInfo ci) => ci.numFields | _ => 0
        let (b, hLam) ← withBranchArity numFields args[minorStart + i]! (synthMetric k)
        branchRes := branchRes.push (numFields, b, hLam)
      return ← withLatestCtx do
        let mut bm := branchRes[0]!.2.1; let mut branchHles : Array Expr := #[mkLeRefl bm]
        for i in [1:branchRes.size] do
          let (bm', hm1, hm2) ← combineMax2 bm branchRes[i]!.2.1
          branchHles := (← if bm' == bm then pure branchHles else branchHles.mapM fun hPrev => mkAppM ``Nat.le_trans #[hPrev, hm1]).push hm2
          bm := bm'
        let motive ← withLocalDeclD `_v majorTy fun v => do mkLambdaFVars #[v] (mkNleProp (← k.mkAppOn (mkAppN fn (args.set! majorIdx v))) bm)
        let mut prfMinors : Array Expr := #[]
        for i in [:branchRes.size] do
          let (numFields, b, hLam) := branchRes[i]!
          let hle := match natLit? b, natLit? bm with | some nb, some nmVal => mkBleRefl nb nmVal | _, _ => if b == bm then mkLeRefl b else branchHles[i]!
          let mut cur := hLam; let mut fvs : Array (FVarId × Name × Expr) := #[]
          for _ in [:numFields] do
            let fvId ← mkFreshFVarId; fvs := fvs.push (fvId, cur.bindingName!, cur.bindingDomain!)
            cur := cur.bindingBody!.instantiate1 (mkFVar fvId)
          let h' ← withLCtx (fvs.foldl (init := ← getLCtx) fun lc (id, n, t) => lc.mkLocalDecl id n t) (← getLocalInstances) (mkAppM ``Nat.le_trans #[cur, hle])
          prfMinors := prfMinors.push (abstractFVars fvs h')
        return (bm, mkIndElimProof fn nm args isRec numParams majorIdx motive prfMinors)
  let sp := k.specForNode; let hdr := k.header; let isW := k.isWork
  match fn.constName? with
  | some ``ReductionDsl.Expr.var | some ``ReductionDsl.Expr.unit | some ``ReductionDsl.Expr.bool
  | some ``ReductionDsl.Expr.nat | some ``ReductionDsl.Expr.none | some ``ReductionDsl.Expr.nil =>
      let nm := fn.constName?.get!; let projNm := Name.mkStr ``AstCostSpec ("c" ++ nm.getString!.capitalize)
      let (nc, hc) ← evalSpecFieldHdr lvls hdr sp projNm (if nm == ``ReductionDsl.Expr.nat then some args.back! else none)
      return (nc, mkDirect lvls (exprMWCtorLem nm isW) hdr #[sp] args[2:].toArray #[nc] #[hc])
  | some nm =>
      if let some (projNm, qfLem, extraArg?, children) := exprCtorMeta? nm args then
        let lem := exprMWCtorLem nm isW; let ek := k.toExprKind; let eTail := args[2:].toArray
        let (nc, hc) ← do
          if projNm == ``AstCostSpec.cOp then
            let base := mkAppN (mkConst projNm lvls) (hdr[:5].toArray.push sp)
            let cExpr := match extraArg? with | some a => mkApp base a | none => base
            if let some hit := (← get).costMemo.get? cExpr then pure hit
            else if let some hit := (← get).localBounds.get? cExpr then
              modify fun s => { s with costMemo := s.costMemo.insert cExpr hit }; pure hit
            else
              let mut cur := cExpr
              let mut sub? : Option (MetricKind × Expr) := none
              for _ in [:8] do
                if let some m ← parseMetricApp cur none then
                  sub? := some m; break
                let some nxt ← unfoldNonArithStep? cur | break
                cur := nxt
              match sub? with
              | some (mkSub, astSub) =>
                  let (bSub, prfSub) ← synthMetric mkSub astSub
                  let res ← if ← canHoist cExpr then
                    pure (bSub, ← hoistProof (mkNleProp cExpr bSub) prfSub)
                  else pure (bSub, prfSub)
                  modify fun s => { s with costMemo := s.costMemo.insert cExpr res }
                  pure res
              | none => evalCost cExpr
          else evalSpecFieldHdr lvls hdr sp projNm extraArg?
        if isW then
          if nm == ``ReductionDsl.Expr.findB || nm == ``ReductionDsl.Expr.anyB || nm == ``ReductionDsl.Expr.mapB then
            let (nl, hl) ← synthMetric ek children[0]!; let (np, hp) ← synthMetric ek children[1]!
            return ← withLatestCtx do let (ntot, hs) ← combineAdd2Mul nc nl extraArg?.get! np; return (ntot, mkDirect lvls lem hdr #[sp] eTail #[nc, nl, np, ntot] #[hc, hl, hp, hs])
          if nm == ``ReductionDsl.Expr.ite || nm == ``ReductionDsl.Expr.caseOpt || nm == ``ReductionDsl.Expr.caseSum then
            let (ne, he) ← synthMetric ek children[0]!; let (n1, h1) ← synthMetric ek children[1]!; let (n2, h2) ← synthMetric ek children[2]!
            return ← withLatestCtx do let (nmB, hm1, hm2) ← combineMax2 n1 n2; let (ntot, hs) ← combineAdd3 nc ne nmB; return (ntot, mkDirect lvls lem hdr #[sp] eTail #[nc, ne, n1, n2, nmB, ntot] #[hc, he, h1, h2, hm1, hm2, hs])
          if nm == ``ReductionDsl.Expr.foldrB then
            let (nl, hl) ← synthMetric ek children[0]!; let (nz, hz) ← synthMetric ek children[1]!; let (nf, hf) ← synthMetric ek children[2]!
            return ← withLatestCtx do let (ntot, hs) ← combineAdd3Mul nc nl nz extraArg?.get! nf; return (ntot, mkDirect lvls lem hdr #[sp] eTail #[nc, nl, nz, nf, ntot] #[hc, hl, hz, hf, hs])
        let emitExpr (nats prfs : Array Expr) : MetaM Expr := match ek with
          | .exprQF hdr' qOp spT spM hTM => return mkDirect lvls qfLem hdr' #[qOp, spT, spM, ← mkExprLeOfCompLe hTM] eTail nats prfs
          | _ => return mkDirect lvls lem hdr #[sp] eTail nats prfs
        match children.size with
        | 1 => let (n1, h1) ← synthMetric ek children[0]!
               if !isW && natLit? nc == some 0 && natLit? n1 == some 0 then
                 if let .exprM _ _ := ek then
                   if let some zLem := exprZeroCtorLem? nm then
                     if let some hz ← getNonOpZeroProof? lvls hdr sp then
                       return (mkRawNatLit 0, mkDirect lvls zLem hdr #[sp, hz] eTail #[] #[h1])
               return ← withLatestCtx do let (ntot, hs) ← combineAdd2 nc n1; return (ntot, ← emitExpr #[nc, n1, ntot] #[hc, h1, hs])
        | 2 => let (n1, h1) ← synthMetric ek children[0]!; let (n2, h2) ← synthMetric ek children[1]!
               if !isW && natLit? nc == some 0 && natLit? n1 == some 0 && natLit? n2 == some 0 then
                 if let .exprM _ _ := ek then
                   if let some zLem := exprZeroCtorLem? nm then
                     if let some hz ← getNonOpZeroProof? lvls hdr sp then
                       return (mkRawNatLit 0, mkDirect lvls zLem hdr #[sp, hz] eTail #[] #[h1, h2])
               return ← withLatestCtx do let (ntot, hs) ← combineAdd3 nc n1 n2; return (ntot, ← emitExpr #[nc, n1, n2, ntot] #[hc, h1, h2, hs])
        | 3 => let (n1, h1) ← synthMetric ek children[0]!; let (n2, h2) ← synthMetric ek children[1]!; let (n3, h3) ← synthMetric ek children[2]!
               if !isW && natLit? nc == some 0 && natLit? n1 == some 0 && natLit? n2 == some 0 && natLit? n3 == some 0 then
                 if let .exprM _ _ := ek then
                   if let some zLem := exprZeroCtorLem? nm then
                     if let some hz ← getNonOpZeroProof? lvls hdr sp then
                       return (mkRawNatLit 0, mkDirect lvls zLem hdr #[sp, hz] eTail #[] #[h1, h2, h3])
               return ← withLatestCtx do let (ntot, hs) ← combineAdd4 nc n1 n2 n3; return (ntot, ← emitExpr #[nc, n1, n2, n3, ntot] #[hc, h1, h2, h3, hs])
        | _ => unreachable!
      let a (i : Nat) := args[args.size - i]!; let cTail := args[5:].toArray; let s := nm.getString!
      let cMWLem := Name.mkStr astMetricNs s!"astComp{if isW then "W" else "M"}_{s}_nle"
      let emitCompQF (qfPrfs? : Option (Array Expr)) (nats mid : Array Expr) : Expr := match k with
        | .compQF hdr qOp spT spM hTM => match qfPrfs? with
            | some qps => mkDirect lvls (Name.mkStr astMetricNs s!"astCompQF_{s}_true_le") hdr #[qOp, spT, spM] cTail nats (qps ++ mid)
            | none => mkDirect lvls (Name.mkStr astMetricNs s!"astCompQF_{s}_le") hdr #[qOp, spT, spM, hTM] cTail nats mid
        | _ => mkDirect lvls cMWLem hdr #[sp] cTail nats mid
      let compSpecAndExpr (es : Array Expr) : AstM (Option (Array Expr) × Expr × MetricKind) := match k with
        | .compQF hdr qOp spT spM _ => do
            let mut qps : Array Expr := #[]; let mut all := true
            for e in es do
              match ← synthQFree hdr[0]! hdr[1]! qOp e with | some h => qps := qps.push h | none => all := false; break
            return if all then (some qps, spT, .exprM hdr spT) else (none, spM, k.toExprKind)
        | _ => return (none, sp, k.toExprKind)
      let sqArgs? : Option (Array Expr) :=
        if isW && sp.isAppOfArity ``AstMetric.sqWeightSpec 7 then
          let sa := sp.getAppArgs; some #[sa[5]!, sa[6]!]
        else none
      match nm with
      | ``ReductionDsl.Comp.ret | ``ReductionDsl.Comp.sample | ``ReductionDsl.Comp.query =>
          if let some sqA := sqArgs? then
            if nm == ``ReductionDsl.Comp.ret then
              return (mkRawNatLit 0, mkDirect lvls ``AstMetric.astCompW_ret_sqWeightSpec hdr sqA cTail #[] #[])
            let wFn := if nm == ``ReductionDsl.Comp.sample then sqA[0]! else sqA[1]!
            let (nc, hc) ← evalCost (mkApp wFn (a 2))
            let sqLem := if nm == ``ReductionDsl.Comp.sample then ``AstMetric.astCompW_sample_sqWeightSpec else ``AstMetric.astCompW_query_sqWeightSpec
            return (nc, mkDirect lvls sqLem hdr sqA cTail #[nc] #[hc])
          let (nc, hc) ← evalSpecFieldHdr lvls hdr sp (Name.mkStr ``AstCostSpec ("c" ++ s.capitalize)) (if nm == ``ReductionDsl.Comp.ret then none else some (a 2))
          let (ne, he) ← synthMetric k.toExprKind (a 1)
          return ← withLatestCtx do
            let (ntot, hs) ← combineAdd2 nc ne
            return (ntot, match k with
              | .compQF _ qOp spT spM _ => mkDirect lvls (Name.mkStr astMetricNs s!"astCompQF_{s}_nle") hdr #[qOp, spT, spM] cTail #[nc, ne, ntot] #[hc, he, hs]
              | _ => mkDirect lvls cMWLem hdr #[sp] cTail #[nc, ne, ntot] #[hc, he, hs])
      | ``ReductionDsl.Comp.bind =>
          let cArg := (a 2).consumeMData; let kArg := a 1
          if cArg.isAppOfArity ``ReductionDsl.Comp.ret 8 then
            let eArg := cArg.getAppArgs.back!
            let brTail := #[cTail[0]!, cTail[1]!, cTail[2]!, eArg, kArg]
            if let some sqA := sqArgs? then
              let (nk, hk) ← synthMetric k kArg
              return (nk, mkDirect lvls ``AstMetric.astCompW_bind_ret_sqWeightSpec hdr sqA brTail #[nk] #[hk])
            let cBindExpr := mkAppN (mkConst ``AstCostSpec.cBind lvls) (hdr[:5].toArray.push sp)
            let cRetExpr := mkAppN (mkConst ``AstCostSpec.cRet lvls) (hdr[:5].toArray.push sp)
            let (nbr, hbr) ← evalCost (mkNAdd cBindExpr cRetExpr)
            let (ne, he) ← synthMetric k.toExprKind eArg
            let (nk, hk) ← synthMetric k kArg
            return ← withLatestCtx do
              let (ntot, hs) ← combineAdd3 nbr ne nk
              return (ntot, match k with
                | .compQF _ qOp spT spM _ => mkDirect lvls ``AstMetric.astCompQF_bind_ret_nle hdr #[qOp, spT, spM] brTail #[nbr, ne, nk, ntot] #[hbr, he, hk, hs]
                | _ => mkDirect lvls (if isW then ``AstMetric.astCompW_bind_ret_nle else ``AstMetric.astCompM_bind_ret_nle) hdr #[sp] brTail #[nbr, ne, nk, ntot] #[hbr, he, hk, hs])
          if let some sqA := sqArgs? then
            let (n1, h1) ← synthMetric k cArg; let (n2, h2) ← synthMetric k kArg
            return ← withLatestCtx do
              if natLit? n1 == some 0 then
                return (n2, mkDirect lvls ``AstMetric.astCompW_bind_zl_sqWeightSpec hdr sqA cTail #[n2] #[h1, h2])
              if natLit? n2 == some 0 then
                return (n1, mkDirect lvls ``AstMetric.astCompW_bind_zr_sqWeightSpec hdr sqA cTail #[n1] #[h1, h2])
              let (ntot, hs) ← combineAdd2 n1 n2
              return (ntot, mkDirect lvls ``AstMetric.astCompW_bind_sqWeightSpec hdr sqA cTail #[n1, n2, ntot] #[h1, h2, hs])
          let (nc, hc) ← evalSpecFieldHdr lvls hdr sp ``AstCostSpec.cBind
          let (n1, h1) ← synthMetric k cArg; let (n2, h2) ← synthMetric k kArg
          return ← withLatestCtx do
            let (ntot, hs) ← combineAdd3 nc n1 n2
            return (ntot, match k with
              | .compQF _ qOp spT spM _ => mkDirect lvls ``AstMetric.astCompQF_bind_nle hdr #[qOp, spT, spM] cTail #[nc, n1, n2, ntot] #[hc, h1, h2, hs]
              | _ => mkDirect lvls cMWLem hdr #[sp] cTail #[nc, n1, n2, ntot] #[hc, h1, h2, hs])
      | ``ReductionDsl.Comp.ite | ``ReductionDsl.Comp.caseOpt | ``ReductionDsl.Comp.caseSum =>
          let (e, c1, c2) := (a 3, a 2, a 1); let (n1, h1) ← synthMetric k c1; let (n2, h2) ← synthMetric k c2
          if let some sqA := sqArgs? then
            return ← withLatestCtx do
              let (nmB, hm1, hm2) ← combineMax2 n1 n2
              let sqLem := Name.mkStr astMetricNs s!"astCompW_{s}_sqWeightSpec"
              return (nmB, mkDirect lvls sqLem hdr sqA cTail #[n1, n2, nmB] #[h1, h2, hm1, hm2])
          let (qps?, spUse, ekUse) ← compSpecAndExpr #[e]
          let (nk, hk) ← evalSpecFieldHdr lvls hdr spUse (Name.mkStr ``AstCostSpec ("cC" ++ s.capitalize))
          let (ne, he) ← synthMetric ekUse e
          return ← withLatestCtx do
            if isW then
              let (nmB, hm1, hm2) ← combineMax2 n1 n2; let (ntot, hs) ← combineAdd3 nk ne nmB
              return (ntot, mkDirect lvls cMWLem hdr #[sp] cTail #[nk, ne, n1, n2, nmB, ntot] #[hk, he, h1, h2, hm1, hm2, hs])
            let (ntot, hs) ← combineAdd4 nk ne n1 n2
            return (ntot, emitCompQF qps? #[nk, ne, n1, n2, ntot] #[hk, he, h1, h2, hs])
      | ``ReductionDsl.Comp.iter | ``ReductionDsl.Comp.findM | ``ReductionDsl.Comp.anyM | ``ReductionDsl.Comp.mapM =>
          let (kArg, e, b) := (a 3, a 2, a 1); let (nb, hb) ← synthMetric k b
          let (qps?, spUse, ekUse) ← compSpecAndExpr #[e]
          let (nk, hk) ← evalSpecFieldHdr lvls hdr spUse (Name.mkStr ``AstCostSpec ("c" ++ s.capitalize)) (some kArg)
          let (ne, he) ← synthMetric ekUse e
          return ← withLatestCtx do
            let (ntot, hs) ← if isW then combineAdd2Mul nk ne kArg nb else combineAdd3 nk ne nb
            return (ntot, emitCompQF qps? #[nk, ne, nb, ntot] #[hk, he, hb, hs])
      | ``ReductionDsl.Comp.consumeFirstM | ``ReductionDsl.Comp.foldM =>
          let isCfm := nm == ``ReductionDsl.Comp.consumeFirstM
          let (kArg, l, x2, x3) := (a 4, a 3, a 2, a 1); let (e2, cArg) := if isCfm then (x3, x2) else (x2, x3)
          let (nc, hc) ← synthMetric k cArg
          let (qps?, spUse, ekUse) ← compSpecAndExpr #[l, e2]
          let (nk, hk) ← evalSpecFieldHdr lvls hdr spUse (Name.mkStr ``AstCostSpec ("c" ++ s.capitalize)) (some kArg)
          let (nl, hl) ← synthMetric ekUse l; let (ne2, he2) ← synthMetric ekUse e2
          return ← withLatestCtx do
            let (ntot, hs) ← if isW then (if isCfm then combineAdd2MulAdd nk nl kArg nc ne2 else combineAdd3Mul nk nl ne2 kArg nc)
              else (if isCfm then combineAdd4 nk nl nc ne2 else combineAdd4 nk nl ne2 nc)
            let nats := if isCfm then #[nk, nl, nc, ne2, ntot] else #[nk, nl, ne2, nc, ntot]
            let mid := if isCfm then #[hk, hl, hc, he2, hs] else #[hk, hl, he2, hc, hs]
            return (ntot, emitCompQF qps? nats mid)
      | _ => pure ()
  | none => pure ()
  if let some (wrappers, lFn, lArgs) ← splitVarLamApp? ast then
    let rewrap (body : Expr) : Expr := wrappers.foldr (fun pfx acc => mkApp pfx acc) body
    let saved ← get; let mSaved ← Meta.saveState
    try
      let (b, hLam) ← withBranchArity lArgs.size lFn (fun body => synthMetric k (rewrap body))
      return (b, mkAppN hLam lArgs)
    catch _ =>
      mSaved.restore; set saved
  if let some ast' ← unfoldHeadOne? ast then
    let v0 := (← get).visitCount; let (b, prf) ← synthMetric k ast'
    let isContinuation := ast.getAppArgs.any fun a => a.consumeMData.isLambda
    let isLetC := ast.getAppFn.constName?.map (·.getString! == "letC") |>.getD false
    let isBetaOrLet := ast.isLet || fn.isLambda || fn.isLet
    let shouldHoist ←
      if prf.isFVar || isLetC || isBetaOrLet then pure false
      else if isContinuation then
        let c := (← get).lamUnfoldCount + 1
        modify fun s => { s with lamUnfoldCount := c }
        pure (c % 24 == 0 && (← get).visitCount - v0 ≥ 32)
      else
        pure ((← get).visitCount - v0 ≥ 32)
    if shouldHoist && (← canHoist ast) then return ← hoistAndMemo k ast b prf
    return (b, prf)
  let mApp ← k.mkAppOn ast; return (mApp, mkLeRefl mApp)

meta partial def synthLhs (lhs : Expr) (hTMOpt : Option Expr) : AstM (Expr × Expr) := withLatestCtx do
  let lhs := lhs.consumeMData
  if let some (e1, e2) := splitNatAdd lhs then
    let (na, ha) ← synthLhs e1 hTMOpt; let (nb, hb) ← synthLhs e2 hTMOpt
    return ← withLatestCtx do
      let (ntot, hs) ← combineAdd2 na nb
      return (ntot, mkNTrans (mkNAdd e1 e2) (mkNAdd na nb) ntot (mkNAddLe e1 na e2 nb ha hb) hs)
  if lhs.isAppOfArity ``HMul.hMul 6 || lhs.isAppOfArity ``Nat.mul 2 then
    let (kExpr, a) := if lhs.isAppOfArity ``HMul.hMul 6 then (lhs.getArg! 4, lhs.getArg! 5) else (lhs.getArg! 0, lhs.getArg! 1)
    let (na, ha) ← synthLhs a hTMOpt
    return ← withLatestCtx do
      let prf0 := mkAppN (mkConst ``AstMetric.nat_nle_mul_left) #[kExpr, a, na, ha]
      let (res, hmul) ← combineMul kExpr na
      return if res == mkNMul kExpr na then (res, prf0) else (res, mkNTrans (mkNMul kExpr a) (mkNMul kExpr na) res prf0 hmul)
  if let some (mk, ast) ← parseMetricApp lhs hTMOpt then return ← synthMetric mk ast
  if let some n ← whnfNatLit? lhs then let lit := mkRawNatLit n; return (lit, mkLeRefl lit)
  return (lhs, mkLeRefl lhs)

end

/-! ## §5. Local Context Indexing & User-Facing Tactics -/

meta def metricAstHead? (lhs : Expr) : Option Name :=
  let fn := lhs.getAppFn; let args := lhs.getAppArgs
  if ((fn.isConstOf ``astExprM || fn.isConstOf ``astCompM || fn.isConstOf ``astExprW || fn.isConstOf ``astCompW) && args.size ≥ 9) ||
     ((fn.isConstOf ``astExprQF || fn.isConstOf ``astCompQF) && args.size ≥ 11) then
    args.back!.consumeMData.getAppFn.constName?
  else none

meta def initAstState (g : MVarId) : MetaM AstState := do
  let lctx ← getLCtx
  let mut lb : Std.HashMap Expr (Expr × Expr) := {}
  let mut lpb : Std.HashMap Name (Array (Expr × Bool)) := {}
  let mut lqf : Std.HashMap Expr Expr := {}
  for d in lctx do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    if ty.isForall then
      let mut body := ty; while body.isForall do body := body.bindingBody!.consumeMData
      if body.isAppOfArity ``LE.le 4 then
        if let some hNm := metricAstHead? (body.getArg! 2) then lpb := lpb.insert hNm ((lpb.getD hNm #[]).push (d.toExpr, false))
      else if body.isAppOfArity ``Eq 3 then
        if let some hNm := metricAstHead? (body.getArg! 1) then lpb := lpb.insert hNm ((lpb.getD hNm #[]).push (d.toExpr, true))
    else if ty.isAppOfArity ``LE.le 4 then lb := lb.insert (ty.getArg! 2) (ty.getArg! 3, d.toExpr)
    else if ty.isAppOfArity ``Eq 3 then
      let (lhs, rhs) := (ty.getArg! 1, ty.getArg! 2)
      if rhs.isConstOf ``Bool.true && lhs.isAppOf ``exprQFree then lqf := lqf.insert lhs.getAppArgs.back! d.toExpr
      else if (← inferType lhs).isConstOf ``Nat then lb := lb.insert lhs (rhs, ← mkAppM ``Nat.le_of_eq #[d.toExpr])
  return { goal := g, hoistLCtx := lctx, localBounds := lb, localPolyBounds := lpb, localQF := lqf }

meta partial def normForOmega (e : Expr) : MetaM Expr := do
  match e.consumeMData with
  | .lit (.natVal n) => return mkNatLit n
  | e' =>
      if e'.isAppOfArity ``Nat.succ 1 then return ← mkAppM ``HAdd.hAdd #[← normForOmega (e'.getArg! 0), mkNatLit 1]
      if let some (isAdd, a, b) := splitBinNat? e' then return ← mkAppM (if isAdd then ``HAdd.hAdd else ``HMul.hMul) #[← normForOmega a, ← normForOmega b]
      if e'.isAppOfArity ``HSub.hSub 6 then return ← mkAppM ``HSub.hSub #[← normForOmega (e'.getArg! 4), ← normForOmega (e'.getArg! 5)]
      if e'.isAppOfArity ``Nat.sub 2 then return ← mkAppM ``HSub.hSub #[← normForOmega (e'.getArg! 0), ← normForOmega (e'.getArg! 1)]
      if e'.isAppOfArity ``Max.max 4 then return ← mkAppM ``Max.max #[← normForOmega (e'.getArg! 2), ← normForOmega (e'.getArg! 3)]
      return e'

/-! ### Fast Reflective Linear + `max` Goal Closer (Avoids `omega` `max` Explosion) -/

private meta inductive MLinTerm where
  | const (n : Nat)
  | var (i : Nat)
  | add (a b : MLinTerm)
  | scale (k : Nat) (a : MLinTerm)
  | scaleR (a : MLinTerm) (k : Nat)
  | max (a b : MLinTerm)

private meta def mLinInsertAdd (v c : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => if c == 0 then [] else [(v, c)]
  | (v', c') :: rest =>
      if v == v' then (v', c + c') :: rest
      else if v < v' then if c == 0 then (v', c') :: rest else (v, c) :: (v', c') :: rest
      else (v', c') :: mLinInsertAdd v c rest

private meta def mLinMapAdd : List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | [], q => q
  | (v, c) :: ps, q => mLinInsertAdd v c (mLinMapAdd ps q)

private meta def mLinMapScale (k : Nat) (p : List (Nat × Nat)) : List (Nat × Nat) :=
  if k == 0 then [] else p.map fun (v, c) => (v, k * c)

private meta def mLinMapExtract (v : Nat) : List (Nat × Nat) → Nat × List (Nat × Nat)
  | [] => (0, [])
  | (v', c') :: rest =>
      if v == v' then (c', rest)
      else let r := mLinMapExtract v rest; (r.1, (v', c') :: r.2)

private meta def mLinMapMax : List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | [], q => q
  | (v, c) :: ps, q => let r := mLinMapExtract v q; mLinInsertAdd v (max c r.1) (mLinMapMax ps r.2)

private meta def mLinMapMin : List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | [], _ => []
  | (v, c) :: ps, q => let r := mLinMapExtract v q; mLinInsertAdd v (min c r.1) (mLinMapMin ps r.2)

private meta def mLinPairLe (a b : Nat × List (Nat × Nat)) : Bool :=
  if a.1 > b.1 then false
  else a.2.all fun (v, cL) =>
    let (cR, _) := mLinMapExtract v b.2
    cL ≤ cR

private meta def MLinTerm.toUpper : MLinTerm → Nat × List (Nat × Nat)
  | .const n => (n, [])
  | .var i => (0, [(i, 1)])
  | .add a b => let ua := a.toUpper; let ub := b.toUpper; (ua.1 + ub.1, mLinMapAdd ua.2 ub.2)
  | .scale k a => let ua := a.toUpper; (k * ua.1, mLinMapScale k ua.2)
  | .scaleR a k => let ua := a.toUpper; (k * ua.1, mLinMapScale k ua.2)
  | .max a b => let ua := a.toUpper; let ub := b.toUpper; (Max.max ua.1 ub.1, mLinMapMax ua.2 ub.2)

private meta def MLinTerm.toLower : MLinTerm → Nat × List (Nat × Nat)
  | .const n => (n, [])
  | .var i => (0, [(i, 1)])
  | .add a b => let la := a.toLower; let lb := b.toLower; (la.1 + lb.1, mLinMapAdd la.2 lb.2)
  | .scale k a => let la := a.toLower; (k * la.1, mLinMapScale k la.2)
  | .scaleR a k => let la := a.toLower; (k * la.1, mLinMapScale k la.2)
  | .max a b => let la := a.toLower; let lb := b.toLower; (min la.1 lb.1, mLinMapMin la.2 lb.2)

private meta def MLinTerm.quote : MLinTerm → Expr
  | .const n => mkApp (mkConst ``AstMetric.LinTerm.const) (mkRawNatLit n)
  | .var i => mkApp (mkConst ``AstMetric.LinTerm.var) (mkRawNatLit i)
  | .add a b => mkApp2 (mkConst ``AstMetric.LinTerm.add) a.quote b.quote
  | .scale k a => mkApp2 (mkConst ``AstMetric.LinTerm.scale) (mkRawNatLit k) a.quote
  | .scaleR a k => mkApp2 (mkConst ``AstMetric.LinTerm.scaleR) a.quote (mkRawNatLit k)
  | .max a b => mkApp2 (mkConst ``AstMetric.LinTerm.max) a.quote b.quote

private meta def MLinTerm.evalExpr (hAdd hMul hMax : Expr) (atoms : Array Expr) : MLinTerm → Expr
  | .const n => mkRawNatLit n
  | .var i => atoms[i]!
  | .add a b => mkApp2 hAdd (a.evalExpr hAdd hMul hMax atoms) (b.evalExpr hAdd hMul hMax atoms)
  | .scale k a => mkApp2 hMul (mkRawNatLit k) (a.evalExpr hAdd hMul hMax atoms)
  | .scaleR a k => mkApp2 hMul (a.evalExpr hAdd hMul hMax atoms) (mkRawNatLit k)
  | .max a b => mkApp2 hMax (a.evalExpr hAdd hMul hMax atoms) (b.evalExpr hAdd hMul hMax atoms)

private meta def MLinTerm.hasVar (v : Nat) : MLinTerm → Bool
  | .const _ => false
  | .var i => i == v
  | .add a b | .max a b => a.hasVar v || b.hasVar v
  | .scale _ a | .scaleR a _ => a.hasVar v

private meta def quoteLinAtoms (atoms : Array Expr) : Expr :=
  let natTy := mkConst ``Nat
  let nilE := mkApp (mkConst ``List.nil [Level.zero]) natTy
  let consFn := mkApp (mkConst ``List.cons [Level.zero]) natTy
  atoms.foldr (fun x acc => mkApp2 consFn x acc) nilE

private meta def findOrAddLinAtom (e : Expr) (allowNew : Bool) : StateRefT (Array Expr) MetaM (Option Nat) := do
  let arr ← get
  for i in [:arr.size] do
    if arr[i]! == e then return some i
  for i in [:arr.size] do
    if (← withTransparency .reducible (isDefEq arr[i]! e)) then return some i
  if !allowNew then return none
  modify (·.push e)
  return some arr.size

private meta partial def reifyLin (allowNew : Bool) (e : Expr) : StateRefT (Array Expr) MetaM (Option MLinTerm) := do
  let e := e.consumeMData
  if let some n := natLit? e then return some (.const n)
  if e.isAppOfArity ``Nat.succ 1 then
    let some a ← reifyLin allowNew (e.getArg! 0) | return none
    return some (.add a (.const 1))
  if let some (isAdd, a, b) := splitBinNat? e then
    if isAdd then
      let some ta ← reifyLin allowNew a | return none
      let some tb ← reifyLin allowNew b | return none
      return some (.add ta tb)
    else
      if let some nk := natLit? a then
        let some tb ← reifyLin allowNew b | return none
        return some (.scale nk tb)
      if let some nk := natLit? b then
        let some ta ← reifyLin allowNew a | return none
        return some (.scaleR ta nk)
  if e.isAppOfArity ``Max.max 4 then
    let some ta ← reifyLin allowNew (e.getArg! 2) | return none
    let some tb ← reifyLin allowNew (e.getArg! 3) | return none
    return some (.max ta tb)
  let some idx ← findOrAddLinAtom e allowNew | return none
  return some (.var idx)

private meta def tryLinSolveGoal (g : MVarId) : MetaM Bool := do
  g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let (ub, rhs) ←
      if ty.isAppOfArity ``LE.le 4 then pure (ty.getArg! 2, ty.getArg! 3)
      else if ty.isAppOfArity ``Nat.le 2 then pure (ty.getArg! 0, ty.getArg! 1)
      else return false
    let ((lt?, rt?), atoms) ← (do
      let lt? ← reifyLin true ub
      let rt? ← reifyLin true rhs
      return (lt?, rt?)).run #[]
    let (some lt, some rt) := (lt?, rt?) | return false
    if atoms.size > 64 then return false
    let upL := lt.toUpper
    let loR := rt.toLower
    let envE := quoteLinAtoms atoms
    if mLinPairLe upL loR then
      let prf := mkApp4 (mkConst ``AstMetric.linTerm_le_of_check) envE lt.quote rt.quote rflBoolTrue
      if ← isTypeCorrect prf then
        g.assign prf; return true
      return false
    -- Greedy Farkas pass over local `Nat` `≤`, `<`, `=` hyps mentioning existing `atoms`
    let mut hyps : Array (MLinTerm × MLinTerm × Expr) := #[]
    for i in [:atoms.size] do
      let a := atoms[i]!.consumeMData
      let minArgs? : Option (Expr × Expr) :=
        if a.isAppOfArity ``Min.min 4 then some (a.getArg! 2, a.getArg! 3)
        else if a.isAppOfArity ``Nat.min 2 then some (a.getArg! 0, a.getArg! 1)
        else none
      if let some (mx, my) := minArgs? then
        if let some tx := (← (reifyLin false mx).run atoms).1 then
          hyps := hyps.push (.var i, tx, mkApp2 (mkConst ``Nat.min_le_left) mx my)
        if let some ty := (← (reifyLin false my).run atoms).1 then
          hyps := hyps.push (.var i, ty, mkApp2 (mkConst ``Nat.min_le_right) mx my)
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let hty := (← instantiateMVars d.type).consumeMData
      if hty.isAppOfArity ``LE.le 4 then
        if (← inferType (hty.getArg! 2)).isConstOf ``Nat then
          if let (some ta, some tb) := ((← (reifyLin false (hty.getArg! 2)).run atoms).1, (← (reifyLin false (hty.getArg! 3)).run atoms).1) then
            hyps := hyps.push (ta, tb, d.toExpr)
      else if hty.isAppOfArity ``Nat.le 2 then
        if let (some ta, some tb) := ((← (reifyLin false (hty.getArg! 0)).run atoms).1, (← (reifyLin false (hty.getArg! 1)).run atoms).1) then
          hyps := hyps.push (ta, tb, d.toExpr)
      else if hty.isAppOfArity ``Eq 3 then
        if (← inferType (hty.getArg! 1)).isConstOf ``Nat then
          if let (some ta, some tb) := ((← (reifyLin false (hty.getArg! 1)).run atoms).1, (← (reifyLin false (hty.getArg! 2)).run atoms).1) then
            hyps := hyps.push (ta, tb, mkApp3 (mkConst ``Nat.le_of_eq) (hty.getArg! 1) (hty.getArg! 2) d.toExpr)
            hyps := hyps.push (tb, ta, mkApp3 (mkConst ``Nat.le_of_eq) (hty.getArg! 2) (hty.getArg! 1)
              (mkApp4 (mkConst ``Eq.symm [Level.one]) (mkConst ``Nat) (hty.getArg! 1) (hty.getArg! 2) d.toExpr))
    if hyps.isEmpty then return false
    let z := mkRawNatLit 0
    let hAdd := (← mkAppM ``HAdd.hAdd #[z, z]).appFn!.appFn!
    let hMul := (← mkAppM ``HMul.hMul #[z, z]).appFn!.appFn!
    let hMax := (← mkAppM ``Max.max #[z, z]).appFn!.appFn!
    let mut lAcc? : Option MLinTerm := none
    let mut rAcc? : Option MLinTerm := none
    let mut hAcc? : Option Expr := none
    let mut curL := upL
    let mut curR := loR
    for _ in [:16] do
      if mLinPairLe curL curR then break
      let mut stepOpt : Option (MLinTerm × MLinTerm × Expr) := none
      -- Check variable deficits
      for (v, cL) in curL.2 do
        if stepOpt.isSome then break
        let (cR, _) := mLinMapExtract v curR.2
        if cL > cR then
          let d := cL - cR
          for (hl, hr, hPrf) in hyps do
            if stepOpt.isSome then break
            match hl with
            | .var i =>
                if i == v && !hr.hasVar i then
                  let hlE := hl.evalExpr hAdd hMul hMax atoms
                  let hrE := hr.evalExpr hAdd hMul hMax atoms
                  let (sl, sr, sh) :=
                    if d == 1 then (hl, hr, hPrf)
                    else (.scale d hl, .scale d hr, mkApp4 (mkConst ``Nat.mul_le_mul_left) hlE hrE (mkRawNatLit d) hPrf)
                  stepOpt := some (sl, sr, sh)
            | _ => pure ()
      -- Check constant deficit using `const c ≤ var j` hyps
      if stepOpt.isNone && curL.1 > curR.1 then
        let d := curL.1 - curR.1
        for (hl, hr, hPrf) in hyps do
          if stepOpt.isSome then break
          match hl, hr with
          | .const c, .var j =>
              if c > 0 then
                let (cR, _) := mLinMapExtract j curR.2
                let (cL, _) := mLinMapExtract j curL.2
                if cR > cL then
                  let k := min (cR - cL) ((d + c - 1) / c)
                  let hlE := hl.evalExpr hAdd hMul hMax atoms
                  let hrE := hr.evalExpr hAdd hMul hMax atoms
                  let (sl, sr, sh) :=
                    if k == 1 then (hl, hr, hPrf)
                    else (.scale k hl, .scale k hr, mkApp4 (mkConst ``Nat.mul_le_mul_left) hlE hrE (mkRawNatLit k) hPrf)
                  stepOpt := some (sl, sr, sh)
          | _, _ => pure ()
      let some (sl, sr, sh) := stepOpt | break
      let uSr := sr.toUpper; let lSl := sl.toLower
      curL := (curL.1 + uSr.1, mLinMapAdd curL.2 uSr.2)
      curR := (curR.1 + lSl.1, mLinMapAdd curR.2 lSl.2)
      match lAcc?, rAcc?, hAcc? with
      | none, none, none => lAcc? := some sl; rAcc? := some sr; hAcc? := some sh
      | some la, some ra, some ha =>
          let laE := la.evalExpr hAdd hMul hMax atoms
          let raE := ra.evalExpr hAdd hMul hMax atoms
          let slE := sl.evalExpr hAdd hMul hMax atoms
          let srE := sr.evalExpr hAdd hMul hMax atoms
          lAcc? := some (.add la sl)
          rAcc? := some (.add ra sr)
          hAcc? := some (mkApp6 (mkConst ``Nat.add_le_add) laE raE slE srE ha sh)
      | _, _, _ => break
    if !mLinPairLe curL curR then return false
    let (some lAcc, some rAcc, some hAcc) := (lAcc?, rAcc?, hAcc?) | return false
    let prf := mkApp7 (mkConst ``AstMetric.linTerm_le_of_check_with_le)
      envE lt.quote rt.quote lAcc.quote rAcc.quote hAcc rflBoolTrue
    if ← isTypeCorrect prf then
      g.assign prf; return true
    return false

meta partial def runAutoAst (hTMOpt : Option Expr) : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let ty0 := (← instantiateMVars (← g.getType)).consumeMData
    let ty ← if ty0.isAppOfArity ``LE.le 4 || ty0.isAppOfArity ``Eq 3 || ty0.isAppOfArity ``Nat.le 2 then pure ty0 else do pure (← whnfR ty0).consumeMData
    if ty.isAppOfArity ``Eq 3 && (ty.getArg! 2).isConstOf ``Bool.true && (ty.getArg! 1).isAppOf ``exprQFree then
      let args := (ty.getArg! 1).getAppArgs; let e := args.back!
      let (res, st) ← (synthQFreeTyped args[0]! args[1]! args[2]! e).run (← initAstState g)
      let some prf := res | throwError "auto_qfree: expression is not provably qFree:{indentD e}"
      g.assign (wrapHoisted st.hoisted prf); setGoals []; return
    if ty.isAppOfArity ``Eq 3 then
      if let some 0 ← whnfNatLit? (ty.getArg! 2) then
        let [g'] ← g.apply (mkConst ``Nat.eq_zero_of_le_zero) | throwError "auto_ast: failed to apply `Nat.eq_zero_of_le_zero`"
        setGoals [g']; runAutoAst hTMOpt; return
    let (lhs, rhs) ←
      if ty.isAppOfArity ``LE.le 4 then pure (ty.getArg! 2, ty.getArg! 3)
      else if ty.isAppOfArity ``Nat.le 2 then pure (ty.getArg! 0, ty.getArg! 1)
      else throwError "auto_ast: expected a `≤` (or `= 0` / `exprQFree ... = true`) goal, got:{indentD ty}"
    let ((b, prf), st) ← (synthLhs lhs hTMOpt).run (← initAstState g)
    let closed ← withLCtx st.hoistLCtx (← getLocalInstances) do
      match (← whnfNatLit? b), (← whnfNatLit? rhs) with
      | some nb, some nr =>
          if nb ≤ nr then
            let tail ← do
              if rhs.hasFVar then
                if let some (_, hrhs) ← synthNatEq? rhs then
                  let hsym := mkApp4 (mkConst ``Eq.symm [Level.one]) (mkConst ``Nat) rhs (mkRawNatLit nr) hrhs
                  pure (mkNTrans (mkRawNatLit nb) (mkRawNatLit nr) rhs (mkBleRefl nb nr) (mkApp3 (mkConst ``AstMetric.nat_nle_of_eq) (mkRawNatLit nr) rhs hsym))
                else pure (mkBleRefl nb nr)
              else pure (mkBleRefl nb nr)
            g.assign (wrapHoisted st.hoisted (mkNTrans lhs b rhs prf tail)); return true
          throwError "auto_ast: synthesized bound {nb} exceeds target {nr}"
      | _, _ => return false
    if closed then setGoals []; return
    let bNorm ← normForOmega b
    let m ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``LE.le #[bNorm, rhs])
    g.assign (wrapHoisted st.hoisted (← withLCtx st.hoistLCtx (← getLocalInstances) (mkAppM ``Nat.le_trans #[prf, m])))
    if (← tryLinSolveGoal m.mvarId!) then
      setGoals []; return
    setGoals [m.mvarId!]
    try evalTactic (← `(tactic| omega))
    catch ex => throwError "auto_ast: synthesized bound `{bNorm}` did not close `{bNorm} ≤ {rhs}` via `omega`:\n{ex.toMessageData}"

syntax (name := autoAstTac) "auto_ast" (ppSpace "[" term "]")? : tactic

elab_rules : tactic
  | `(tactic| auto_ast) => runAutoAst none
  | `(tactic| auto_ast [$h:term]) => do runAutoAst (some (← elabTerm h none))

end Computational.Proofs.WordRAM.Compile.Auto.AstTactic
