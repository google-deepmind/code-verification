/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.MainSecurity.OracleWordRAM
public meta import Computational.Proofs.Tactics.WramOmegaDefs
public meta import Lean.Elab.Tactic
public meta import Lean.Elab.Tactic.Omega

/-!
# Closing Word-Size Bounds (`fits`)

Adapted from `cslib-frontier` (`CslibFrontier.Tactic.Fits`) for `MainSecurity.Fits`.

`MainSecurity.Fits w v` states `v < 2 ^ w`. `fits` proves `Fits w v` or `v < 2 ^ w` goals by
unfolding `MainSecurity.Fits` in the goal and in all hypotheses mentioning it, running `omega`, and
when needed injecting targeted dominance facts (`Nat.div_le_self`, `Nat.mod_le`, `Nat.mod_lt`,
`Nat.and_le_left`/`right`, `Nat.shiftRight_le`, `Nat.xor_lt_two_pow`, `Nat.or_lt_two_pow`,
`Nat.lt_two_pow_self`, shift-left/product bounds, power-of-two monotonicity, and `Fin.isLt`).

Also tags `MainSecurity.Fits` as `@[wram_arith]` so `wram_omega` and `stride_omega` unfold it
automatically.

## Main definitions

* `fits`, `fits [h₁, h₂]`: prove word-size bounds `MainSecurity.Fits w v` or `v < 2 ^ w`.
* `reduceFits`: lightweight target-local `simproc` rewriting provable `MainSecurity.Fits w v` to
  `True`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Tactics.Fits

attribute [wram_arith] MainSecurity.Fits

open Lean Meta Elab Tactic
open Computational.Proofs.Tactics.WramOmegaDefs (isPowerOfTwo proveOmega?)

private meta def isIntPowerOfTwo (e : Expr) : Bool :=
  match_expr e with
  | HPow.hPow α β _ _ b _ =>
    α.isConstOf ``Int && β.isConstOf ``Nat &&
      match_expr b with
      | OfNat.ofNat _ n _ => n.rawNatLit? == some 2 || n.nat? == some 2
      | Int.ofNat n => n.rawNatLit? == some 2 || n.nat? == some 2
      | _ => false
  | _ => false

private meta def intPowerExp? (e : Expr) : Option Expr :=
  if isIntPowerOfTwo e then
    let_expr HPow.hPow _ _ _ _ _ k := e | none
    some k
  else none

private meta def unfoldFits (e : Expr) : CoreM Expr :=
  deltaExpand e fun n => n == ``MainSecurity.Fits

private meta def mentionsFits (e : Expr) : Bool :=
  (e.find? (·.isConstOf ``MainSecurity.Fits)).isSome

private meta def isWordBound (e : Expr) : Bool :=
  mentionsFits e || match_expr e with
    | LT.lt _ _ _ b => isPowerOfTwo b || isIntPowerOfTwo b
    | LE.le _ _ a _ =>
      match_expr a with
      | Neg.neg _ _ p => isIntPowerOfTwo p
      | _ => false
    | _ => false

private meta def fitsHypotheses : MetaM (Array Hypothesis) := do
  (← getLCtx).foldlM (init := #[]) fun acc d => do
    if d.isImplementationDetail then return acc
    let type ← instantiateMVars d.type
    unless mentionsFits type do return acc
    unless ← isProp type do return acc
    return acc.push { userName := d.userName, type := ← unfoldFits type, value := d.toExpr }

private meta def natDivArgs? (t : Expr) : Option (Expr × Expr) :=
  match_expr t with
  | HDiv.hDiv α β _ _ a b => if α.isConstOf ``Nat && β.isConstOf ``Nat then some (a, b) else none
  | Nat.div a b => some (a, b)
  | _ => none

private meta def natModArgs? (t : Expr) : Option (Expr × Expr) :=
  match_expr t with
  | HMod.hMod α β _ _ a b => if α.isConstOf ``Nat && β.isConstOf ``Nat then some (a, b) else none
  | Nat.mod a b => some (a, b)
  | _ => none

private meta def natAndArgs? (t : Expr) : Option (Expr × Expr) :=
  match_expr t with
  | HAnd.hAnd α β _ _ a b => if α.isConstOf ``Nat && β.isConstOf ``Nat then some (a, b) else none
  | Nat.land a b => some (a, b)
  | _ => none

private meta def natOrArgs? (t : Expr) : Option (Expr × Expr) :=
  match_expr t with
  | HOr.hOr α β _ _ a b => if α.isConstOf ``Nat && β.isConstOf ``Nat then some (a, b) else none
  | Nat.lor a b => some (a, b)
  | _ => none

private meta def natXorArgs? (t : Expr) : Option (Expr × Expr) :=
  match_expr t with
  | HXor.hXor α β _ _ a b => if α.isConstOf ``Nat && β.isConstOf ``Nat then some (a, b) else none
  | Nat.xor a b => some (a, b)
  | _ => none

private meta def natShiftRightArgs? (t : Expr) : Option (Expr × Expr) :=
  match_expr t with
  | HShiftRight.hShiftRight α β _ _ a b =>
    if α.isConstOf ``Nat && β.isConstOf ``Nat then some (a, b) else none
  | Nat.shiftRight a b => some (a, b)
  | _ => none

private meta def natShiftLeftArgs? (t : Expr) : Option (Expr × Expr) :=
  match_expr t with
  | HShiftLeft.hShiftLeft α β _ _ a b =>
    if α.isConstOf ``Nat && β.isConstOf ``Nat then some (a, b) else none
  | Nat.shiftLeft a b => some (a, b)
  | _ => none

private meta def natMulArgs? (t : Expr) : Option (Expr × Expr) :=
  match_expr t with
  | HMul.hMul α β _ _ a b =>
    if α.isConstOf ``Nat && β.isConstOf ``Nat then some (a, b) else none
  | Nat.mul a b => some (a, b)
  | _ => none

private meta def natLit? (e : Expr) : Option Nat :=
  match e.nat? with
  | some n => some n
  | none =>
    match e.rawNatLit? with
    | some n => some n
    | none =>
      match_expr e with
      | OfNat.ofNat α n _ => if α.isConstOf ``Nat then n.rawNatLit? else none
      | _ => none

private meta def natAdd2 (a b : Expr) : MetaM Expr := mkAppM ``HAdd.hAdd #[a, b]
private meta def natPow2 (k : Expr) : MetaM Expr := mkAppM ``HPow.hPow #[mkNatLit 2, k]
private meta def natLt (a b : Expr) : MetaM Expr := mkAppM ``LT.lt #[a, b]

private meta def mkIntPowBridge? (t k : Expr) : MetaM (Option Hypothesis) := do
  try
    let natPow ← natPow2 k
    let lhs ← mkAppOptM ``Nat.cast #[some (mkConst ``Int), none, some natPow]
    let type ← mkAppM ``Eq #[lhs, t]
    let raw := mkApp2 (mkConst ``Int.natCast_pow) (mkNatLit 2) k
    unless ← isDefEq type (← inferType raw) do return none
    let value ← mkExpectedTypeHint raw type
    return some { userName := `this, type, value }
  catch _ => return none

private meta def mkTwoPowGapLe (d : Nat) (k₁ k₂ hle : Expr) : MetaM Expr := do
  if d == 0 then
    mkAppOptM ``Nat.pow_le_pow_right
      #[some (mkNatLit 2), some (mkConst ``Nat.two_pos), some k₁, some k₂, some hle]
  else
    let dk₁ ← natAdd2 (mkNatLit d) k₁
    let hpow ← mkAppOptM ``Nat.pow_le_pow_right
      #[some (mkNatLit 2), some (mkConst ``Nat.two_pos), some dk₁, some k₂, some hle]
    let heq ← mkAppM ``Eq.symm #[mkApp3 (mkConst ``Nat.pow_add) (mkNatLit 2) (mkNatLit d) k₁]
    let lhs ← mkAppM ``HMul.hMul #[mkNatLit (Nat.pow 2 d), ← natPow2 k₁]
    let ty ← mkAppM ``LE.le #[lhs, ← natPow2 k₂]
    let prf ← mkAppM ``Nat.le_trans #[← mkAppM ``Nat.le_of_eq #[heq], hpow]
    mkExpectedTypeHint prf ty

private meta def mkShiftLeftLtTwoPow (a s i w ha hle : Expr) : MetaM Expr := do
  let h1 := mkApp2 (mkConst ``Nat.shiftLeft_eq) a s
  let h2 ← mkAppM ``Nat.mul_lt_mul_of_pos_right #[ha, mkApp (mkConst ``Nat.two_pow_pos) s]
  let h3 ← mkAppM ``Nat.lt_of_le_of_lt #[← mkAppM ``Nat.le_of_eq #[h1], h2]
  let h4 ← mkAppM ``Eq.symm #[mkApp3 (mkConst ``Nat.pow_add) (mkNatLit 2) i s]
  let h5 ← mkAppM ``Nat.lt_of_lt_of_le #[h3, ← mkAppM ``Nat.le_of_eq #[h4]]
  let isSum ← natAdd2 i s
  let h6 ← mkAppOptM ``Nat.pow_le_pow_right
    #[some (mkNatLit 2), some (mkConst ``Nat.two_pos), some isSum, some w, some hle]
  mkAppM ``Nat.lt_of_lt_of_le #[h5, h6]

private meta def mkMulLtTwoPow (i j w ha hb hle : Expr) : MetaM Expr := do
  let h1 ← mkAppM ``Nat.mul_lt_mul_of_lt_of_lt #[ha, hb]
  let h2 ← mkAppM ``Eq.symm #[mkApp3 (mkConst ``Nat.pow_add) (mkNatLit 2) i j]
  let h3 ← mkAppM ``Nat.lt_of_lt_of_le #[h1, ← mkAppM ``Nat.le_of_eq #[h2]]
  let ijSum ← natAdd2 i j
  let h4 ← mkAppOptM ``Nat.pow_le_pow_right
    #[some (mkNatLit 2), some (mkConst ``Nat.two_pos), some ijSum, some w, some hle]
  mkAppM ``Nat.lt_of_lt_of_le #[h3, h4]

private meta def powerFacts (es : Array Expr) : MetaM (Array Hypothesis) := do
  let powers ← IO.mkRef (#[] : Array Expr)
  let intPowers ← IO.mkRef (#[] : Array (Expr × Expr))
  for e in es do
    forEachExpr e fun t => do
      if t.hasLooseBVars then return
      if isPowerOfTwo t && !(← powers.get).contains t then powers.modify (·.push t)
      if let some k := intPowerExp? t then
        if !(← intPowers.get).any (·.1 == t) then intPowers.modify (·.push (t, k))
  let mut facts : Array Hypothesis := #[]
  for (t, k) in ← intPowers.get do
    let np ← natPow2 k
    if !(← powers.get).contains np then powers.modify (·.push np)
    if let some h ← mkIntPowBridge? t k then facts := facts.push h
  for t in ← powers.get do
    let_expr HPow.hPow _ _ _ _ _ k := t | continue
    let type ← mkAppM ``LT.lt #[mkNatLit 0, t]
    let value := mkApp (mkConst ``Nat.two_pow_pos) k
    if ← isDefEq type (← inferType value) then
      facts := facts.push { userName := `this, type, value }
  return facts

private meta structure FactPool where
  facts : Array Hypothesis := #[]
  seen : Std.HashSet Expr := {}

private meta def pushFact (pool : IO.Ref FactPool) (value : Expr) (type? : Option Expr := none) :
    MetaM Unit := do
  let type ← match type? with
    | some ty => pure ty
    | none => inferType value
  if type.hasLooseBVars || type.hasExprMVar then return
  if (← pool.get).seen.contains type then return
  pool.modify fun s =>
    { facts := s.facts.push { userName := `this, type, value }, seen := s.seen.insert type }

private meta def exprSmall (e : Expr) (limit : Nat := 96) : Bool :=
  go e limit |>.isSome
where
  go : Expr → Nat → Option Nat
  | _, 0 => none
  | .app f a, n + 1 => match go f n with | some r => go a r | none => none
  | .lam _ _ b _, n + 1 => go b n
  | .forallE _ t b _, n + 1 => match go t n with | some r => go b r | none => none
  | .letE _ _ v b _, n + 1 => match go v n with | some r => go b r | none => none
  | .mdata _ b, n + 1 => go b n
  | .proj _ _ s, n + 1 => go s n
  | _, n + 1 => some n

private meta partial def isSimpleArithProp (type : Expr) : Bool :=
  match_expr type with
  | Eq α _ _ => α.isConstOf ``Nat || α.isConstOf ``Int || α.isAppOfArity ``Fin 1
  | Ne α _ _ => α.isConstOf ``Nat || α.isConstOf ``Int || α.isAppOfArity ``Fin 1
  | LE.le α _ _ _ => α.isConstOf ``Nat || α.isConstOf ``Int
  | LT.lt α _ _ _ => α.isConstOf ``Nat || α.isConstOf ``Int
  | GE.ge α _ _ _ => α.isConstOf ``Nat || α.isConstOf ``Int
  | GT.gt α _ _ _ => α.isConstOf ``Nat || α.isConstOf ``Int
  | Dvd.dvd α _ _ _ => α.isConstOf ``Nat || α.isConstOf ``Int
  | Not p => isSimpleArithProp p
  | And p q => isSimpleArithProp p || isSimpleArithProp q
  | Or p q => isSimpleArithProp p || isSimpleArithProp q
  | _ => mentionsFits type

private meta def hasPowTwo (e : Expr) : Bool :=
  (e.find? fun t => isPowerOfTwo t || isIntPowerOfTwo t).isSome

private meta def microMaxHeartbeats : Nat := 2000
private meta def stage2QueryBudget : Nat := 30000

private meta def underBudget (startHb : Nat) : CoreM Bool := do
  return (← IO.getNumHeartbeats) - startHb ≤ stage2QueryBudget * 1000

private meta def tryOmegaQuick (startHb : Nat) (proofs : List Expr) (prop : Expr) :
    MetaM (Option Expr) := do
  if prop.hasLooseBVars || prop.hasExprMVar then return none
  unless ← underBudget startHb do return none
  proveOmega? microMaxHeartbeats proofs prop

private meta def findExactProof? (extra : Array Hypothesis) (prop : Expr) : MetaM (Option Expr) := do
  let p := prop.cleanupAnnotations
  for h in extra do
    if h.type.cleanupAnnotations == p then
      return some (← mkExpectedTypeHint h.value h.type)
  (← getLCtx).findDeclRevM? fun d => do
    if d.isImplementationDetail then return none
    let eq := (← instantiateMVars d.type).cleanupAnnotations == p
    return if eq then some d.toExpr else none

private meta def proveNatLe? (startHb : Nat) (proofs : List Expr) (a b : Expr) :
    MetaM (Option Expr) := do
  if a == b then
    return some (mkApp (mkConst ``Nat.le_refl) a)
  if let (some na, some nb) := (natLit? a, natLit? b) then
    if na ≤ nb then
      return some (← mkDecideProof (← mkAppM ``LE.le #[a, b]))
    else
      return none
  tryOmegaQuick startHb proofs (← mkAppM ``LE.le #[a, b])

private meta def maxPowExps : Nat := 10
private meta def maxDominanceFacts : Nat := 96

private meta partial def targetPowExp? (target : Expr) : Option (Bool × Expr) :=
  match_expr target with
  | LT.lt _ _ _ rhs =>
    if isPowerOfTwo rhs then
      let_expr HPow.hPow _ _ _ _ _ w := rhs | none
      some (false, w)
    else if let some w := intPowerExp? rhs then
      some (true, w)
    else none
  | And p _ => targetPowExp? p
  | _ => none

private meta def dominanceFacts (baseHyps : Array Hypothesis) (target : Expr) :
    MetaM (Array Hypothesis) := do
  let startHb ← IO.getNumHeartbeats
  let pool ← IO.mkRef ({} : FactPool)
  let baseProofs ← baseHyps.mapM fun h => mkExpectedTypeHint h.value h.type
  let mut roots : Array Expr := #[target]
  let mut linProofs : Array Expr := baseProofs
  let mut expProofs : Array Expr := #[]
  for h in baseHyps do
    roots := roots.push h.type
    if !hasPowTwo h.type && exprSmall h.type 128 then
      expProofs := expProofs.push (← mkExpectedTypeHint h.value h.type)
    else if h.type.isAppOfArity ``And 2 then
      let p := h.type.getArg! 0
      if !hasPowTwo p && exprSmall p 128 then
        try
          let hprf ← mkExpectedTypeHint h.value h.type
          expProofs := expProofs.push (← mkAppM ``And.left #[hprf])
        catch _ => pure ()
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if let some v := d.value? then
      let v ← instantiateMVars v
      if (target.find? (· == d.toExpr)).isSome && exprSmall v 128 then
        roots := roots.push v
    if ← isProp ty then
      if isSimpleArithProp ty && exprSmall ty 128 then
        roots := roots.push ty
        linProofs := linProofs.push d.toExpr
        if !hasPowTwo ty then
          expProofs := expProofs.push d.toExpr
  let natExps ← IO.mkRef (#[] : Array Expr)
  let modDivisors ← IO.mkRef (#[] : Array (Expr × Expr))
  let pushExp (k : Expr) : MetaM Unit := do
    if k.hasLooseBVars || k.hasExprMVar then return
    let cur ← natExps.get
    if cur.size < maxPowExps && !cur.contains k then
      natExps.modify (·.push k)
  let rec visit (t : Expr) (visited : IO.Ref (Std.HashSet Expr)) : MetaM Unit := do
    if t.hasLooseBVars then return
    if (← visited.get).contains t then return
    visited.modify (·.insert t)
    match t with
    | .app fn arg => visit fn visited; visit arg visited
    | .mdata _ b => visit b visited
    | .proj _ _ s => visit s visited
    | .letE _ _ v b _ => visit v visited; visit b visited
    | _ => pure ()
    if (← pool.get).facts.size ≥ maxDominanceFacts then return
    if isPowerOfTwo t then
      let_expr HPow.hPow _ _ _ _ _ k := t | pure ()
      pushExp k
    if let some k := intPowerExp? t then
      pushExp k
      if let some h ← mkIntPowBridge? t k then
        pushFact pool h.value (some h.type)
    if let some (a, b) := natDivArgs? t then
      try pushFact pool (← mkAppM ``Nat.div_le_self #[a, b]) catch _ => pure ()
    if let some (a, b) := natModArgs? t then
      try pushFact pool (← mkAppM ``Nat.mod_le #[a, b]) catch _ => pure ()
      if isPowerOfTwo b then
        try
          let_expr HPow.hPow _ _ _ _ _ k := b | pure ()
          pushFact pool (← mkAppM ``Nat.mod_lt #[a, mkApp (mkConst ``Nat.two_pow_pos) k])
        catch _ => pure ()
      else
        modDivisors.modify (·.push (a, b))
    if let some (a, b) := natAndArgs? t then
      try
        pushFact pool (← mkAppOptM ``Nat.and_le_left #[some a, some b])
        pushFact pool (← mkAppOptM ``Nat.and_le_right #[some a, some b])
      catch _ => pure ()
    if let some (a, k) := natShiftRightArgs? t then
      try pushFact pool (← mkAppM ``Nat.shiftRight_le #[a, k]) catch _ => pure ()
    if t.isAppOfArity ``Fin.val 2 then
      let n := t.getArg! 0
      let i := t.getArg! 1
      try
        pushFact pool (mkApp2 (mkConst ``Fin.isLt) n i)
        if isPowerOfTwo n then
          let_expr HPow.hPow _ _ _ _ _ k := n | pure ()
          pushExp k
      catch _ => pure ()
    else if let .proj ``Fin 0 i := t then
      try
        let ity ← whnfR (← inferType i)
        match_expr ity with
        | Fin n =>
          pushFact pool (mkApp2 (mkConst ``Fin.isLt) n i)
          if isPowerOfTwo n then
            let_expr HPow.hPow _ _ _ _ _ k := n | pure ()
            pushExp k
        | _ => pure ()
      catch _ => pure ()
  let visited ← IO.mkRef ({} : Std.HashSet Expr)
  for r in roots do
    visit r visited
  let exps ← natExps.get
  for k in exps do
    try
      pushFact pool (mkApp (mkConst ``Nat.two_pow_pos) k)
      pushFact pool (← mkAppOptM ``Nat.lt_two_pow_self #[some k])
    catch _ => pure ()
  let expList := expProofs.toList
  let poolToList : MetaM (List Expr) := do
    let cur := (← pool.get).facts
    let ps ← cur.mapM fun h => mkExpectedTypeHint h.value h.type
    return (linProofs ++ ps).toList
  for (a, b) in ← modDivisors.get do
    if (← pool.get).facts.size ≥ maxDominanceFacts then break
    let posProp ← natLt (mkNatLit 0) b
    if let some c := natLit? b then
      if c > 0 then
        try pushFact pool (← mkAppM ``Nat.mod_lt #[a, ← mkDecideProof posProp]) catch _ => pure ()
    else
      let hpos? ← match ← findExactProof? (← pool.get).facts posProp with
        | some p => pure (some p)
        | none => tryOmegaQuick startHb expList posProp
      if let some hpos := hpos? then
        try pushFact pool (← mkAppM ``Nat.mod_lt #[a, hpos]) catch _ => pure ()
  match_expr target with
  | LT.lt α _ lhs rhs =>
    if α.isConstOf ``Nat && isPowerOfTwo rhs then
      let_expr HPow.hPow _ _ _ _ _ w := rhs | pure ()
      if let some c := natLit? lhs then
        if c > 0 then
          let m := c.log2 + 1
          if m ≤ 64 then
            let mExpr := mkNatLit m
            if let some hle ← proveNatLe? startHb expList mExpr w then
              try pushFact pool (← mkTwoPowGapLe 0 mExpr w hle) catch _ => pure ()
  | _ => pure ()
  for i in [:exps.size] do
    for j in [:exps.size] do
      if i == j then continue
      if (← pool.get).facts.size ≥ maxDominanceFacts then break
      unless ← underBudget startHb do break
      let k₁ := exps[i]!
      let k₂ := exps[j]!
      if let some hle0 ← proveNatLe? startHb expList k₁ k₂ then
        let (d, hle) ← do
          if let some hle2 ← proveNatLe? startHb expList (← natAdd2 (mkNatLit 2) k₁) k₂ then
            if let some hle3 ← proveNatLe? startHb expList (← natAdd2 (mkNatLit 3) k₁) k₂ then
              pure (3, hle3)
            else
              pure (2, hle2)
          else if let some hle1 ← proveNatLe? startHb expList (← natAdd2 (mkNatLit 1) k₁) k₂ then
            pure (1, hle1)
          else
            pure (0, hle0)
        try pushFact pool (← mkTwoPowGapLe d k₁ k₂ hle) catch _ => pure ()
  let targetXorOr ← IO.mkRef (#[] : Array (Bool × Expr × Expr))
  let seenBW ← IO.mkRef ({} : Std.HashSet Expr)
  let shiftLeftTerms ← IO.mkRef (#[] : Array (Expr × Expr))
  let mulTerms ← IO.mkRef (#[] : Array (Expr × Expr))
  let rec visitTarget (t : Expr) (seen : IO.Ref (Std.HashSet Expr)) : MetaM Unit := do
    if t.hasLooseBVars then return
    if (← seen.get).contains t then return
    seen.modify (·.insert t)
    match t with
    | .app fn arg => visitTarget fn seen; visitTarget arg seen
    | .mdata _ b => visitTarget b seen
    | .proj _ _ s => visitTarget s seen
    | .letE _ _ v b _ => visitTarget v seen; visitTarget b seen
    | _ => pure ()
    if let some (a, b) := natXorArgs? t then
      if !(← seenBW.get).contains t && (← targetXorOr.get).size < 16 then
        seenBW.modify (·.insert t)
        targetXorOr.modify (·.push (true, a, b))
    if let some (a, b) := natOrArgs? t then
      if !(← seenBW.get).contains t && (← targetXorOr.get).size < 16 then
        seenBW.modify (·.insert t)
        targetXorOr.modify (·.push (false, a, b))
    if let some (a, s) := natShiftLeftArgs? t then
      if (← shiftLeftTerms.get).size < 6 then shiftLeftTerms.modify (·.push (a, s))
    if let some (a, b) := natMulArgs? t then
      if (natLit? a).isNone && (natLit? b).isNone && (← mulTerms.get).size < 6 then
        mulTerms.modify (·.push (a, b))
  let targetSeen ← IO.mkRef ({} : Std.HashSet Expr)
  visitTarget target targetSeen
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if let some v := d.value? then
      let v ← instantiateMVars v
      if (target.find? (· == d.toExpr)).isSome && exprSmall v 64 then
        visitTarget v targetSeen
  let targetWs := match targetPowExp? target with
    | some (false, w) => #[w]
    | _ => exps
  unless (← shiftLeftTerms.get).isEmpty || exps.isEmpty do
    for (a, s) in ← shiftLeftTerms.get do
      if (← pool.get).facts.size ≥ maxDominanceFacts then break
      unless ← underBudget startHb do break
      let curFacts := (← pool.get).facts
      let curProofs ← poolToList
      for w in targetWs do
        let mut found := false
        for i in exps do
          if found then break
          let some hle ← proveNatLe? startHb expList (← natAdd2 i s) w | continue
          let pa ← natLt a (← natPow2 i)
          let ha? ← match ← findExactProof? curFacts pa with
            | some h => pure (some h)
            | none => tryOmegaQuick startHb curProofs pa
          let some ha := ha? | continue
          try
            pushFact pool (← mkShiftLeftLtTwoPow a s i w ha hle)
            found := true
          catch _ => pure ()
  unless (← mulTerms.get).isEmpty || exps.isEmpty do
    for (a, b) in ← mulTerms.get do
      if (← pool.get).facts.size ≥ maxDominanceFacts then break
      unless ← underBudget startHb do break
      let curFacts := (← pool.get).facts
      let curProofs ← poolToList
      let mut goodA : Array (Expr × Expr) := #[]
      let mut goodB : Array (Expr × Expr) := #[]
      for i in exps do
        let pow ← natPow2 i
        let pa ← natLt a pow
        if let some ha ← (match ← findExactProof? curFacts pa with
            | some h => pure (some h)
            | none => tryOmegaQuick startHb curProofs pa) then
          goodA := goodA.push (i, ha)
        let pb ← natLt b pow
        if let some hb ← (match ← findExactProof? curFacts pb with
            | some h => pure (some h)
            | none => tryOmegaQuick startHb curProofs pb) then
          goodB := goodB.push (i, hb)
      for w in targetWs do
        let mut found := false
        for (i, ha) in goodA do
          if found then break
          for (j, hb) in goodB do
            if found then break
            let some hle ← proveNatLe? startHb expList (← natAdd2 i j) w | continue
            try
              pushFact pool (← mkMulLtTwoPow i j w ha hb hle)
              found := true
            catch _ => pure ()
  let bwTerms ← targetXorOr.get
  unless bwTerms.isEmpty || exps.isEmpty do
    for (isXor, a, b) in bwTerms do
      if (← pool.get).facts.size ≥ maxDominanceFacts then break
      unless ← underBudget startHb do break
      let curFacts := (← pool.get).facts
      let curProofs ← poolToList
      let mut done := false
      for k in exps do
        if done then break
        let pow ← natPow2 k
        let some ha ← findExactProof? curFacts (← natLt a pow) | continue
        let some hb ← findExactProof? curFacts (← natLt b pow) | continue
        try
          let lem := if isXor then ``Nat.xor_lt_two_pow else ``Nat.or_lt_two_pow
          pushFact pool (← mkAppOptM lem #[some a, some b, some k, some ha, some hb])
          done := true
        catch _ => pure ()
      unless done do
        for k in exps do
          if done then break
          unless ← underBudget startHb do break
          let pow ← natPow2 k
          let pa ← natLt a pow
          let ha? ← match ← findExactProof? curFacts pa with
            | some h => pure (some h)
            | none => tryOmegaQuick startHb curProofs pa
          let some ha := ha? | continue
          let pb ← natLt b pow
          let hb? ← match ← findExactProof? curFacts pb with
            | some h => pure (some h)
            | none => tryOmegaQuick startHb curProofs pb
          let some hb := hb? | continue
          try
            let lem := if isXor then ``Nat.xor_lt_two_pow else ``Nat.or_lt_two_pow
            pushFact pool (← mkAppOptM lem #[some a, some b, some k, some ha, some hb])
            done := true
          catch _ => pure ()
  return (← pool.get).facts

private meta def quickTargetFacts (target : Expr) : MetaM (Array Expr) := do
  let acc ← IO.mkRef (#[] : Array Expr)
  let_expr MainSecurity.Fits w v := target | return #[]
  forEachExpr v fun t => do
    if t.hasLooseBVars then return
    if let some (a, b) := natDivArgs? t then
      try acc.modify (·.push (← mkAppM ``Nat.div_le_self #[a, b])) catch _ => pure ()
    if let some (a, b) := natModArgs? t then
      try acc.modify (·.push (← mkAppM ``Nat.mod_le #[a, b])) catch _ => pure ()
      if isPowerOfTwo b then
        try
          let_expr HPow.hPow _ _ _ _ _ k := b | pure ()
          acc.modify (·.push (← mkAppM ``Nat.mod_lt #[a, mkApp (mkConst ``Nat.two_pow_pos) k]))
        catch _ => pure ()
      else if let some c := natLit? b then
        if c > 0 then
          try
            let posProp ← natLt (mkNatLit 0) b
            acc.modify (·.push (← mkAppM ``Nat.mod_lt #[a, ← mkDecideProof posProp]))
          catch _ => pure ()
    if let some (a, b) := natAndArgs? t then
      try
        acc.modify (·.push (← mkAppOptM ``Nat.and_le_left #[some a, some b]))
        acc.modify (·.push (← mkAppOptM ``Nat.and_le_right #[some a, some b]))
      catch _ => pure ()
    if let some (a, k) := natShiftRightArgs? t then
      try acc.modify (·.push (← mkAppM ``Nat.shiftRight_le #[a, k])) catch _ => pure ()
  if v == w then
    try acc.modify (·.push (← mkAppOptM ``Nat.lt_two_pow_self #[some w])) catch _ => pure ()
  acc.get

private meta def maxFacts : Nat := 16
private meta def maxHeartbeats : Nat := 200

/-- A proof of the word-size bound `target` by `omega` from the hypotheses that mention `Fits`
and target-only dominance facts, or `none`. -/
meta def prove? (target : Expr) : MetaM (Option Expr) := do
  let target ← instantiateMVars target
  unless isWordBound target.cleanupAnnotations do return none
  let target' := target.cleanupAnnotations
  let exact? ← (← getLCtx).findDeclRevM? fun d => do
    if d.isImplementationDetail then return none
    let eq := (← instantiateMVars d.type).cleanupAnnotations == target'
    return if eq then some d.toExpr else none
  if exact?.isSome then return exact?
  let count ← (← getLCtx).foldlM (init := 0) fun n d =>
    return if !d.isImplementationDetail && mentionsFits d.type then n + 1 else n
  let extra ← quickTargetFacts target'
  if (count == 0 && extra.isEmpty) || count > maxFacts then return none
  let facts ← fitsHypotheses
  let unfolded ← unfoldFits target
  let proofs ← facts.mapM fun h => mkExpectedTypeHint h.value h.type
  let some prf ← proveOmega? maxHeartbeats (proofs ++ extra).toList unfolded | return none
  return some (← mkExpectedTypeHint prf target)

private meta def reduceFitsStep : Simp.Simproc := fun e => do
  unless e.isAppOfArity ``MainSecurity.Fits 2 do return .continue
  let some h ← prove? e | return .continue
  return .done { expr := mkConst ``True, proof? := some (← mkEqTrue h) }

private meta def runFits (extraTerms : Array Term) : TacticM Unit := focus <| withMainContext do
  let g ← getMainGoal
  let target ← instantiateMVars (← g.getType)
  unless isWordBound target.cleanupAnnotations do
    throwError "fits: the goal is not a word-size bound `Fits w v` or `v < 2 ^ w`; use \
      `omega` for other arithmetic.{indentExpr target}"
  let mut baseFacts ← fitsHypotheses
  let found := baseFacts.size
  for t in extraTerms do
    let e ← elabTerm t none
    let type ← unfoldFits (← instantiateMVars (← inferType e))
    baseFacts := baseFacts.push { userName := `this, type, value := e }
  let targetUnfolded ← unfoldFits target
  let s1 ← saveState
  let fastFacts := baseFacts ++ (← powerFacts (baseFacts.map (·.type) |>.push targetUnfolded))
  let g1 ← g.replaceTargetDefEq targetUnfolded
  let (_, g1) ← g1.assertHypotheses fastFacts
  replaceMainGoal [g1]
  try
    evalTactic (← `(tactic| omega))
    return
  catch _ =>
    s1.restore
  let domFacts ← dominanceFacts baseFacts targetUnfolded
  let allFacts := baseFacts ++ domFacts
  let g2 ← g.replaceTargetDefEq targetUnfolded
  let (_, g2) ← g2.assertHypotheses allFacts
  replaceMainGoal [g2]
  try
    evalTactic (← `(tactic| omega))
  catch ex =>
    let foundMsg := if found == 0 then m!"There is no hypothesis `Fits w v` in context."
      else m!"Hypotheses that mention `Fits`: {found}."
    throwError "fits: `omega` could not prove the bound. {foundMsg} Products are atoms, so give \
      bounds on them with `fits [h]`.\n{g2}\n{ex.toMessageData}"

/-- `fits` proves a word-size bound `MainSecurity.Fits w v` or `v < 2 ^ w` by unfolding `Fits` in
the goal and all hypotheses mentioning it, running `omega`, and injecting targeted dominance facts
(`div`, `mod`, `&&&`, `>>>`, `^^^`, `|||`, `<<<`, `*`, `2 ^ k` monotonicity, `Fin.isLt`) when
needed. Optional `[h₁, h₂]` supplies extra facts unfolded like the goal. -/
syntax (name := fits) "fits" (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| fits) => runFits #[]
  | `(tactic| fits [$terms,*]) => runFits terms.getElems

/-- `simp` procedure that rewrites a provable `MainSecurity.Fits w v` to `True`. -/
simproc_decl reduceFits (MainSecurity.Fits _ _) := reduceFitsStep

end Computational.Proofs.Tactics.Fits
