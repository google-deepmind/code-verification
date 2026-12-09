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
# Strided Product, Division, and Power-of-Two Arithmetic (`stride_omega`)

Adapted from `cslib-frontier` (`CslibFrontier.Tactic.StrideOmega`). Augments `omega` and
`@[wram_arith]` unfolding with bounded nonlinear preprocessing drawn strictly from syntactic atoms
present in the goal and arithmetic hypotheses:

* 2D / strided bounds `a * s + s ≤ b * s` and `a * s ≤ b * s` across a shared factor `s`;
* three-way strided trichotomy for injectivity / distinctness `a * s + r ≠ b * s + r'`;
* variable-divisor `div`/`mod` identities and Euclidean `(q * s + r) / s = q` / `% s = r`;
* monotone powers of two `2 ^ e` and same-exponent powers `b ^ k`.

## Main definitions

* `stride_omega`, `stride_omega [h₁, h₂]`: close a `Nat`/`Int` arithmetic goal with bounded
  strided-product, `div`/`mod`, and `2 ^ k` preprocessing.
* `prove?`: silent heartbeat-bounded `MetaM` entry point used by `update_simp`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Tactics.StrideOmega

/-- Step bound `a * s + s ≤ b * s` from `a < b`. -/
protected theorem mul_add_le_of_lt {a b s : Nat} (h : a < b) : a * s + s ≤ b * s := by
  have h1 := Nat.mul_le_mul_right s h
  rwa [Nat.succ_mul] at h1

/-- Three-way step comparison for right-aligned products `a * s` and `b * s`. -/
protected theorem mul_trichotomy (a b s : Nat) :
    (a < b ∧ a * s + s ≤ b * s) ∨ (a = b ∧ a * s = b * s) ∨ (b < a ∧ b * s + s ≤ a * s) := by
  rcases Nat.lt_trichotomy a b with h | rfl | h
  · exact Or.inl ⟨h, StrideOmega.mul_add_le_of_lt h⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨h, StrideOmega.mul_add_le_of_lt h⟩)

/-- Tight doubling bound `2 * 2 ^ e₁ ≤ 2 ^ e₂` from `e₁ < e₂`. -/
protected theorem two_mul_pow_le_of_lt {e₁ e₂ : Nat} (h : e₁ < e₂) : 2 * 2 ^ e₁ ≤ 2 ^ e₂ := by
  have h1 : 2 ^ (e₁ + 1) ≤ 2 ^ e₂ := Nat.pow_le_pow_right (by decide) h
  rwa [Nat.pow_succ, Nat.mul_comm] at h1

/-- Three-way order comparison for `2 ^ e₁` and `2 ^ e₂`. -/
protected theorem two_pow_trichotomy (e₁ e₂ : Nat) :
    (e₁ < e₂ ∧ 2 * 2 ^ e₁ ≤ 2 ^ e₂) ∨ (e₁ = e₂ ∧ 2 ^ e₁ = 2 ^ e₂) ∨
      (e₂ < e₁ ∧ 2 * 2 ^ e₂ ≤ 2 ^ e₁) := by
  rcases Nat.lt_trichotomy e₁ e₂ with h | rfl | h
  · exact Or.inl ⟨h, StrideOmega.two_mul_pow_le_of_lt h⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨h, StrideOmega.two_mul_pow_le_of_lt h⟩)

open Lean Meta Elab Tactic
open Computational.Proofs.Tactics.WramOmegaDefs (Kind wramArithExt isPowerOfTwo)

private meta def maxPerFactor : Nat := 8
private meta def maxFactors : Nat := 12
private meta def maxPow2 : Nat := 24
private meta def maxPowOther : Nat := 10
private meta def maxDivMod : Nat := 16
private meta def maxProbes : Nat := 32
private meta def maxTrichotomies : Nat := 4
private meta def probeMaxHeartbeats : Nat := 2_500_000

private meta def isNumberType (α : Expr) : Bool :=
  α.isConstOf ``Nat || α.isConstOf ``Int || α.isAppOfArity ``Fin 1

private meta partial def isArithmetic (tagged : NameMap Kind) (type : Expr) : Bool :=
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

private meta def readByOmega (tagged : NameMap Kind) (type : Expr) : MetaM Bool := do
  if isArithmetic tagged type then return true
  let .const name _ := type.getAppFn | return false
  unless ← isReducible name do return false
  return isArithmetic tagged (← whnfR type)

private meta partial def unfoldReducibleHead (e : Expr) : MetaM Expr := do
  let .const name us := e.getAppFn | return e
  unless ← isReducible name do return e
  let info ← getConstInfo name
  unless info.hasValue && info.levelParams.length == us.length do return e
  unfoldReducibleHead ((← instantiateValueLevelParams info us).betaRev e.getAppRevArgs)

private meta def reduceField? (t : Expr) : MetaM (Option Expr) := do
  let .const name _ := t.getAppFn | return none
  let some info ← getProjectionFnInfo? name | return none
  if info.fromClass then return none
  let args := t.getAppArgs
  let some struct := args[info.numParams]? | return none
  let some field ← projectCore? (← unfoldReducibleHead struct) info.i | return none
  return some (mkAppN field (args.extract (info.numParams + 1) args.size))

private meta def mentionsAny (defs : NameSet) (locals : FVarIdSet) (e : Expr) : Bool :=
  e.getUsedConstants.any defs.contains ||
    (!locals.isEmpty && e.hasAnyFVar locals.contains)

private meta def unfoldDefs (defs : NameSet) (locals : FVarIdSet) (e : Expr) :
    MetaM (Expr × Bool) := do
  let changed ← IO.mkRef false
  let e ← Core.transform e
    (post := fun t => do
      let some t' ← reduceField? t | return .continue
      changed.set true
      return .visit t')
    (pre := fun t => do
      match t.getAppFn with
      | .fvar fvarId =>
        if locals.contains fvarId then
          if let some value ← fvarId.getValue? then
            changed.set true
            return .visit ((← instantiateMVars value).betaRev t.getAppRevArgs)
        return .continue
      | .const name us =>
        unless defs.contains name do return .continue
        let info ← getConstInfo name
        unless info.hasValue && info.levelParams.length == us.length do return .continue
        changed.set true
        let value ← instantiateValueLevelParams info us
        return .visit (value.betaRev t.getAppRevArgs (useZeta := true))
      | _ => return .continue)
  if (e.find? (·.isLet)).isSome then
    changed.set true
    return (← zetaReduce e (zetaDelta := false), true)
  return (e, ← changed.get)

private meta def isNatLit (e : Expr) : Bool :=
  e.nat?.isSome

private meta def matchNatAdd? (e : Expr) : Option (Expr × Expr) :=
  match_expr e with
  | HAdd.hAdd α β γ _ a b =>
    if α.isConstOf ``Nat && β.isConstOf ``Nat && γ.isConstOf ``Nat then some (a, b) else none
  | Nat.add a b => some (a, b)
  | _ => none

private meta def matchNatMul? (e : Expr) : Option (Expr × Expr) :=
  match_expr e with
  | HMul.hMul α β γ _ a b =>
    if α.isConstOf ``Nat && β.isConstOf ``Nat && γ.isConstOf ``Nat then some (a, b) else none
  | Nat.mul a b => some (a, b)
  | _ => none

private meta def matchNatDiv? (e : Expr) : Option (Expr × Expr) :=
  match_expr e with
  | HDiv.hDiv α β γ _ a b =>
    if α.isConstOf ``Nat && β.isConstOf ``Nat && γ.isConstOf ``Nat then some (a, b) else none
  | Nat.div a b => some (a, b)
  | _ => none

private meta def matchNatMod? (e : Expr) : Option (Expr × Expr) :=
  match_expr e with
  | HMod.hMod α β γ _ a b =>
    if α.isConstOf ``Nat && β.isConstOf ``Nat && γ.isConstOf ``Nat then some (a, b) else none
  | Nat.mod a b => some (a, b)
  | _ => none

private meta def matchNatPow? (e : Expr) : Option (Expr × Expr) :=
  match_expr e with
  | HPow.hPow α β γ _ b k =>
    if α.isConstOf ``Nat && β.isConstOf ``Nat && γ.isConstOf ``Nat then some (b, k) else none
  | Nat.pow b k => some (b, k)
  | _ => none

private meta def matchFinVal? (e : Expr) : Option Expr :=
  match_expr e with
  | Fin.val _ x => some x
  | _ => none

private meta structure MulOcc where
  orig : Expr
  coeff : Expr
  onRight : Bool

private meta instance : Inhabited MulOcc :=
  ⟨{ orig := default, coeff := default, onRight := false }⟩

private meta structure Atoms where
  muls : Array (Expr × Expr × Expr) := #[]
  pow2s : Array Expr := #[]
  powOthers : Array (Expr × Expr) := #[]
  divs : Array (Expr × Expr) := #[]
  mods : Array (Expr × Expr) := #[]
  fins : Array Expr := #[]
  divCmps : Array (Expr × Expr × Expr) := #[]

private meta def pushUniq (arr : Array Expr) (x : Expr) : Array Expr :=
  if arr.contains x then arr else arr.push x

private meta def pushUniq2 (arr : Array (Expr × Expr)) (p : Expr × Expr) : Array (Expr × Expr) :=
  if arr.any (fun q => q.1 == p.1 && q.2 == p.2) then arr else arr.push p

private meta def pushUniq3 (arr : Array (Expr × Expr × Expr)) (p : Expr × Expr × Expr) :
    Array (Expr × Expr × Expr) :=
  if arr.any (fun q => q.1 == p.1 && q.2.1 == p.2.1 && q.2.2 == p.2.2) then arr else arr.push p

private meta def collectAtoms (es : Array Expr) : Atoms := Id.run do
  let mut st : Atoms := {}
  let mut seen : Std.HashSet Expr := {}
  let mut work : Array Expr := es.reverse
  while !work.isEmpty do
    let e := work.back!
    work := work.pop
    if e.hasLooseBVars || seen.contains e then continue
    seen := seen.insert e
    if let some (a, b) := matchNatMul? e then
      if !(isNatLit a && isNatLit b) then
        if st.muls.size < 40 then
          st := { st with muls := pushUniq3 st.muls (e, a, b) }
    else if isPowerOfTwo e then
      if st.pow2s.size < maxPow2 then
        let k := e.appArg!
        if !k.hasLooseBVars then
          st := { st with pow2s := pushUniq st.pow2s k }
    else if let some (b, k) := matchNatPow? e then
      if b.nat? != some 2 && !isNatLit b && st.powOthers.size < maxPowOther then
        st := { st with powOthers := pushUniq2 st.powOthers (b, k) }
    else if let some (a, s) := matchNatDiv? e then
      if !isNatLit s && st.divs.size < maxDivMod then
        st := { st with divs := pushUniq2 st.divs (a, s) }
    else if let some (a, s) := matchNatMod? e then
      if !isNatLit s && st.mods.size < maxDivMod then
        st := { st with mods := pushUniq2 st.mods (a, s) }
    else if let some x := matchFinVal? e then
      if !x.hasLooseBVars && st.fins.size < 32 then
        st := { st with fins := pushUniq st.fins x }
    if e.isAppOfArity ``LT.lt 4 then
      let args := e.getAppArgs
      if args[0]!.isConstOf ``Nat then
        if let some (a, s) := matchNatDiv? args[2]! then
          if !isNatLit s && st.divCmps.size < maxDivMod then
            st := { st with divCmps := pushUniq3 st.divCmps (a, s, args[3]!) }
        if let some (a, s) := matchNatDiv? args[3]! then
          if !isNatLit s && st.divCmps.size < maxDivMod then
            st := { st with divCmps := pushUniq3 st.divCmps (a, s, args[2]!) }
    else if e.isAppOfArity ``LE.le 4 then
      let args := e.getAppArgs
      if args[0]!.isConstOf ``Nat then
        if let some (a, s) := matchNatDiv? args[3]! then
          if !isNatLit s && st.divCmps.size < maxDivMod then
            st := { st with divCmps := pushUniq3 st.divCmps (a, s, args[2]!) }
    match e with
    | .app f a =>
      if !a.hasLooseBVars then work := work.push a
      if !f.hasLooseBVars then work := work.push f
    | .lam _ _ b _ =>
      if !b.hasLooseBVars then work := work.push b
    | .forallE _ d b _ =>
      if !d.hasLooseBVars then work := work.push d
      if !b.hasLooseBVars then work := work.push b
    | .letE _ _ v b _ =>
      if !v.hasLooseBVars then work := work.push v
      if !b.hasLooseBVars then work := work.push b
    | .mdata _ b =>
      if !b.hasLooseBVars then work := work.push b
    | .proj _ _ b =>
      if !b.hasLooseBVars then work := work.push b
    | _ => pure ()
  return st

private meta def mkNatLt (a b : Expr) : MetaM Expr :=
  mkAppM ``LT.lt #[a, b]

private meta def mkNatLe (a b : Expr) : MetaM Expr :=
  mkAppM ``LE.le #[a, b]

private meta def mkTwoPos : MetaM Expr := do
  mkDecideProof (← mkNatLt (mkNatLit 0) (mkNatLit 2))

private meta def mkMulCongrLeft (s h : Expr) : MetaM Expr := do
  let f ← withLocalDeclD `x (mkConst ``Nat) fun x => do
    mkLambdaFVars #[x] (← mkAppM ``HMul.hMul #[x, s])
  mkCongrArg f h

private meta def mkDivCongrLeft (s h : Expr) : MetaM Expr := do
  let f ← withLocalDeclD `x (mkConst ``Nat) fun x => do
    mkLambdaFVars #[x] (← mkAppM ``HDiv.hDiv #[x, s])
  mkCongrArg f h

private meta def mkModCongrLeft (s h : Expr) : MetaM Expr := do
  let f ← withLocalDeclD `x (mkConst ``Nat) fun x => do
    mkLambdaFVars #[x] (← mkAppM ``HMod.hMod #[x, s])
  mkCongrArg f h

private meta def omegaClose? (g : MVarId) (hyps : Array Expr) (heartbeatCap? : Option Nat := none) :
    MetaM (Option Exception) := do
  let saved ← saveState
  let run : MetaM (Option Exception) := do
    let some g ← g.falseOrByContra | return none
    g.withContext do
      let type ← g.getType
      let proof ← mkFreshExprSyntheticOpaqueMVar type
      let some neg := (← getLCtx).lastDecl | throwError "stride_omega: missing negated goal"
      let allHyps := (hyps.push neg.toExpr).toList
      Omega.omega allHyps proof.mvarId!
      g.assign (← mkAuxTheorem type (← instantiateMVars proof) (zetaDelta := true))
    return none
  tryCatchRuntimeEx
    (match heartbeatCap? with
     | some cap =>
       withCurrHeartbeats <|
         withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := cap }) run
     | none => run)
    (fun ex => do
      saved.restore
      return some ex)

private meta def probeLinear? (baseHyps : Array Expr) (prop : Expr)
    (probes : IO.Ref Nat) : MetaM (Option Expr) := do
  if (← probes.get) ≥ maxProbes then return none
  probes.modify (· + 1)
  let saved ← saveState
  let attempt : MetaM (Option Expr) := do
    let m ← mkFreshExprSyntheticOpaqueMVar prop
    let some g ← m.mvarId!.falseOrByContra | return some (← instantiateMVars m)
    g.withContext do
      let some neg := (← getLCtx).lastDecl | throwError "stride_omega: missing negated goal"
      let type ← g.getType
      let proof ← mkFreshExprSyntheticOpaqueMVar type
      Omega.omega (baseHyps.push neg.toExpr).toList proof.mvarId!
      g.assign (← instantiateMVars proof)
    return some (← instantiateMVars m)
  tryCatchRuntimeEx
    (withCurrHeartbeats <|
      withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := probeMaxHeartbeats })
        attempt)
    (fun _ => do
      saved.restore
      return none)

private meta def findDirect? (hypsWithType : Array (Expr × Expr)) (prop : Expr) : Option Expr :=
  (hypsWithType.find? fun (_, t) => t == prop).map (·.1)

private meta def probeLt? (baseHyps : Array Expr) (hypTypes : Array (Expr × Expr))
    (a b : Expr) (probes : IO.Ref Nat) : MetaM (Option Expr) := do
  if a == b then return none
  if let (some m, some n) := (a.nat?, b.nat?) then
    if m < n then
      return some (← mkDecideProof (← mkNatLt a b))
    else
      return none
  let p ← mkNatLt a b
  if let some h := findDirect? hypTypes p then return some h
  probeLinear? baseHyps p probes

private meta def probeLe? (baseHyps : Array Expr) (hypTypes : Array (Expr × Expr))
    (a b : Expr) (probes : IO.Ref Nat) : MetaM (Option Expr) := do
  if a == b then
    return some (← mkAppM ``Nat.le_refl #[a])
  if let (some m, some n) := (a.nat?, b.nat?) then
    if m ≤ n then
      return some (← mkDecideProof (← mkNatLe a b))
    else
      return none
  let p ← mkNatLe a b
  if let some h := findDirect? hypTypes p then return some h
  probeLinear? baseHyps p probes

private meta def probeEq? (baseHyps : Array Expr) (hypTypes : Array (Expr × Expr))
    (a b : Expr) (probes : IO.Ref Nat) : MetaM (Option Expr) := do
  if a == b then return some (← mkEqRefl a)
  if let (some m, some n) := (a.nat?, b.nat?) then
    if m == n then return some (← mkEqRefl a) else return none
  let p ← mkEq a b
  if let some h := findDirect? hypTypes p then return some h
  probeLinear? baseHyps p probes

private meta def tryMkProof (build : MetaM Expr) : MetaM (Option Expr) := do
  try
    return some (← build)
  catch _ =>
    return none

private meta def groupByFactor (muls : Array (Expr × Expr × Expr)) :
    Array (Expr × Array MulOcc) := Id.run do
  let mut groups : Array (Expr × Array MulOcc) := #[]
  let addOcc (gs : Array (Expr × Array MulOcc)) (factor : Expr) (occ : MulOcc) :
      Array (Expr × Array MulOcc) :=
    if isNatLit factor then gs
    else
      match gs.findIdx? (fun g => g.1 == factor) with
      | some idx =>
        let (f, occs) := gs[idx]!
        let already := occs.any (fun o => o.orig == occ.orig && o.onRight == occ.onRight)
        if occs.size ≥ maxPerFactor || already then
          gs
        else
          gs.set! idx (f, occs.push occ)
      | none =>
        if gs.size ≥ maxFactors then gs else gs.push (factor, #[occ])
  for (orig, a, b) in muls do
    groups := addOcc groups b { orig, coeff := a, onRight := true }
    if a != b then
      groups := addOcc groups a { orig, coeff := b, onRight := false }
  return groups

private meta def annotateTypes (hyps : Array Expr) : MetaM (Array (Expr × Expr)) :=
  hyps.mapM fun h => do return (h, ← instantiateMVars (← inferType h))

private meta def pushEuclideanDivMod (facts : Array Expr) (q s r hr : Expr)
    (mulOnRight sumLeft : Bool) : MetaM (Array Expr) := do
  let pushFact (fs : Array Expr) (p? : Option Expr) : Array Expr :=
    match p? with | some p => fs.push p | none => fs
  let mut fs := facts
  let hs ← mkAppOptM ``Nat.zero_lt_of_lt #[some r, some s, some hr]
  fs := pushFact fs (← tryMkProof (mkAppOptM ``Nat.div_eq_of_lt #[some r, some s, some hr]))
  fs := pushFact fs (← tryMkProof (mkAppOptM ``Nat.mod_eq_of_lt #[some r, some s, some hr]))
  match sumLeft, mulOnRight with
  | false, true =>
    fs := pushFact fs
      (← tryMkProof (mkAppOptM ``Nat.add_mul_div_right #[some r, some q, some s, some hs]))
    fs := pushFact fs (← tryMkProof (mkAppM ``Nat.add_mul_mod_self_right #[r, q, s]))
  | false, false =>
    fs := pushFact fs
      (← tryMkProof (mkAppOptM ``Nat.add_mul_div_left #[some r, some q, some s, some hs]))
    fs := pushFact fs (← tryMkProof (mkAppM ``Nat.add_mul_mod_self_left #[r, s, q]))
  | true, false =>
    fs := pushFact fs
      (← tryMkProof (mkAppOptM ``Nat.mul_add_div #[some s, some hs, some q, some r]))
    fs := pushFact fs (← tryMkProof (mkAppM ``Nat.mul_add_mod #[s, q, r]))
  | true, true =>
    let qMulS ← mkAppM ``HMul.hMul #[q, s]
    let hcomm ← mkAppM ``Nat.add_comm #[qMulS, r]
    fs := pushFact fs (← tryMkProof (mkDivCongrLeft s hcomm))
    fs := pushFact fs (← tryMkProof (mkModCongrLeft s hcomm))
    fs := pushFact fs
      (← tryMkProof (mkAppOptM ``Nat.add_mul_div_right #[some r, some q, some s, some hs]))
    fs := pushFact fs (← tryMkProof (mkAppM ``Nat.add_mul_mod_self_right #[r, q, s]))
  return fs

private meta def buildNonlinearFacts (atoms goalAtoms : Atoms) (seedHyps : Array Expr)
    (goalOnly : Bool := false) : MetaM (Array Expr × Array Expr) := do
  let divProbes ← IO.mkRef 0
  let mulProbes ← IO.mkRef 0
  let powProbesRef ← IO.mkRef 0
  let mut facts : Array Expr := #[]
  let mut mulBranch : Array Expr := #[]
  let mut powBranch : Array Expr := #[]
  let pushFact (fs : Array Expr) (p? : Option Expr) : Array Expr :=
    match p? with | some p => fs.push p | none => fs
  let inGoalMul (e : Expr) : Bool := goalAtoms.muls.any (fun p => p.1 == e)
  let inGoalPow2 (e : Expr) : Bool := goalAtoms.pow2s.contains e
  for x in atoms.fins do
    facts := pushFact facts (← tryMkProof (mkAppM ``Fin.isLt #[x]))
  for e in atoms.pow2s do
    facts := pushFact facts (← tryMkProof (pure (mkApp (mkConst ``Nat.two_pow_pos) e)))
    facts := pushFact facts (← tryMkProof (mkAppOptM ``Nat.lt_two_pow_self #[some e]))
  let initForPos := seedHyps ++ facts
  let initTypes ← annotateTypes initForPos
  let isDivisor (s : Expr) : Bool :=
    atoms.divs.any (·.2 == s) || atoms.mods.any (·.2 == s) || atoms.divCmps.any (·.2.1 == s)
  for (orig, l, r) in atoms.muls do
    if isDivisor l || isDivisor r then
      if let some hmulPos ← probeLt? initForPos initTypes (mkNatLit 0) orig divProbes then
        if isDivisor r then
          facts := pushFact facts
            (← tryMkProof (mkAppOptM ``Nat.pos_of_mul_pos_left #[some l, some r, some hmulPos]))
        if isDivisor l then
          facts := pushFact facts
            (← tryMkProof (mkAppOptM ``Nat.pos_of_mul_pos_right #[some l, some r, some hmulPos]))
  let baseForProbes := seedHyps ++ facts
  let baseTypes ← annotateTypes baseForProbes
  let mut seenDivMod : Array (Expr × Expr) := #[]
  for (a, s) in atoms.divs ++ atoms.mods do
    if seenDivMod.any (fun p => p.1 == a && p.2 == s) then continue
    seenDivMod := seenDivMod.push (a, s)
    facts := pushFact facts (← tryMkProof (mkAppM ``Nat.div_add_mod #[a, s]))
    facts := pushFact facts (← tryMkProof (mkAppM ``Nat.div_le_self #[a, s]))
    facts := pushFact facts (← tryMkProof (mkAppM ``Nat.mod_le #[a, s]))
    if let some hpos ← probeLt? baseForProbes baseTypes (mkNatLit 0) s divProbes then
      facts := pushFact facts (← tryMkProof (mkAppM ``Nat.mod_lt #[a, hpos]))
    if let some (l, r) := matchNatAdd? a then
      if let some (q, s') := matchNatMul? l then
        if s' == s then
          if let some hr ← probeLt? baseForProbes baseTypes r s divProbes then
            facts ← pushEuclideanDivMod facts q s r hr (mulOnRight := true) (sumLeft := true)
        else if q == s then
          if let some hr ← probeLt? baseForProbes baseTypes r s divProbes then
            facts ← pushEuclideanDivMod facts s' s r hr (mulOnRight := false) (sumLeft := true)
      if let some (q, s') := matchNatMul? r then
        if s' == s then
          if let some hl ← probeLt? baseForProbes baseTypes l s divProbes then
            facts ← pushEuclideanDivMod facts q s l hl (mulOnRight := true) (sumLeft := false)
        else if q == s then
          if let some hl ← probeLt? baseForProbes baseTypes l s divProbes then
            facts ← pushEuclideanDivMod facts s' s l hl (mulOnRight := false) (sumLeft := false)
  for i in [:atoms.divs.size] do
    let (a₁, s₁) := atoms.divs[i]!
    for j in [i + 1 : atoms.divs.size] do
      let (a₂, s₂) := atoms.divs[j]!
      if s₁ == s₂ then
        if let some h ← probeLe? baseForProbes baseTypes a₁ a₂ divProbes then
          facts := pushFact facts
            (← tryMkProof (mkAppOptM ``Nat.div_le_div_right #[some a₁, some a₂, some s₁, some h]))
        else if let some h ← probeLe? baseForProbes baseTypes a₂ a₁ divProbes then
          facts := pushFact facts
            (← tryMkProof (mkAppOptM ``Nat.div_le_div_right #[some a₂, some a₁, some s₁, some h]))
  for (a, s, m) in atoms.divCmps do
    if let some hpos ← probeLt? baseForProbes baseTypes (mkNatLit 0) s divProbes then
      facts := pushFact facts
        (← tryMkProof (mkAppOptM ``Nat.div_lt_iff_lt_mul #[some s, some a, some m, some hpos]))
      facts := pushFact facts
        (← tryMkProof (mkAppOptM ``Nat.le_div_iff_mul_le #[some s, some m, some a, some hpos]))
      let mSucc ← mkAppM ``HAdd.hAdd #[m, mkNatLit 1]
      facts := pushFact facts
        (← tryMkProof (mkAppOptM ``Nat.le_div_iff_mul_le #[some s, some mSucc, some a, some hpos]))
      facts := pushFact facts (← tryMkProof (mkAppM ``Nat.add_one_mul #[m, s]))
      facts := pushFact facts (← tryMkProof (mkAppM ``Nat.mul_comm #[m, s]))
  let singleProbes ← IO.mkRef 0
  for (orig, l, r) in atoms.muls do
    if !isNatLit r then
      if let some (x, y) := matchNatAdd? l then
        facts := pushFact facts (← tryMkProof (mkAppM ``Nat.add_mul #[x, y, r]))
    if !isNatLit l then
      if let some (x, y) := matchNatAdd? r then
        facts := pushFact facts (← tryMkProof (mkAppM ``Nat.mul_add #[l, x, y]))
    if inGoalMul orig && !isNatLit r && !isNatLit l then
      if let some hle1 ← probeLe? baseForProbes baseTypes l (mkNatLit 1) singleProbes then
        facts := pushFact facts (← tryMkProof (mkAppM ``Nat.mul_le_mul_right #[r, hle1]))
        facts := pushFact facts (← tryMkProof (mkAppM ``Nat.one_mul #[r]))
      if let some hpos ← probeLt? baseForProbes baseTypes (mkNatLit 0) l singleProbes then
        facts := pushFact facts (← tryMkProof (mkAppM ``Nat.le_mul_of_pos_left #[r, hpos]))
      if let some hle1 ← probeLe? baseForProbes baseTypes r (mkNatLit 1) singleProbes then
        facts := pushFact facts (← tryMkProof (mkAppM ``Nat.mul_le_mul_left #[l, hle1]))
        facts := pushFact facts (← tryMkProof (mkAppM ``Nat.mul_one #[l]))
      if let some hpos ← probeLt? baseForProbes baseTypes (mkNatLit 0) r singleProbes then
        facts := pushFact facts (← tryMkProof (mkAppM ``Nat.le_mul_of_pos_right #[l, hpos]))
  let groups := groupByFactor atoms.muls
  for (s, occs) in groups do
    for i in [:occs.size] do
      let o₁ := occs[i]!
      for j in [i + 1 : occs.size] do
        let o₂ := occs[j]!
        if o₁.orig == o₂.orig then continue
        if goalOnly && !(inGoalMul o₁.orig || inGoalMul o₂.orig) then continue
        let a := o₁.coeff
        let b := o₂.coeff
        if !o₁.onRight then
          facts := pushFact facts (← tryMkProof (mkAppM ``Nat.mul_comm #[s, a]))
        if !o₂.onRight then
          facts := pushFact facts (← tryMkProof (mkAppM ``Nat.mul_comm #[s, b]))
        if a == b then continue
        let mut ordered := false
        if let some h ← probeLt? baseForProbes baseTypes a b mulProbes then
          ordered := true
          facts := pushFact facts
            (← tryMkProof
              (mkAppOptM ``StrideOmega.mul_add_le_of_lt #[some a, some b, some s, some h]))
        else if let some h ← probeLt? baseForProbes baseTypes b a mulProbes then
          ordered := true
          facts := pushFact facts
            (← tryMkProof
              (mkAppOptM ``StrideOmega.mul_add_le_of_lt #[some b, some a, some s, some h]))
        else if let some h ← probeEq? baseForProbes baseTypes a b mulProbes then
          ordered := true
          facts := pushFact facts (← tryMkProof (mkMulCongrLeft s h))
        else if let some h ← probeLe? baseForProbes baseTypes a b mulProbes then
          ordered := true
          facts := pushFact facts (← tryMkProof (mkAppM ``Nat.mul_le_mul_right #[s, h]))
        else if let some h ← probeLe? baseForProbes baseTypes b a mulProbes then
          ordered := true
          facts := pushFact facts (← tryMkProof (mkAppM ``Nat.mul_le_mul_right #[s, h]))
        if !ordered && mulBranch.size < maxTrichotomies && !isNatLit a && !isNatLit b then
          mulBranch := pushFact mulBranch
            (← tryMkProof (mkAppM ``StrideOmega.mul_trichotomy #[a, b, s]))
  let powSeed := seedHyps ++ facts
  let powTypes ← annotateTypes powSeed
  let twoPos ← mkTwoPos
  for e in atoms.pow2s do
    if inGoalPow2 e || !goalOnly then
      if let some hpos ← probeLt? powSeed powTypes (mkNatLit 0) e powProbesRef then
        facts := pushFact facts
          (← tryMkProof (mkAppM ``Nat.pow_le_pow_right #[twoPos, hpos]))
        facts := pushFact facts (← tryMkProof (mkAppM ``Nat.pow_one #[mkNatLit 2]))
      if let some hle1 ← probeLe? powSeed powTypes e (mkNatLit 1) powProbesRef then
        facts := pushFact facts
          (← tryMkProof (mkAppM ``Nat.pow_le_pow_right #[twoPos, hle1]))
        facts := pushFact facts (← tryMkProof (mkAppM ``Nat.pow_one #[mkNatLit 2]))
  for i in [:atoms.pow2s.size] do
    let e₁ := atoms.pow2s[i]!
    for j in [i + 1 : atoms.pow2s.size] do
      let e₂ := atoms.pow2s[j]!
      if e₁ == e₂ then continue
      if goalOnly && !(inGoalPow2 e₁ || inGoalPow2 e₂) then continue
      if let some h ← probeLt? powSeed powTypes e₁ e₂ powProbesRef then
        facts := pushFact facts
          (← tryMkProof (mkAppM ``StrideOmega.two_mul_pow_le_of_lt #[h]))
      else if let some h ← probeLt? powSeed powTypes e₂ e₁ powProbesRef then
        facts := pushFact facts
          (← tryMkProof (mkAppM ``StrideOmega.two_mul_pow_le_of_lt #[h]))
      else if let some h ← probeLe? powSeed powTypes e₁ e₂ powProbesRef then
        facts := pushFact facts
          (← tryMkProof (mkAppM ``Nat.pow_le_pow_right #[twoPos, h]))
      else if let some h ← probeLe? powSeed powTypes e₂ e₁ powProbesRef then
        facts := pushFact facts
          (← tryMkProof (mkAppM ``Nat.pow_le_pow_right #[twoPos, h]))
      else if !goalOnly && powBranch.size < 2 then
        powBranch := pushFact powBranch
          (← tryMkProof (mkAppM ``StrideOmega.two_pow_trichotomy #[e₁, e₂]))
  for i in [:atoms.powOthers.size] do
    let (b₁, k₁) := atoms.powOthers[i]!
    for j in [i + 1 : atoms.powOthers.size] do
      let (b₂, k₂) := atoms.powOthers[j]!
      if k₁ == k₂ && b₁ != b₂ then
        if let some h ← probeLe? powSeed powTypes b₁ b₂ powProbesRef then
          facts := pushFact facts
            (← tryMkProof (mkAppM ``Nat.pow_le_pow_left #[h, k₁]))
        else if let some h ← probeLe? powSeed powTypes b₂ b₁ powProbesRef then
          facts := pushFact facts
            (← tryMkProof (mkAppM ``Nat.pow_le_pow_left #[h, k₁]))
  return (facts, mulBranch ++ powBranch)

private meta def collectContextArith (tagged : NameMap Kind) (defs : NameSet)
    (unfoldLocals : Bool) : MetaM (Array Expr × Array Expr × Bool) := do
  let mut locals : FVarIdSet := {}
  if unfoldLocals then
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      if d.value?.isSome then locals := locals.insert d.fvarId
  let mut hyps : Array Expr := #[]
  let mut types : Array Expr := #[]
  let mut anyUnfolded := false
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let type ← instantiateMVars d.type
    unless ← readByOmega tagged type do continue
    if mentionsAny defs locals type then
      let (uType, ch) ← unfoldDefs defs locals type
      if ch then anyUnfolded := true
      hyps := hyps.push (← mkExpectedTypeHint d.toExpr uType)
      types := types.push uType
    else
      hyps := hyps.push d.toExpr
      types := types.push type
  return (hyps, types, anyUnfolded)

/-- Core solver: attempt to close `g` using `stride_omega`. -/
meta def runOnGoal (g : MVarId) (extraTerms : Array Expr := #[]) (extraDefs : NameSet := {})
    (heartbeatCap? : Option Nat := none) (allowBroad : Bool := true) :
    MetaM (Option Exception) := g.withContext do
  let tagged := wramArithExt.getState (← getEnv)
  let mut defs : NameSet := extraDefs
  for (n, _) in tagged do
    defs := defs.insert n
  let origTarget ← instantiateMVars (← g.getType)
  let mut rawArithHyps : Array Expr := #[]
  let mut rawTypes : Array Expr := #[origTarget]
  for h in extraTerms do
    let t ← instantiateMVars (← inferType h)
    rawArithHyps := rawArithHyps.push h
    rawTypes := rawTypes.push t
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if ← readByOmega tagged t then
      rawArithHyps := rawArithHyps.push d.toExpr
      rawTypes := rawTypes.push t
  let tryTarget (tgt : Expr) (hyps : Array Expr) : MetaM (Option Exception) := do
    let saved ← saveState
    let m ← mkFreshExprSyntheticOpaqueMVar tgt
    match ← omegaClose? m.mvarId! hyps heartbeatCap? with
    | none =>
      g.assign (← mkExpectedTypeHint (← instantiateMVars m) origTarget)
      return none
    | some ex =>
      saved.restore
      return some ex
  if (← tryTarget origTarget rawArithHyps).isNone then
    return none
  let mut allLocals : FVarIdSet := {}
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if d.value?.isSome then allLocals := allLocals.insert d.fvarId
  let (uTarget, tCh) ← unfoldDefs defs allLocals origTarget
  let mut uHints : Array Expr := #[]
  let mut uHintTypes : Array Expr := #[]
  for h in extraTerms do
    let t ← instantiateMVars (← inferType h)
    let (ut, _) ← unfoldDefs defs allLocals t
    uHints := uHints.push (← mkExpectedTypeHint h ut)
    uHintTypes := uHintTypes.push ut
  let (uCtxHyps, uCtxTypes, hCh) ← collectContextArith tagged defs (unfoldLocals := true)
  let hasUnfolded := tCh || hCh || !extraDefs.isEmpty
  let uHyps := uHints ++ uCtxHyps
  let uTypes := #[uTarget] ++ uHintTypes ++ uCtxTypes
  let uAtoms := collectAtoms uTypes
  if hasUnfolded then
    let mut basicFacts : Array Expr := #[]
    for e in uAtoms.pow2s do
      basicFacts := basicFacts.push (mkApp (mkConst ``Nat.two_pow_pos) e)
    if (← tryTarget uTarget (uHyps ++ basicFacts)).isNone then
      return none
  let tgt := if hasUnfolded then uTarget else origTarget
  let goalAtoms := collectAtoms (#[tgt] ++ uHintTypes)
  let (fastFacts, fastBr) ← buildNonlinearFacts uAtoms goalAtoms uHyps (goalOnly := true)
  if !fastFacts.isEmpty then
    if (← tryTarget tgt (uHyps ++ fastFacts)).isNone then
      return none
  if !fastBr.isEmpty then
    if (← tryTarget tgt (uHyps ++ fastFacts ++ fastBr)).isNone then
      return none
  if allowBroad || uAtoms.muls.size ≤ 16 then
    let (nlFacts, brFacts) ← buildNonlinearFacts uAtoms goalAtoms uHyps (goalOnly := false)
    if !nlFacts.isEmpty then
      if (← tryTarget tgt (uHyps ++ nlFacts)).isNone then
        return none
    if !brFacts.isEmpty then
      if (← tryTarget tgt (uHyps ++ nlFacts ++ brFacts)).isNone then
        return none
  if hasUnfolded && (allowBroad || rawTypes.size ≤ 20) then
    let rAtoms := collectAtoms rawTypes
    let rGoalAtoms := collectAtoms #[origTarget]
    let (rNl, rBr) ← buildNonlinearFacts rAtoms rGoalAtoms rawArithHyps (goalOnly := false)
    if !rNl.isEmpty then
      if (← tryTarget origTarget (rawArithHyps ++ rNl)).isNone then
        return none
    if !rBr.isEmpty then
      if (← tryTarget origTarget (rawArithHyps ++ rNl ++ rBr)).isNone then
        return none
  let some ex ← tryTarget (if hasUnfolded then uTarget else origTarget) uHyps | return none
  return some ex

/-- Silent `MetaM` prover for arithmetic goals, used by `update_simp`. -/
meta def prove? (target : Expr) (extraDefs : NameSet := {})
    (extraHyps : Array Expr := #[]) (heartbeatCap : Nat := 15_000_000) :
    MetaM (Option Expr) := do
  let target ← instantiateMVars target
  let saved ← saveState
  let attempt : MetaM (Option Expr) := do
    let m ← mkFreshExprSyntheticOpaqueMVar target
    match ← runOnGoal m.mvarId! extraHyps extraDefs
        (some heartbeatCap) (allowBroad := false) with
    | none => return some (← instantiateMVars m)
    | some _ =>
      saved.restore
      return none
  tryCatchRuntimeEx attempt fun _ => do
    saved.restore
    return none

/-- Prove an arithmetic goal by linear arithmetic augmented with bounded nonlinear preprocessing:
unfolds `@[wram_arith]` definitions and local bindings, derives monotone strided-product bounds
and trichotomies, variable-divisor `div`/`mod` identities, and monotone `2 ^ e` / `a ^ k` bounds. -/
syntax (name := strideOmega) "stride_omega" (" [" term,* "]")? : tactic

@[inherit_doc strideOmega]
elab_rules : tactic
  | `(tactic| stride_omega $[[$args,*]]?) => do
    let terms ← ((args.map (·.getElems)).getD #[]).mapM fun t =>
      withMainContext <| elabTerm t none
    liftMetaFinishingTactic fun g => do
      match ← runOnGoal g terms with
      | none => return
      | some ex =>
        throwError "stride_omega: could not close goal with `omega` after strided-product, \
          `div`/`mod`, and `2 ^ k` preprocessing.\n{ex.toMessageData}"

end Computational.Proofs.Tactics.StrideOmega
