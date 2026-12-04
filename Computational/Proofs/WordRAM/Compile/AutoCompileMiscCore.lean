/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import Computational.Proofs.WordRAM.Compile.Prims  -- proof-setup: allow-public-import

/-!
# Low-level Word-RAM proof automation (`AutoCompileMiscCore`)

Untrusted proof helpers and proof-producing tactics (`std3` axioms only) sitting directly above
`Prims`, reusable across `ExprCompile`, `Comp*`, `Canon*`, `CompileCodec*`, `Query*`, `Macro*`,
`UnifSamp*`, and `Inline*`:

* **`blk_get`**: automatically slices `BlockAt p o (a₁ ++ a₂ ++ ... ++ aₙ)` (arbitrarily nested
  `++` / `::` trees) to close any `BlockAt p o' sub` or `p[o']? = some ins` goal, using local
  length hypotheses + optional extra length lemmas and `omega`.
* **`exec_simp`**: straight-line symbolic execution simplifier for `SafeAll` / `execs`.
* **`det_ite_omega`**: discharges `if a = b then _ else _` guards decidable by `omega`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.AutoCompileMiscCore

open _root_.MainSecurity (RAMProgram RAMInstr RAMBinOp RAMData)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockAt.left BlockAt.right BlockAt.singleton)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll execs_cons execs_nil
  exec_queries execs_queries)

/-- Rewrite the offset of a `BlockAt` proof along an equality. -/
theorem blk_cast {r : Nat} {p : RAMProgram r} {o1 o2 : Nat} {b : List (RAMInstr r)}
    (h : BlockAt p o1 b) (heq : o1 = o2) : BlockAt p o2 b :=
  heq ▸ h

/-- Slice the right half of `BlockAt p o (a ++ b)` with explicit length `k`. -/
theorem blk_r {r : Nat} {p : RAMProgram r} {o : Nat} (k : Nat) {a b : List (RAMInstr r)}
    (h : BlockAt p o (a ++ b)) (hk : a.length = k) : BlockAt p (o + k) b :=
  (congrArg (fun n => BlockAt p (o + n) b) hk).mp h.right

/-- Head instruction of a `cons` block. -/
theorem blk_cons_head {r : Nat} {p : RAMProgram r} {o : Nat} {x : RAMInstr r}
    {xs : List (RAMInstr r)} (h : BlockAt p o (x :: xs)) : p[o]? = some x := by
  simpa using h 0 (Nat.zero_lt_succ _)

/-- Tail block of a `cons` block. -/
theorem blk_cons_tail {r : Nat} {p : RAMProgram r} {o : Nat} {x : RAMInstr r}
    {xs : List (RAMInstr r)} (h : BlockAt p o (x :: xs)) : BlockAt p (o + 1) xs := fun k hk => by
  simpa [Nat.add_assoc, Nat.add_comm 1 k] using h (k + 1) (Nat.succ_lt_succ hk)

/-- Rewrite the index of a `p[o1]? = some x` proof along an equality. -/
theorem getElem_cast {r : Nat} {p : RAMProgram r} {o1 o2 : Nat} {x : RAMInstr r}
    (h : p[o1]? = some x) (heq : o1 = o2) : p[o2]? = some x :=
  heq ▸ h

/-- Rewrite both index and instruction of `p[o1]? = some x1`. -/
theorem getElem_cast2 {r : Nat} {p : RAMProgram r} {o1 o2 : Nat} {x1 x2 : RAMInstr r}
    (h : p[o1]? = some x1) (ho : o1 = o2) (hx : x1 = x2) : p[o2]? = some x2 :=
  ho ▸ hx ▸ h

section Tactics

open Lean Meta Elab Tactic

/-- Run `omega` to prove a `Prop` goal `ty`. -/
meta def proveByOmega? (ty : Expr) : TermElabM (Option Expr) := do
  let mvar ← mkFreshExprMVar ty
  try
    let stx ← `(tactic| omega)
    let rem ← Elab.Tactic.run mvar.mvarId! (Elab.Tactic.evalTactic stx)
    if rem.isEmpty then return some (← instantiateMVars mvar)
    return none
  catch _ => return none

/-- Prove `o1 = o2` using `rfl` or `simp only [List.length_*, local length hyps, extras]; omega`. -/
meta def proveOffsetEq (o1 o2 : Expr) (extras : Array Syntax) : TacticM Expr := do
  if ← isDefEq o1 o2 then
    return ← mkEqRefl o1
  let eqTy ← mkEq o1 o2
  let mvar ← mkFreshExprMVar eqTy
  -- Collect local length-equality hypotheses (`∀ ..., (...).length = ...` or `(...).length = ...`)
  let mut simpTerms : Array (TSyntax `Lean.Parser.Tactic.simpLemma) := #[
    ← `(Lean.Parser.Tactic.simpLemma| List.length_append),
    ← `(Lean.Parser.Tactic.simpLemma| List.length_cons),
    ← `(Lean.Parser.Tactic.simpLemma| List.length_nil)
  ]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let ty ← instantiateMVars decl.type
    let body := ty.getForallBody
    if body.isAppOfArity ``Eq 3 then
      let lhs := body.appFn!.appArg!
      if lhs.isAppOfArity ``List.length 2 then
        let id ← Term.exprToSyntax decl.toExpr
        simpTerms := simpTerms.push (← `(Lean.Parser.Tactic.simpLemma| $id:term))
  for ex in extras do
    let t : Term := ⟨ex⟩
    simpTerms := simpTerms.push (← `(Lean.Parser.Tactic.simpLemma| $t:term))
  let stx ← `(tactic| ((try simp only [$simpTerms,*]); first | done | omega))
  let rem ← Elab.Tactic.run mvar.mvarId! (Elab.Tactic.evalTactic stx)
  if rem.isEmpty then
    return ← instantiateMVars mvar
  throwError "blk_get: could not prove offset equality `{o1} = {o2}`"

/-- Match a single instruction `hd` against `tgt`, allowing arithmetic equality on branch/jump targets. -/
meta def matchSingleInstr (hd tgt : Expr) : MetaM (Option (Option (Expr × Expr × Expr))) := do
  if ← withTransparency .reducible (isDefEq hd tgt) then
    return some none
  if (hd.isAppOfArity ``RAMInstr.branch 3 && tgt.isAppOfArity ``RAMInstr.branch 3) ||
     (hd.isAppOfArity ``RAMInstr.jump 2 && tgt.isAppOfArity ``RAMInstr.jump 2) then
    if ← withTransparency .reducible (isDefEq hd.appFn! tgt.appFn!) then
      return some (some (hd.appFn!, hd.appArg!, tgt.appArg!))
  return none

/-- Search `pf : BlockAt p oCur prog` for ALL sub-blocks matching `tgt` (when `isSingle = false`)
    or single instruction `tgt` (when `isSingle = true`). Returns all
    `(proof, offset, alreadySingle, insEq?)` so duplicate sub-blocks backtrack cleanly on offset. -/
meta partial def searchBlockAtAll (pf oCur prog tgt : Expr) (isSingle : Bool) :
    MetaM (Array (Expr × Expr × Bool × Option (Expr × Expr × Expr))) := do
  let prog := (← instantiateMVars prog).headBeta
  let mut out : Array (Expr × Expr × Bool × Option (Expr × Expr × Expr)) := #[]
  if !isSingle then
    if ← withTransparency .reducible (isDefEq prog tgt) then
      out := out.push (pf, oCur, false, none)
  else
    if prog.isAppOfArity ``List.cons 3 then
      let hd := prog.appFn!.appArg!
      let tl := prog.appArg!
      if tl.isAppOfArity ``List.nil 1 then
        if let some eq? ← matchSingleInstr hd tgt then
          out := out.push (pf, oCur, false, eq?)
  if prog.isAppOfArity ``HAppend.hAppend 6 || prog.isAppOfArity ``List.append 3 then
    let a := prog.appFn!.appArg!
    let b := prog.appArg!
    let pfL ← mkAppM ``BlockAt.left #[pf]
    out := out ++ (← searchBlockAtAll pfL oCur a tgt isSingle)
    let pfR ← mkAppM ``BlockAt.right #[pf]
    let lenA ← mkAppM ``List.length #[a]
    let oNext ← mkAppM ``HAdd.hAdd #[oCur, lenA]
    out := out ++ (← searchBlockAtAll pfR oNext b tgt isSingle)
  else if prog.isAppOfArity ``List.cons 3 then
    let hd := prog.appFn!.appArg!
    let tl := prog.appArg!
    if isSingle then
      if let some eq? ← matchSingleInstr hd tgt then
        let pfH ← mkAppM ``blk_cons_head #[pf]
        out := out.push (pfH, oCur, true, eq?)
    let pfT ← mkAppM ``blk_cons_tail #[pf]
    let oNext ← mkAppM ``HAdd.hAdd #[oCur, mkNatLit 1]
    out := out ++ (← searchBlockAtAll pfT oNext tl tgt isSingle)
  return out

/-- Parse goal as either `(false, p, o', tgt)` for `BlockAt p o' tgt` or
    `(true, p, o', ins)` for `p[o']? = some ins`. -/
meta def parseBlkGoal (ty : Expr) : MetaM (Option (Bool × Expr × Expr × Expr)) := do
  let ty ← instantiateMVars ty
  if ty.isAppOfArity ``BlockAt 4 then
    let args := ty.getAppArgs
    return some (false, args[1]!, args[2]!, args[3]!)
  if ty.isAppOfArity ``Eq 3 then
    let lhs := ty.appFn!.appArg!
    let rhs := ty.appArg!
    if rhs.isAppOfArity ``Option.some 2 && lhs.isAppOf ``GetElem?.getElem? then
      let args := lhs.getAppArgs
      if args.size ≥ 2 then
        return some (true, args[args.size - 2]!, args[args.size - 1]!, rhs.appArg!)
  return none

meta def runBlkGet (hOpt : Option Ident) (extras : Array Syntax) : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let gty ← instantiateMVars (← g.getType)
  let some (isSingle, pGoal, oGoal, tgt) ← parseBlkGoal gty
    | throwError "blk_get: goal must be `BlockAt p o b` or `p[o]? = some i`, got {gty}"
  let mut cands : Array (Expr × Expr × Expr) := #[]
  match hOpt with
  | some hid =>
    let hExpr ← Elab.Term.elabTerm hid none
    let hty ← whnfR (← instantiateMVars (← inferType hExpr))
    unless hty.isAppOfArity ``BlockAt 4 do
      throwError "blk_get: `{hid}` is not a `BlockAt` hypothesis, got {hty}"
    let args := hty.getAppArgs
    cands := cands.push (hExpr, args[2]!, args[3]!)
  | none =>
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      let dty ← instantiateMVars decl.type
      if dty.isAppOfArity ``BlockAt 4 then
        let args := dty.getAppArgs
        if ← isDefEq args[1]! pGoal then
          cands := cands.push (decl.toExpr, args[2]!, args[3]!)
  let mut lastErr : Option Exception := none
  for (hExpr, oInit, progInit) in cands do
    let hits ← searchBlockAtAll hExpr oInit progInit tgt isSingle
    for (pf, oFound, alreadySingle, insEq?) in hits do
      let s ← (Meta.saveState : MetaM _)
      try
        let heq ← proveOffsetEq oFound oGoal extras
        let finalPf ←
          if isSingle then
            let rawPf ← if alreadySingle then pure pf else mkAppM ``BlockAt.singleton #[pf]
            match insEq? with
            | none => mkAppM ``getElem_cast #[rawPf, heq]
            | some (fn, t1, t2) =>
              let ht ← proveOffsetEq t1 t2 extras
              let hx ← mkCongrArg fn ht
              mkAppM ``getElem_cast2 #[rawPf, heq, hx]
          else
            mkAppM ``blk_cast #[pf, heq]
        g.assign finalPf
        return
      catch e =>
        lastErr := some e
        (s.restore : MetaM _)
  if let some e := lastErr then throw e
  throwError "blk_get: could not locate target sub-block `{tgt}` in any candidate `BlockAt`"

/-- `blk_get [h] ([lem1, lem2, ...])`: close `BlockAt p o' sub` or `p[o']? = some ins` from a
    `BlockAt p o prog` hypothesis by searching its `++`/`::` tree and proving offset equality. -/
syntax "blk_get" (ppSpace ident)? (" [" term,* "]")? : tactic
elab_rules : tactic
  | `(tactic| blk_get) => runBlkGet none #[]
  | `(tactic| blk_get $h:ident) => runBlkGet (some h) #[]
  | `(tactic| blk_get [ $xs,* ]) => runBlkGet none (xs.getElems.map (·.raw))
  | `(tactic| blk_get $h:ident [ $xs,* ]) => runBlkGet (some h) (xs.getElems.map (·.raw))

meta partial def findIteEqCond (skipped : Std.HashSet Expr) (e : Expr) : Option Expr :=
  if e.isAppOfArity ``ite 5 then
    let cond := e.appFn!.appFn!.appFn!.appArg!
    if cond.isAppOfArity ``Eq 3 && !cond.hasLooseBVars && !skipped.contains cond then
      some cond
    else
      (findIteEqCond skipped e.appFn!.appArg!).orElse fun _ => findIteEqCond skipped e.appArg!
  else match e with
    | .app f a => (findIteEqCond skipped f).orElse fun _ => findIteEqCond skipped a
    | .lam _ _ b _ => findIteEqCond skipped b
    | .forallE _ t b _ => (findIteEqCond skipped t).orElse fun _ => findIteEqCond skipped b
    | .letE _ _ v b _ => (findIteEqCond skipped v).orElse fun _ => findIteEqCond skipped b
    | .mdata _ b => findIteEqCond skipped b
    | _ => none

/-- `det_ite_omega`: repeatedly simplify every `if a = b then _ else _` in the target whose
    condition `a = b` or `a ≠ b` follows by `omega`. -/
elab "det_ite_omega" : tactic => withMainContext do
  let mut skipped : Std.HashSet Expr := {}
  for _ in [0:64] do
    let g ← getMainGoal
    let ty ← instantiateMVars (← g.getType)
    let some cond := findIteEqCond skipped ty | break
    let negCond ← mkAppM ``Not #[cond]
    if let some pf ← proveByOmega? negCond then
      let rwLem ← mkAppM ``if_neg #[pf]
      evalTactic (← `(tactic| simp only [$(← Term.exprToSyntax rwLem):term]))
    else if let some pf ← proveByOmega? cond then
      let rwLem ← mkAppM ``if_pos #[pf]
      evalTactic (← `(tactic| simp only [$(← Term.exprToSyntax rwLem):term]))
    else
      skipped := skipped.insert cond

/-- `exec_simp [xs,*]`: straight-line symbolic execution simplifier (requires only `Prims`). -/
syntax "exec_simp" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| exec_simp) =>
    `(tactic| simp +decide only [SafeAll, Safe, execs_cons, execs_nil, exec, RAMData.set,
      RAMBinOp.eval, Function.update_apply, ite_true, ite_false, exec_queries, execs_queries,
      true_and, and_true])
  | `(tactic| exec_simp [ $xs,* ]) =>
    `(tactic| simp +decide only [SafeAll, Safe, execs_cons, execs_nil, exec, RAMData.set,
      RAMBinOp.eval, Function.update_apply, ite_true, ite_false, exec_queries, execs_queries,
      true_and, and_true, $xs,*])

end Tactics

end Computational.Proofs.WordRAM.Compile.AutoCompileMiscCore
