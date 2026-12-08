/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public meta import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge0 -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge0 -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak0 -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep -- proof-setup: allow-public-import

/-!
# Fast `O(1)` Stack-Slot Arrangement & Canonicalization Tactics (`KyberSampleBridge`)

Provides deterministic `MetaM` stack-slot pull, grouping, `bupd`-uninitialization, and
loop-boundary canonicalization tactics (`pull_sp`, `pull_sp_group`, `pull_sp8_group`,
`pull_sp16_group`, `prep_sp16`, `prep_sp16_flat`) so `KyberSampleEncaps*` and `KyberSampleDecaps*`
never run `sep_perm` search over `140+` stack spill slots (`LibsignalBinary`).
-/

set_option autoImplicit false

public meta section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge

open Lean Elab Tactic Meta
open AtomSep (SepProp Reaches regsOwn ptsTo ptsToUninit)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak0 (
  evalGroundBvAny? evalGroundNatLit? rightAssocSep
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep (pullSpSized? ensureUninitAtHead)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge0 (
  reaches_rw_tail exit_seg_block exit_seg_block_back
)

/-- Extract `(onExit, pc, ctxExpr, regsAtom, rTail, post)` from `Reaches onExit pc (ctx ∗ (regsAtom ∗ rTail)) post`. -/
def parseReachesTailGoal (mvarId : MVarId) :
    MetaM (Expr × Expr × Expr × Expr × Expr × Expr) :=
  mvarId.withContext do
    let ty := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
    unless ty.isAppOfArity ``Reaches 4 do
      throwError "KyberSampleBridge: expected `Reaches` goal"
    let onExit := ty.getArg! 0
    let pc := ty.getArg! 1
    let pC := (ty.getArg! 2).cleanupAnnotations
    let post := ty.getArg! 3
    unless pC.isAppOfArity ``AtomSep.sepConj 2 do
      throwError "KyberSampleBridge: expected `ctx ∗ (regsOwn rb ∗ rTail)`"
    let ctxExpr := pC.getArg! 0
    let rest1 := (pC.getArg! 1).cleanupAnnotations
    unless rest1.isAppOfArity ``AtomSep.sepConj 2 do
      throwError "KyberSampleBridge: expected `ctx ∗ (regsOwn rb ∗ rTail)`"
    return (onExit, pc, ctxExpr, rest1.getArg! 0, rest1.getArg! 1, post)

/-- Match any `ptsTo` or `ptsToUninit` atom at `baseExpr` (`offNat = 0`) or `baseExpr + offNat#64`,
    returning `(normAtom, hEq : atom = normAtom)`. -/
def matchBaseOffAny? (baseExpr : Expr) (offNat : Nat) (atom : Expr) :
    MetaM (Option (Expr × Expr)) := do
  let hc := atom.cleanupAnnotations
  let baseC := baseExpr.cleanupAnnotations
  let matchAddr? (sa0 : Expr) : Option Expr := do
    let sa := sa0.cleanupAnnotations
    if offNat == 0 && sa == baseC then
      some baseExpr
    else if sa.isAppOfArity ``HAdd.hAdd 6 &&
            (sa.getArg! 4).cleanupAnnotations == baseC &&
            evalGroundBvAny? (sa.getArg! 5) == some (64, offNat) then
      some (mkApp2 sa.appFn!.appFn! baseExpr (AtomSep.SymExecImpl.mkBv64OfNat offNat))
    else
      none
  if hc.isAppOfArity ``AtomSep.ptsTo 3 then
    let some targetAddr := matchAddr? (hc.getArg! 0) | return none
    let dq := hc.getArg! 1
    let bs := hc.getArg! 2
    let normAtom := mkApp3 (mkConst ``AtomSep.ptsTo) targetAddr dq bs
    let hEq ← mkExpectedTypeHint (← mkEqRefl normAtom) (← mkEq atom normAtom)
    return some (normAtom, hEq)
  else if hc.isAppOfArity ``AtomSep.ptsToUninit 2 then
    let some targetAddr := matchAddr? (hc.getArg! 0) | return none
    let szRaw := hc.getArg! 1
    let szNorm ←
      if let some szNat := evalGroundNatLit? szRaw then
        mkAppOptM ``OfNat.ofNat #[mkConst ``Nat, mkNatLit szNat, none]
      else
        pure szRaw
    let normAtom := mkApp2 (mkConst ``AtomSep.ptsToUninit) targetAddr szNorm
    let hEq ← mkExpectedTypeHint (← mkEqRefl normAtom) (← mkEq atom normAtom)
    return some (normAtom, hEq)
  return none

/-- Pull a single spatial atom at `baseExpr [+ offNat#64]` to the head of `e`,
    returning `(normAtom, rAfter, hEq : e = normAtom ∗ rAfter)`. -/
partial def pullByBaseOff? (baseExpr : Expr) (offNat : Nat) (e : Expr) :
    MetaM (Option (Expr × Expr × Expr)) := do
  let ec := e.cleanupAnnotations
  if !ec.isAppOfArity ``AtomSep.sepConj 2 then
    let some (normAtom, hHead) ← matchBaseOffAny? baseExpr offNat e | return none
    let hEmp ← mkEqSymm (mkApp (mkConst ``AtomSep.sepConj_emp) normAtom)
    return some (normAtom, mkConst ``AtomSep.emp, ← mkEqTrans hHead hEmp)
  let head := ec.getArg! 0
  let rest := ec.getArg! 1
  if let some (normAtom, hHead) ← matchBaseOffAny? baseExpr offNat head then
    let fnLam := Expr.lam `x (mkConst ``SepProp)
      (mkApp2 (mkConst ``AtomSep.sepConj) (.bvar 0) rest) .default
    return some (normAtom, rest, ← mkCongrArg fnLam hHead)
  let some (normAtom, rAfter, hSub) ← pullByBaseOff? baseExpr offNat rest | return none
  let hCongr ← mkCongrArg (mkApp (mkConst ``AtomSep.sepConj) head) hSub
  let hSwap := mkApp3 (mkConst ``AtomSep.sepConj_left_comm) head normAtom rAfter
  return some (normAtom, mkApp2 (mkConst ``AtomSep.sepConj) head rAfter, ← mkEqTrans hCongr hSwap)

/-- Pull a list of offsets `[off_0, ..., off_{k-1}]` to the front of `e` as
    `a_0 ∗ (a_1 ∗ ... ∗ (a_{k-1} ∗ rAfter))`. -/
def pullChain (baseExpr : Expr) : List Nat → Expr → MetaM (Expr × Expr)
  | [], e => do return (e, ← mkEqRefl e)
  | off :: restOffs, e => do
    let some (atom0, rAfter0, hPull0) ← pullByBaseOff? baseExpr off e
      | throwError "KyberSampleBridge: failed to find spatial atom at offset {off} (`{fmtHex off}`)"
    let (restPulled, hRest) ← pullChain baseExpr restOffs rAfter0
    let hCongr ← mkCongrArg (mkApp (mkConst ``AtomSep.sepConj) atom0) hRest
    return (mkApp2 (mkConst ``AtomSep.sepConj) atom0 restPulled, ← mkEqTrans hPull0 hCongr)
where
  fmtHex (n : Nat) : String :=
    "0x" ++ String.ofList (Nat.toDigits 16 n)

/-- Reassociate the first `k` (`k ≥ 1`) atoms of `a_0 ∗ (a_1 ∗ ... ∗ (a_{k-1} ∗ rAfter))`
    into `(a_0 ∗ (a_1 ∗ ... ∗ a_{k-1})) ∗ rAfter`. -/
def groupPrefix : Nat → Expr → MetaM (Expr × Expr × Expr)
  | 0, e => do
    let hEmp ← mkEqSymm (mkApp (mkConst ``AtomSep.emp_sepConj) e)
    return (mkConst ``AtomSep.emp, e, hEmp)
  | 1, e => do
    let ec := e.cleanupAnnotations
    unless ec.isAppOfArity ``AtomSep.sepConj 2 do
      throwError "groupPrefix: expected sepConj"
    return (ec.getArg! 0, ec.getArg! 1, ← mkEqRefl e)
  | k + 2, e => do
    let ec := e.cleanupAnnotations
    unless ec.isAppOfArity ``AtomSep.sepConj 2 do
      throwError "groupPrefix: expected sepConj"
    let head := ec.getArg! 0
    let rest := ec.getArg! 1
    let (subGroup, rAfter, hSub) ← groupPrefix (k + 1) rest
    let hCongr ← mkCongrArg (mkApp (mkConst ``AtomSep.sepConj) head) hSub
    let hAssoc ← mkEqSymm (mkApp3 (mkConst ``AtomSep.sepConj_assoc) head subGroup rAfter)
    let grp := mkApp2 (mkConst ``AtomSep.sepConj) head subGroup
    return (grp, rAfter, ← mkEqTrans hCongr hAssoc)

/-- Rewrite `rTail` in `mvarId` using `hEq : rTail = rTail'` via `reaches_rw_tail`. -/
def applyTailEq (mvarId : MVarId) (onExit pc ctxExpr regsAtom rTail rTail' post hEq : Expr) :
    MetaM MVarId :=
  mvarId.withContext do
    let newPre := mkApp2 (mkConst ``AtomSep.sepConj) ctxExpr
      (mkApp2 (mkConst ``AtomSep.sepConj) regsAtom rTail')
    let nextMVar ← mkFreshExprSyntheticOpaqueMVar
      (mkApp4 (mkConst ``Reaches) onExit pc newPre post) (← mvarId.getTag)
    let prf := mkAppN (mkConst ``reaches_rw_tail)
      #[onExit, pc, ctxExpr, regsAtom, rTail, rTail', post, hEq, nextMVar]
    mvarId.assign prf
    return nextMVar.mvarId!

/-- Core implementation of `pull_sp` (ungrouped) and `pull_sp_group` (grouped). -/
def pullSpCore (mvarId : MVarId) (baseExpr : Expr) (offs : List Nat) (grouped : Bool) :
    MetaM MVarId :=
  mvarId.withContext do
    let (onExit, pc, ctxExpr, regsAtom, rTail, post) ← parseReachesTailGoal mvarId
    let (pulledE, hPull) ← pullChain baseExpr offs rTail
    if !grouped then
      applyTailEq mvarId onExit pc ctxExpr regsAtom rTail pulledE post hPull
    else
      let (grp, rAfter, hGrp) ← groupPrefix offs.length pulledE
      let finalE := mkApp2 (mkConst ``AtomSep.sepConj) grp rAfter
      let hTotal ← mkEqTrans hPull hGrp
      applyTailEq mvarId onExit pc ctxExpr regsAtom rTail finalE post hTotal

/-- Convert every 16-B slot in `uninitOffs` that is currently `ptsTo` into `ptsToUninit _ 16`
    via `bupd_uninit16_at_tail`, then pull `keepOffs ++ uninitOffs` (grouped or flat). -/
def prepSp16Core (mvarId0 : MVarId) (spExpr : Expr) (keepOffs uninitOffs : List Nat)
    (grouped : Bool) : MetaM MVarId := do
  let mut curGoal := mvarId0
  -- Find an HAdd template from any existing `sp + imm` atom if needed, or synthesize `sp + off#64`.
  let mkSpTarget (off : Nat) : MetaM Expr := curGoal.withContext do
    mkAppM ``HAdd.hAdd #[spExpr, AtomSep.SymExecImpl.mkBv64OfNat off]
  for off in uninitOffs do
    curGoal ← curGoal.withContext do
      let (onExit, pc, ctxExpr, regsAtom, rTail, post) ← parseReachesTailGoal curGoal
      let targetAddr ← mkSpTarget off
      let some (isU, _, valOld, _, rAfter, hPull) ←
          pullSpSized? 16 true spExpr targetAddr off rTail
        | throwError "prep_sp16: missing 16-B slot at sp + 0x{String.ofList (Nat.toDigits 16 off)}"
      if isU then
        return curGoal
      let (nextGoal, _, _) ←
        ensureUninitAtHead curGoal 16 onExit pc ctxExpr regsAtom rTail targetAddr rAfter
          false valOld hPull post
      return nextGoal
  pullSpCore curGoal spExpr (keepOffs ++ uninitOffs) grouped

/-- Convert every 8-B slot in `uninitOffs` that is currently `ptsTo` into `ptsToUninit _ 8`
    via `bupd_uninit8_at_tail`, then pull `uninitOffs` (grouped or flat). -/
def uninitSp8Core (mvarId0 : MVarId) (spExpr : Expr) (uninitOffs : List Nat)
    (grouped : Bool) : MetaM MVarId := do
  let mut curGoal := mvarId0
  let mkSpTarget (off : Nat) : MetaM Expr := curGoal.withContext do
    mkAppM ``HAdd.hAdd #[spExpr, AtomSep.SymExecImpl.mkBv64OfNat off]
  for off in uninitOffs do
    curGoal ← curGoal.withContext do
      let (onExit, pc, ctxExpr, regsAtom, rTail, post) ← parseReachesTailGoal curGoal
      let targetAddr ← mkSpTarget off
      let some (isU, _, valOld, _, rAfter, hPull) ←
          pullSpSized? 8 true spExpr targetAddr off rTail
        | throwError "uninit_sp8: missing 8-B slot at sp + 0x{String.ofList (Nat.toDigits 16 off)}"
      if isU then
        return curGoal
      let (nextGoal, _, _) ←
        ensureUninitAtHead curGoal 8 onExit pc ctxExpr regsAtom rTail targetAddr rAfter
          false valOld hPull post
      return nextGoal
  pullSpCore curGoal spExpr uninitOffs grouped

private def parseNatList (ts : Array (TSyntax `num)) : List Nat :=
  ts.toList.map (·.getNat)

elab "pull_sp " base:term:max ppSpace "[" offs:num,* "]" : tactic => withMainContext do
  let baseExpr ← elabTerm base none
  let g ← getMainGoal
  let g' ← pullSpCore g baseExpr (parseNatList offs.getElems) false
  replaceMainGoal [g']

elab "pull_sp_group " base:term:max ppSpace "[" offs:num,* "]" : tactic => withMainContext do
  let baseExpr ← elabTerm base none
  let g ← getMainGoal
  let g' ← pullSpCore g baseExpr (parseNatList offs.getElems) true
  replaceMainGoal [g']

elab "pull_sp8_group " base:term:max ppSpace colGt startOff:num ppSpace colGt cnt:num : tactic =>
  withMainContext do
    let baseExpr ← elabTerm base none
    let s := startOff.getNat
    let n := cnt.getNat
    let offs := (List.range n).map (fun i => s + 8 * i)
    let g ← getMainGoal
    let g' ← pullSpCore g baseExpr offs true
    replaceMainGoal [g']

elab "pull_sp16_group " base:term:max ppSpace colGt startOff:num ppSpace colGt cnt:num : tactic =>
  withMainContext do
    let baseExpr ← elabTerm base none
    let s := startOff.getNat
    let n := cnt.getNat
    let offs := (List.range n).map (fun i => s + 16 * i)
    let g ← getMainGoal
    let g' ← pullSpCore g baseExpr offs true
    replaceMainGoal [g']

elab "flat_sp" : tactic => withMainContext do
  let g ← getMainGoal
  let g' ← g.withContext do
    let (onExit, pc, ctxExpr, regsAtom, rTail, post) ← parseReachesTailGoal g
    let (rFlat, hEq) ← rightAssocSep rTail
    applyTailEq g onExit pc ctxExpr regsAtom rTail rFlat post hEq
  replaceMainGoal [g']

elab "prep_sp16 " sp:term:max ppSpace "[" keep:num,* "]" ppSpace "[" uninit:num,* "]" : tactic =>
  withMainContext do
    let spExpr ← elabTerm sp none
    let g ← getMainGoal
    let g' ← prepSp16Core g spExpr (parseNatList keep.getElems) (parseNatList uninit.getElems) true
    replaceMainGoal [g']

elab "prep_sp16_flat " sp:term:max ppSpace "[" keep:num,* "]" ppSpace "[" uninit:num,* "]" : tactic =>
  withMainContext do
    let spExpr ← elabTerm sp none
    let g ← getMainGoal
    let g' ← prepSp16Core g spExpr (parseNatList keep.getElems) (parseNatList uninit.getElems) false
    replaceMainGoal [g']

/-- Split the very last conjunct `last` (`ctx`) off a right-associated chain
    `a_0 ∗ (a_1 ∗ ... ∗ last)`, returning `(rInit, last, hEq : e = rInit ∗ last)`. -/
partial def splitLastSep (e : Expr) : MetaM (Expr × Expr × Expr) := do
  let ec := e.cleanupAnnotations
  unless ec.isAppOfArity ``AtomSep.sepConj 2 do
    let hEmp ← mkEqSymm (mkApp (mkConst ``AtomSep.emp_sepConj) e)
    return (mkConst ``AtomSep.emp, e, hEmp)
  let head := ec.getArg! 0
  let rest := ec.getArg! 1
  let rc := rest.cleanupAnnotations
  if !rc.isAppOfArity ``AtomSep.sepConj 2 then
    return (head, rest, ← mkEqRefl e)
  let (subInit, last, hSub) ← splitLastSep rest
  let hCongr ← mkCongrArg (mkApp (mkConst ``AtomSep.sepConj) head) hSub
  let hAssoc ← mkEqSymm (mkApp3 (mkConst ``AtomSep.sepConj_assoc) head subInit last)
  return (mkApp2 (mkConst ``AtomSep.sepConj) head subInit, last, ← mkEqTrans hCongr hAssoc)

elab "exit_seg " startStx:num ppSpace relStx:num : tactic => withMainContext do
  let g ← getMainGoal
  let g1 ← g.withContext do
    let (onExit, pc, codeExpr, regsAtom, rTail, post) ← parseReachesTailGoal g
    let (rInit, ctxLast, hEq) ← splitLastSep rTail
    applyTailEq g onExit pc codeExpr regsAtom rTail
      (mkApp2 (mkConst ``AtomSep.sepConj) rInit ctxLast) post hEq
  replaceMainGoal [g1]
  evalTactic (← `(tactic| refine exit_seg_block $startStx $relStx ?_))

elab "exit_seg_back " startStx:num ppSpace backStx:num : tactic => withMainContext do
  let g ← getMainGoal
  let g1 ← g.withContext do
    let (onExit, pc, codeExpr, regsAtom, rTail, post) ← parseReachesTailGoal g
    let (rInit, ctxLast, hEq) ← splitLastSep rTail
    applyTailEq g onExit pc codeExpr regsAtom rTail
      (mkApp2 (mkConst ``AtomSep.sepConj) rInit ctxLast) post hEq
  replaceMainGoal [g1]
  evalTactic (← `(tactic| refine exit_seg_block_back $startStx $backStx (by decide) ?_))

elab "uninit_sp8 " sp:term:max ppSpace "[" uninit:num,* "]" : tactic => withMainContext do
  let spExpr ← elabTerm sp none
  let g ← getMainGoal
  let g' ← uninitSp8Core g spExpr (parseNatList uninit.getElems) false
  replaceMainGoal [g']

end LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge
