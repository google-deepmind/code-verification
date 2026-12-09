/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdMem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdCommon -- proof-setup: allow-public-import
public meta import Lean
public meta import ProofLib
public meta import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdMem -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdMemStep -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdCommon -- proof-setup: allow-public-import

/-!
# Fast Post-Loop `SepProp` Realignment & `.ldecl` Barrier Tactics (`Ntt1024FwdExit`)

`O(N)` `MetaM` tactics `pull_poly32_out`, `pull_sp_pts16`, `sever_ntt_lets`, `simp_ntt_out`, and
`mlkem_step_big` for `LibsignalBinary`.
-/

set_option autoImplicit false

public meta section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdExit

open Lean Meta Elab Tactic
open Arm64 (leBytes128)
open AtomSep (SepProp sepConj Reaches regsOwn MachineRegs SimdRegs ptsTo)
open AtomSep.ObjLink (CodeAtomLoaded)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdMem (polySlot8)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdMemStep (canonBv64Addr)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdCommon (
  sever_fpsr subst_bv64 subst_bv128 sever_bv128
)

elab "pull_poly32_out " atomId:ident outTerm:term : tactic => do
  let (_, mvarId) ← (← getMainGoal).intros
  mvarId.withContext do
    let atomNm ← resolveGlobalConstNoOverload atomId
    let atomConst := mkConst atomNm
    let outExpr ← elabTerm outTerm (some AtomSep.SymExecImpl.bv64Type)
    let (outRoot, outBase, _) ← canonBv64Addr (← instantiateMVars outExpr)
    let goalTy := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
    unless goalTy.isAppOfArity ``Reaches 4 do
      throwError "pull_poly32_out: expected Reaches goal"
    let onExit := goalTy.getArg! 0
    let pc := goalTy.getArg! 1
    let P := goalTy.getArg! 2
    let post := goalTy.getArg! 3
    let flat ← AtomSep.flattenSepConj P
    let mut cIdx? : Option Nat := none
    let mut rIdx? : Option Nat := none
    let mut qIdxs : Array (Option Nat) := #[none, none, none, none]
    for idx in [0 : flat.atoms.size] do
      let a := flat.atoms[idx]!.cleanupAnnotations
      if cIdx?.isNone && a.isAppOfArity ``CodeAtomLoaded 2 && a.getArg! 0 == atomConst then
        cIdx? := some idx
      else if rIdx?.isNone && a.isAppOfArity ``regsOwn 1 then
        rIdx? := some idx
      else if a.isAppOfArity ``polySlot8 10 then
        let (r, off, _) ← canonBv64Addr (a.getArg! 0)
        if r == outRoot then
          for k in [0 : 4] do
            if qIdxs[k]!.isNone && off == outBase + (128 * k).toUInt64 then
              qIdxs := qIdxs.set! k (some idx)
    let some cIdx := cIdx? | throwError "pull_poly32_out: CodeAtomLoaded `{atomNm}` not found"
    let some rIdx := rIdx? | throwError "pull_poly32_out: regsOwn not found"
    let mut idxs : Array Nat := #[cIdx, rIdx]
    let mut front : Array Expr := #[flat.atoms[cIdx]!, flat.atoms[rIdx]!]
    for k in [0 : 4] do
      let some qi := qIdxs[k]! | throwError "pull_poly32_out: missing polySlot8 quarter {k}"
      idxs := idxs.push qi
      front := front.push flat.atoms[qi]!
    let (g', _) ← AtomSep.SymExecImpl.rearrangeReachesGoal mvarId onExit pc pc none P post
      front flat.atoms idxs
    replaceMainGoal [g']

elab "pull_sp_pts16 " startLit:num cntLit:num : tactic => do
  let (_, mvarId) ← (← getMainGoal).intros
  mvarId.withContext do
    let startOff := startLit.getNat
    let cnt := cntLit.getNat
    let goalTy := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
    unless goalTy.isAppOfArity ``Reaches 4 do
      throwError "pull_sp_pts16: expected Reaches goal"
    let onExit := goalTy.getArg! 0
    let pc := goalTy.getArg! 1
    let P := goalTy.getArg! 2
    let post := goalTy.getArg! 3
    let flat ← AtomSep.flattenSepConj P
    let mut spExpr? : Option Expr := none
    for idx in [0 : flat.atoms.size] do
      let a := flat.atoms[idx]!.cleanupAnnotations
      if spExpr?.isNone && a.isAppOfArity ``regsOwn 1 then
        let rbC := (a.getArg! 0).cleanupAnnotations
        if rbC.isAppOfArity ``MachineRegs.mk 35 then
          let (f34, _) := AtomSep.SymExecImpl.extractMachineRegsFields rbC
          spExpr? := some f34[31]!
    let some spExpr := spExpr? | throwError "pull_sp_pts16: could not extract sp from regsOwn"
    let (spRoot, spBase, _) ← canonBv64Addr spExpr
    let mut slotMap : Std.HashMap UInt64 Nat := {}
    for idx in [0 : flat.atoms.size] do
      let a := flat.atoms[idx]!.cleanupAnnotations
      if a.isAppOfArity ``ptsTo 3 then
        let (r, off, _) ← canonBv64Addr (a.getArg! 0)
        if r == spRoot then
          slotMap := slotMap.insert off idx
    let mut idxs : Array Nat := #[]
    let mut front : Array Expr := #[]
    for i in [0 : cnt] do
      let wantOff := spBase + (startOff + 16 * i).toUInt64
      let some si := slotMap.get? wantOff
        | throwError "pull_sp_pts16: missing ptsTo at sp + 0x{Nat.toDigits 16 (startOff + 16 * i)}"
      idxs := idxs.push si
      front := front.push flat.atoms[si]!
    let (g', _) ← AtomSep.SymExecImpl.rearrangeReachesGoal mvarId onExit pc pc none P post
      front flat.atoms idxs
    replaceMainGoal [g']

private def bitVecWidth? (ty : Expr) : Option Nat :=
  let c := ty.cleanupAnnotations
  if c.isAppOfArity ``BitVec 1 then
    let w := (c.getArg! 0).cleanupAnnotations
    match w.rawNatLit? with
    | some n => some n
    | none => w.nat?
  else none

private def isSimpleBv128 (e : Expr) : Bool :=
  let c := e.cleanupAnnotations
  c.isFVar || c.isAppOf ``BitVec.ofNat || c.isAppOf ``OfNat.ofNat || c.isAppOf ``dup8x16 ||
    (c.getAppFn.isFVar && c.getAppNumArgs ≤ 1)

elab "sever_ntt_lets" : tactic => do
  let (_, g0) ← (← getMainGoal).intros
  let mut curGoal := g0
  let bv32Ty := mkApp (mkConst ``BitVec) (mkNatLit 32)
  let bv64Ty := AtomSep.SymExecImpl.bv64Type
  let bv128Ty := mkApp (mkConst ``BitVec) (mkNatLit 128)
  -- 1. Sever `fpsr`
  curGoal ← curGoal.withContext do
    let ty := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
    unless ty.isAppOfArity ``Reaches 4 do throwError "sever_ntt_lets: expected Reaches goal"
    let onExit := ty.getArg! 0; let pc := ty.getArg! 1
    let pC := (ty.getArg! 2).cleanupAnnotations; let post := ty.getArg! 3
    let cSub := pC.getArg! 0
    let r1 := (pC.getArg! 1).cleanupAnnotations
    let rbC := (r1.getArg! 0).cleanupAnnotations.getArg! 0 |>.cleanupAnnotations
    let rTail := r1.getArg! 1
    let (f34, sv32) := AtomSep.SymExecImpl.extractMachineRegsFields rbC
    let rbBvar := AtomSep.SymExecImpl.mkMachineRegsMk (f34.set! 33 (.bvar 0))
      (AtomSep.SymExecImpl.mkSimdRegsMk sv32)
    let bodyTy := mkApp4 (mkConst ``Reaches) onExit pc
      (mkApp2 (mkConst ``sepConj) cSub (mkApp2 (mkConst ``sepConj) (mkApp (mkConst ``regsOwn) rbBvar) rTail))
      post
    let forallTy := Expr.forallE `fpsrFresh bv32Ty bodyTy .default
    let mCont ← mkFreshExprSyntheticOpaqueMVar forallTy
    curGoal.assign (mkAppN (mkConst ``sever_fpsr) #[onExit, pc, cSub, rTail, rbC, post, mCont])
    let (_, g1) ← mCont.mvarId!.intro1P
    return g1
  -- 2. Collect `.ldecl` FVars and next `hsv_` index
  let (letFVars, startIdx) ← curGoal.withContext do
    let mut ids : Array FVarId := #[]
    let mut cnt : Nat := 0
    for decl in (← getLCtx) do
      if !decl.isImplementationDetail then
        if decl.isLet then ids := ids.push decl.fvarId
        if decl.userName.toString.startsWith "hsv_" then cnt := cnt + 1
    return (ids, cnt)
  if letFVars.isEmpty then
    replaceMainGoal [curGoal]
    return
  -- 3. Process `.ldecl`s from newest to oldest using 1-step `Expr.abstract`, keeping `∀ sv, sv = val →`
  --    in `goalTy` until all `.ldecl`s are cleared, then `introN` them in topological order!
  let mut nextIdx : Nat := startIdx
  let mut numIntros : Nat := 0
  for lid in letFVars.reverse do
    let (gNext, nextIdx', numIntros') ← curGoal.withContext do
      let goalTy ← instantiateMVars (← curGoal.getType)
      if !goalTy.containsFVar lid then
        return (← curGoal.clear lid, nextIdx, numIntros)
      else
        let decl ← lid.getDecl
        let some val := decl.value? | throwError "sever_ntt_lets: missing let value"
        let fvarExpr := mkFVar lid
        let absTy := goalTy.abstract #[fvarExpr]
        match bitVecWidth? decl.type with
        | some 64 =>
          let pLam := Expr.lam decl.userName bv64Ty absTy .default
          let hEq := mkApp2 (mkConst ``Eq.refl [Level.one]) decl.type val
          let mNext ← mkFreshExprSyntheticOpaqueMVar (absTy.instantiate1 val)
          curGoal.assign (mkAppN (mkConst ``subst_bv64) #[pLam, fvarExpr, val, hEq, mNext])
          return (← mNext.mvarId!.clear lid, nextIdx, numIntros)
        | some 128 =>
          let pLam := Expr.lam decl.userName bv128Ty absTy .default
          let hEq := mkApp2 (mkConst ``Eq.refl [Level.one]) decl.type val
          if isSimpleBv128 val then
            let mNext ← mkFreshExprSyntheticOpaqueMVar (absTy.instantiate1 val)
            curGoal.assign (mkAppN (mkConst ``subst_bv128) #[pLam, fvarExpr, val, hEq, mNext])
            return (← mNext.mvarId!.clear lid, nextIdx, numIntros)
          else
            let yNm := Name.mkSimple s!"sv_{nextIdx}"
            let hyNm := Name.mkSimple s!"hsv_{nextIdx}"
            let eqTy := mkApp3 (mkConst ``Eq [Level.one]) bv128Ty (.bvar 0) val
            let innerForall := Expr.forallE yNm bv128Ty
              (Expr.forallE hyNm eqTy (absTy.liftLooseBVars 0 1) .default) .default
            let mNext ← mkFreshExprSyntheticOpaqueMVar innerForall
            curGoal.assign (mkAppN (mkConst ``sever_bv128) #[pLam, fvarExpr, val, hEq, mNext])
            return (← mNext.mvarId!.clear lid, nextIdx + 1, numIntros + 2)
        | _ =>
          throwError "sever_ntt_lets: unexpected let binding `{decl.userName}` of type `{decl.type}`"
    curGoal := gNext
    nextIdx := nextIdx'
    numIntros := numIntros'
  if numIntros > 0 then
    let (_, gIntro) ← curGoal.introNP numIntros
    curGoal := gIntro
  replaceMainGoal [curGoal]

elab "simp_ntt_out" "[" rules:Parser.Tactic.simpLemma,* "]" : tactic => withMainContext do
  let goalTy ← instantiateMVars (← (← getMainGoal).getType)
  let lctx ← getLCtx
  let mut st : CollectFVars.State := Lean.collectFVars {} goalTy
  let mut liveHyps : Array (TSyntax `Lean.Parser.Tactic.simpLemma) := #[]
  for decl? in lctx.decls.toArray.reverse do
    if let some d := decl? then
      if !d.isImplementationDetail &&
         (d.userName.toString.startsWith "hsv_" || d.userName.toString.startsWith "_hsv_") then
        let c := (← instantiateMVars d.type).cleanupAnnotations
        if c.isAppOfArity ``Eq 3 && (c.getArg! 1).isFVar then
          let svId := (c.getArg! 1).fvarId!
          if st.fvarSet.contains svId then
            let id := mkIdent d.userName
            liveHyps := liveHyps.push (← `(Parser.Tactic.simpLemma| $id:ident))
            st := Lean.collectFVars st (c.getArg! 2)
  let allRules := liveHyps.reverse ++ rules.getElems
  evalTactic (← `(tactic| simp (config := { maxSteps := 1000000 }) only [$allRules,*]))

elab "mlkem_step_big" : tactic => withMainContext do
  let g ← getMainGoal
  let g' ← withOptions (fun o => maxRecDepth.set o 262144) <|
    AtomSep.SymExecImpl.withDeepSliceMode
      (LibsignalBinary.Proofs.Crypto.MlKem.SimdStep.stepSingleMlkemInstr g)
  replaceMainGoal [g']

end LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdExit
