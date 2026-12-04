/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSimdEval -- proof-setup: allow-public-import
public meta import Lean
public meta import ProofLib
public meta import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSimdEval -- proof-setup: allow-public-import

/-!
# AdvSIMD `BIT`/`BIF`/`USRA` Block Stepper for `LookupTable::select` (`EdwardsTablesSimdStep`)

Provides `select_block` extending the AArch64 block stepper with the pure evaluator bridges in
`EdwardsTablesSimdEval` (`LibsignalBinary`).
-/

set_option autoImplicit false

public meta section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSimdStep

open Lean Meta Elab Tactic
open Carbon (flattenSepConj)
open Carbon.SymExecImpl (parseAtomPc? resolveCodeAtomAndCtx evalClosedBitVecNat?
  preReduceConcreteRegs findRegsOwnInAtoms mkBv64OfNat evalUnfoldDecls evalRewriteLemmas
  runSimpWith rearrangeReachesGoal applyStepLemma finishStepCont symStepCore
  normGoalRegsInPlace bv64Type withStepperRecDepth withDeepSliceMode fmtHexOff)
open Carbon.BlockChunkImpl (isGoalAtAtomStopOff)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSimdEval (
  evalSimdThreeSamePure?_bit_16b
  evalSimdThreeSamePure?_bif_16b
  evalSimdImmShiftPure?_usra51_2d
)

def tryStepSelectSimdPure? (mvarId : MVarId) : MetaM (Option MVarId) := do
  mvarId.withContext do
    let goalTy := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
    unless goalTy.isAppOfArity ``Carbon.Reaches 4 do return none
    let onExit := goalTy.getArg! 0
    let pcOrig := goalTy.getArg! 1
    let P := goalTy.getArg! 2
    let post := goalTy.getArg! 3
    let some (plExpr, atomIdExpr, curOff, hPcEq?) ← parseAtomPc? pcOrig | return none
    if curOff % 4 != 0 then return none
    let flat ← flattenSepConj P
    let some (atomExpr, ctx0, hCode0, _, ctxIdxs0) ←
      (try some <$> resolveCodeAtomAndCtx flat.atoms plExpr atomIdExpr none
       catch _ => Pure.pure none) | return none
    let relocW ← whnf (mkApp2 (mkConst ``Carbon.ObjLink.relocSiteAt)
      (mkApp (mkConst ``Carbon.ObjLink.CodeAtom.relocs) atomExpr) (mkNatLit curOff))
    unless relocW.isAppOfArity ``Option.none 1 do return none
    let w0 := mkApp2 (mkConst ``Arm64.word32OfBytesLE)
      (mkApp (mkConst ``Carbon.ObjLink.CodeAtom.bytes) atomExpr) (mkNatLit curOff)
    let some wBv ← evalClosedBitVecNat? 32 w0 | return none
    let wLit := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit wBv.toNat)
    let decW ← whnf (mkApp (mkConst ``Arm64.decode) wLit)
    unless decW.isAppOfArity ``Option.some 2 do return none
    let instExpr ← preReduceConcreteRegs (decW.getArg! 1)
    let instC := Expr.cleanupAnnotations instExpr
    let isTarget :=
      Expr.isAppOfArity instC ``Arm64.Instr.simdThreeSame 7 ||
      Expr.isAppOfArity instC ``Arm64.Instr.simdImmShift 7
    unless isTarget do return none
    let hDec ← mkExpectedTypeHint
      (mkApp2 (mkConst ``Eq.refl [Level.one])
        (mkApp (mkConst ``Option [Level.zero]) (mkConst ``Arm64.Instr))
        (mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``Arm64.Instr) instExpr))
      (← mkEq (mkApp (mkConst ``Arm64.decode) w0)
        (mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``Arm64.Instr) instExpr))
    let (regsIdx, rbExpr) ← findRegsOwnInAtoms flat.atoms ctxIdxs0
    let atomIdCanon := mkApp (mkConst ``Carbon.ObjLink.CodeAtom.id) atomExpr
    let baseExpr := mkApp2 (mkConst ``Carbon.ObjLink.LinkPlacement.atomAddr) plExpr atomIdCanon
    let targetPc ← mkAppM ``HAdd.hAdd #[baseExpr, mkBv64OfNat curOff]
    let env ← getEnv
    let mut thms : SimpTheorems := {}
    for nm in evalUnfoldDecls do
      if nm != ``Carbon.evalSimdThreeSamePure? && nm != ``Carbon.evalSimdImmShiftPure? &&
         env.contains nm then
        thms := thms.addDeclToUnfoldCore nm
    let extraRewrites : Array Name := #[
      ``evalSimdThreeSamePure?_bit_16b,
      ``evalSimdThreeSamePure?_bif_16b,
      ``evalSimdImmShiftPure?_usra51_2d,
      ``decide_true, ``decide_false
    ]
    for nm in evalRewriteLemmas ++ extraRewrites do
      if env.contains nm then
        thms ← thms.addConst nm
    let sCtx ← Simp.mkContext
      { zetaDelta := false, proj := true, iota := true, beta := true, zeta := true, decide := true }
      #[thms] {}
    let lhs := mkApp3 (mkConst ``Carbon.evalPureInstr?) targetPc instExpr rbExpr
    let (out, hEval) ← runSimpWith lhs sCtx
    let outC := Expr.cleanupAnnotations out
    unless Expr.isAppOfArity outC ``Option.some 2 do return none
    let (arrGoal, _) ← rearrangeReachesGoal mvarId onExit pcOrig targetPc hPcEq? P post
      #[ctx0, mkApp (mkConst ``Carbon.regsOwn) rbExpr] flat.atoms (ctxIdxs0 ++ #[regsIdx])
    let contGoal ← applyStepLemma arrGoal ``Carbon.ObjLink.step_atom_pure_noReloc
      #[(`hctx, hCode0), (`hdec, hDec), (`heval, hEval)]
    let contNorm ← finishStepCont contGoal baseExpr curOff (normPcAndRegs := true)
    return some contNorm

def stepSingleSelectInstr (mvarId : MVarId) : MetaM MVarId := do
  let saved ← saveState
  try
    symStepCore mvarId (isAutoLoop := true)
  catch err =>
    restoreState saved
    if let some g' ← tryStepSelectSimdPure? mvarId then
      return g'
    throw err

def runSelectChunkCut (mvarId0 : MVarId) (initBaseExpr : Expr)
    (stopOff? : Option Nat) (maxSteps : Nat) :
    MetaM (MVarId × Nat × Bool × Option Exception) := do
  let curGoal ← normGoalRegsInPlace mvarId0 (etaBareFVar := false)
  if let some stopOff := stopOff? then
    if (← isGoalAtAtomStopOff curGoal initBaseExpr stopOff) then
      return (curGoal, 0, true, none)
  curGoal.withContext do
    let goalTy := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
    unless goalTy.isAppOfArity ``Carbon.Reaches 4 do
      throwError "select_block: expected `Reaches` goal"
    let onExit := goalTy.getArg! 0
    let pc0 := goalTy.getArg! 1
    let P0 := goalTy.getArg! 2
    let post := goalTy.getArg! 3
    let mPcNext ← mkFreshExprMVar bv64Type
    let mPNext ← mkFreshExprMVar (mkConst ``Carbon.SepProp)
    let midPost := Expr.lam `pc' bv64Type
      (mkApp2 (mkConst ``Carbon.sepConj)
        (mkApp (mkConst ``Carbon.pure)
          (mkApp3 (mkConst ``Eq [Level.one]) bv64Type (.bvar 0) mPcNext))
        mPNext)
      .default
    let rawChunkTy := mkApp4 (mkConst ``Carbon.Reaches) onExit pc0 P0 midPost
    let savedBeforeChunk ← saveState
    let mChunk ← mkFreshExprSyntheticOpaqueMVar rawChunkTy
    let mut subGoal := mChunk.mvarId!
    let mut stepsDone := 0
    let mut reachedStop := false
    let mut lastErr? : Option Exception := none
    while stepsDone < maxSteps do
      if let some stopOff := stopOff? then
        if (← isGoalAtAtomStopOff subGoal initBaseExpr stopOff) then
          reachedStop := true
          break
      let savedStep ← saveState
      try
        subGoal ← stepSingleSelectInstr subGoal
        stepsDone := stepsDone + 1
      catch err =>
        restoreState savedStep
        lastErr? := some err
        break
    if stepsDone == 0 then
      restoreState savedBeforeChunk
      return (curGoal, 0, false, lastErr?)
    subGoal ← finishStepCont subGoal (mkBv64OfNat 0) 0
      (normPcAndRegs := false) (reassocPre := true)
    subGoal ← normGoalRegsInPlace subGoal (etaBareFVar := false)
    if let some stopOff := stopOff? then
      if (← isGoalAtAtomStopOff subGoal initBaseExpr stopOff) then
        reachedStop := true
    let (pcEnd, PEnd) ← subGoal.withContext do
      let endTy := (← instantiateMVars (← subGoal.getType)).cleanupAnnotations
      let pcE := endTy.getArg! 1
      let pE := endTy.getArg! 2
      unless (← isDefEq mPcNext pcE) && (← isDefEq mPNext pE) do
        throwError "select_block: internal error unifying chunk boundary state"
      subGoal.assign (mkApp3 (mkConst ``Carbon.Reaches.refl) onExit pcE pE)
      Pure.pure (← instantiateMVars pcE, ← instantiateMVars pE)
    let chunkPrf ← instantiateMVars mChunk
    let chunkTy ← instantiateMVars rawChunkTy
    let nextGoalTy := mkApp4 (mkConst ``Carbon.Reaches) onExit pcEnd PEnd post
    let mNext ← mkFreshExprSyntheticOpaqueMVar nextGoalTy
    let cutBody := mkAppN (mkConst ``Carbon.Reaches.cut_at)
      #[onExit, pc0, pcEnd, P0, PEnd, post, .bvar 0, mNext]
    let cutLam := Expr.lam `_hChunk chunkTy cutBody .default
    curGoal.assign (mkApp cutLam chunkPrf)
    return (mNext.mvarId!, stepsDone, reachedStop, lastErr?)

def selectBlockCore (mvarId0 : MVarId) (chunkSize : Nat := 128) (maxChunks : Nat := 16)
    (stopOff? : Option Nat := none) : MetaM MVarId :=
  withStepperRecDepth <| withDeepSliceMode do
    let mut curGoal ← normGoalRegsInPlace mvarId0 (etaBareFVar := false)
    let initBaseExpr ← curGoal.withContext do
      let goalTy := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
      let some (initPl, initAtomId, _, _) ← parseAtomPc? (goalTy.getArg! 1)
        | throwError "select_block: PC is not at `pl.atomAddr <id> [+ <off>]`"
      Pure.pure (mkApp2 (mkConst ``Carbon.ObjLink.LinkPlacement.atomAddr) initPl initAtomId)
    let mut chunksDone := 0
    let mut totalSteps := 0
    let mut lastErr? : Option Exception := none
    while chunksDone < maxChunks do
      if let some stopOff := stopOff? then
        if (← isGoalAtAtomStopOff curGoal initBaseExpr stopOff) then
          break
      let stillOnAtom ← curGoal.withContext do
        let gTy := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
        if gTy.isAppOfArity ``Carbon.Reaches 4 then
          Pure.pure (← parseAtomPc? (gTy.getArg! 1)).isSome
        else Pure.pure false
      if !stillOnAtom && totalSteps > 0 then break
      let (nextGoal, stepsInChunk, reachedStop, err?) ←
        runSelectChunkCut curGoal initBaseExpr stopOff? chunkSize
      curGoal := nextGoal
      if err?.isSome then lastErr? := err?
      if stepsInChunk == 0 then
        if stopOff?.isNone && totalSteps == 0 then
          if let some err := lastErr? then throw err
        break
      totalSteps := totalSteps + stepsInChunk
      chunksDone := chunksDone + 1
      if reachedStop || stepsInChunk < chunkSize then break
    if let some stopOff := stopOff? then
      unless (← isGoalAtAtomStopOff curGoal initBaseExpr stopOff) do
        curGoal.withContext do
          let gTy := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
          let endPc := gTy.getArg! 1
          let atMsg ←
            if let some (_, _, curOff, _) ← parseAtomPc? endPc then
              Pure.pure m!"offset {fmtHexOff curOff}"
            else Pure.pure m!"PC `{endPc}`"
          match lastErr? with
          | some err =>
            throwError "select_block: stopped early at {atMsg} before {fmtHexOff stopOff}: {err.toMessageData}"
          | none =>
            throwError "select_block: reached chunk limit at {atMsg} before {fmtHexOff stopOff}"
    return curGoal

syntax (name := selectBlockTac) "select_block" (ppSpace colGt &"to" ppSpace colGt num)? : tactic

@[tactic selectBlockTac]
def evalSelectBlock : Tactic := fun stx => withRef stx <| withMainContext do
  let stopOff? ← match stx with
    | `(tactic| select_block to $off:num) => Pure.pure (some off.getNat)
    | `(tactic| select_block) => Pure.pure none
    | _ => throwUnsupportedSyntax
  let g ← getMainGoal
  let g' ← selectBlockCore g 128 16 stopOff?
  replaceMainGoal [g']

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSimdStep
