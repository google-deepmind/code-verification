/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval -- proof-setup: allow-public-import
public meta import Lean
public meta import ProofLib
public meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval -- proof-setup: allow-public-import

/-!
# Chunked AdvSIMD Stepper Tactics (`LibsignalBinary.Proofs.Crypto.MlKem.SimdStep`)

Provides `mlkem_step` and `mlkem_chunk_steps` extending `AtomSep.sym_chunk_steps` with the pure
AdvSIMD evaluator bridges in `SimdEval` (`LibsignalBinary`).
-/

set_option autoImplicit false

public meta section

namespace LibsignalBinary.Proofs.Crypto.MlKem.SimdStep

open Lean Meta Elab Tactic
open AtomSep (flattenSepConj)
open AtomSep.SymExecImpl (parseAtomPc? resolveCodeAtomAndCtx evalClosedBitVecNat?
  preReduceConcreteRegs findRegsOwnInAtoms mkBv64OfNat evalUnfoldDecls evalRewriteLemmas
  runSimpWith rearrangeReachesGoal applyStepLemma finishStepCont symStepCore
  normGoalRegsInPlace bv64Type withStepperRecDepth withDeepSliceMode fmtHexOff)
open AtomSep.BlockChunkImpl (LatchMode isGoalAtAtomStopOff latchGoalRegsIfNeeded parseSymChunkKVs)
open LibsignalBinary.Proofs.Crypto.MlKem.SimdEval (
  evalSimdThreeSamePure?_sqdmulh_4s
  evalSimdThreeSamePure?_mul_8h
  evalSimdThreeSamePure?_mla_8h
  evalSimdThreeSamePure?_mls_8h
  evalSimdThreeSamePure?_bit_16b
  evalSimdImmShiftPure?_usra_2d
  evalSimdImmShiftPure?_sshr_8h
  evalSimdImmShiftPure?_shrn_4h_16
  evalSimdTwoRegMiscPure?_xtn_4h
)

/-- Fallback single-instruction pure stepper handling extended `.simdImmShift`, `.simdThreeSame`,
    and `.simdTwoRegMisc` instructions via our `@[simp]` bridges and modified-immediate evaluation. -/
def tryStepMlkemPure? (mvarId : MVarId) : MetaM (Option MVarId) := do
  mvarId.withContext do
    let goalTy := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
    unless goalTy.isAppOfArity ``AtomSep.Reaches 4 do return none
    let onExit := goalTy.getArg! 0
    let pcOrig := goalTy.getArg! 1
    let P := goalTy.getArg! 2
    let post := goalTy.getArg! 3
    let some (plExpr, atomIdExpr, curOff, hPcEq?) ← parseAtomPc? pcOrig
      | return none
    if curOff % 4 != 0 then return none
    let flat ← flattenSepConj P
    let some (atomExpr, ctx0, hCode0, _, ctxIdxs0) ←
      (try some <$> resolveCodeAtomAndCtx flat.atoms plExpr atomIdExpr none
       catch _ => Pure.pure none)
      | return none
    let relocW ← whnf (mkApp2 (mkConst ``AtomSep.ObjLink.relocSiteAt)
      (mkApp (mkConst ``AtomSep.ObjLink.CodeAtom.relocs) atomExpr) (mkNatLit curOff))
    unless relocW.isAppOfArity ``Option.none 1 do return none
    let w0 := mkApp2 (mkConst ``Arm64.word32OfBytesLE)
      (mkApp (mkConst ``AtomSep.ObjLink.CodeAtom.bytes) atomExpr) (mkNatLit curOff)
    let some wBv ← evalClosedBitVecNat? 32 w0
      | return none
    let wLit := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit wBv.toNat)
    let decW ← whnf (mkApp (mkConst ``Arm64.decode) wLit)
    unless decW.isAppOfArity ``Option.some 2 do return none
    let instExpr ← preReduceConcreteRegs (decW.getArg! 1)
    let instC := Expr.cleanupAnnotations instExpr
    let isTarget :=
      Expr.isAppOfArity instC ``Arm64.Instr.simdThreeSame 7 ||
      Expr.isAppOfArity instC ``Arm64.Instr.simdImmShift 7 ||
      Expr.isAppOfArity instC ``Arm64.Instr.simdTwoRegMisc 6
    unless isTarget do return none
    let hDec ← mkExpectedTypeHint
      (mkApp2 (mkConst ``Eq.refl [Level.one])
        (mkApp (mkConst ``Option [Level.zero]) (mkConst ``Arm64.Instr))
        (mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``Arm64.Instr) instExpr))
      (← mkEq (mkApp (mkConst ``Arm64.decode) w0)
        (mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``Arm64.Instr) instExpr))
    let (regsIdx, rbExpr) ← findRegsOwnInAtoms flat.atoms ctxIdxs0
    let atomIdCanon := mkApp (mkConst ``AtomSep.ObjLink.CodeAtom.id) atomExpr
    let baseExpr := mkApp2 (mkConst ``AtomSep.ObjLink.LinkPlacement.atomAddr) plExpr atomIdCanon
    let targetPc ← mkAppM ``HAdd.hAdd #[baseExpr, mkBv64OfNat curOff]
    let env ← getEnv
    let mut thms : SimpTheorems := {}
    let extraUnfolds : Array Name := #[
      ``Arm64.evalSimdModImmExt, ``Arm64.advSimdExpandImm
    ]
    for nm in evalUnfoldDecls ++ extraUnfolds do
      if nm != ``AtomSep.evalSimdThreeSamePure? && nm != ``AtomSep.evalSimdImmShiftPure? &&
         nm != ``AtomSep.evalSimdTwoRegMiscPure? &&
         env.contains nm then
        thms := thms.addDeclToUnfoldCore nm
    let isModImm :=
      if Expr.isAppOfArity instC ``Arm64.Instr.simdImmShift 7 then
        Expr.cleanupAnnotations (Expr.getArg! instC 2) ==
          mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 4) (mkNatLit 0)
      else false
    if isModImm && env.contains ``AtomSep.evalSimdImmShiftPure? then
      thms := thms.addDeclToUnfoldCore ``AtomSep.evalSimdImmShiftPure?
    let extraRewrites : Array Name := #[
      ``AtomSep.evalSimdThreeSamePure?_sqdmulh_8h,
      ``AtomSep.evalSimdThreeSamePure?_sqrdmulh_8h,
      ``evalSimdThreeSamePure?_sqdmulh_4s,
      ``evalSimdThreeSamePure?_mul_8h,
      ``evalSimdThreeSamePure?_mla_8h,
      ``evalSimdThreeSamePure?_mls_8h,
      ``evalSimdThreeSamePure?_bit_16b,
      ``evalSimdImmShiftPure?_usra_2d,
      ``evalSimdImmShiftPure?_sshr_8h,
      ``evalSimdImmShiftPure?_shrn_4h_16,
      ``evalSimdTwoRegMiscPure?_xtn_4h,
      ``decide_true, ``decide_false
    ]
    for nm in evalRewriteLemmas ++ extraRewrites do
      if env.contains nm then
        thms ← thms.addConst nm
    let sCtx ← Simp.mkContext
      { zetaDelta := false, proj := true, iota := true, beta := true, zeta := true, decide := true }
      #[thms] {}
    let lhs := mkApp3 (mkConst ``AtomSep.evalPureInstr?) targetPc instExpr rbExpr
    let (out, hEval) ← runSimpWith lhs sCtx
    let outC := Expr.cleanupAnnotations out
    unless Expr.isAppOfArity outC ``Option.some 2 do return none
    let (arrGoal, _) ← rearrangeReachesGoal mvarId onExit pcOrig targetPc hPcEq? P post
      #[ctx0, mkApp (mkConst ``AtomSep.regsOwn) rbExpr] flat.atoms (ctxIdxs0 ++ #[regsIdx])
    let contGoal ← applyStepLemma arrGoal ``AtomSep.ObjLink.step_atom_pure_noReloc
      #[(`hctx, hCode0), (`hdec, hDec), (`heval, hEval)]
    let contNorm ← finishStepCont contGoal baseExpr curOff (normPcAndRegs := true)
    return some contNorm

def stepSingleMlkemInstr (mvarId : MVarId) : MetaM MVarId := do
  let saved ← saveState
  try
    symStepCore mvarId (isAutoLoop := true)
  catch err =>
    restoreState saved
    if let some g' ← tryStepMlkemPure? mvarId then
      return g'
    throw err

def runMlkemChunkCut (mvarId0 : MVarId) (initBaseExpr : Expr)
    (stopOff? : Option Nat) (maxSteps : Nat) (latchMode : LatchMode) :
    MetaM (MVarId × Nat × Bool × Option Exception) := do
  let curGoal ← normGoalRegsInPlace mvarId0 (etaBareFVar := false)
  if let some stopOff := stopOff? then
    if (← isGoalAtAtomStopOff curGoal initBaseExpr stopOff) then
      return (curGoal, 0, true, none)
  curGoal.withContext do
    let goalTy := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
    unless goalTy.isAppOfArity ``AtomSep.Reaches 4 do
      throwError "mlkem_chunk_steps: expected `Reaches` goal"
    let onExit := goalTy.getArg! 0
    let pc0 := goalTy.getArg! 1
    let P0 := goalTy.getArg! 2
    let post := goalTy.getArg! 3
    let mPcNext ← mkFreshExprMVar bv64Type
    let mPNext ← mkFreshExprMVar (mkConst ``AtomSep.SepProp)
    let midPost := Expr.lam `pc' bv64Type
      (mkApp2 (mkConst ``AtomSep.sepConj)
        (mkApp (mkConst ``AtomSep.pure)
          (mkApp3 (mkConst ``Eq [Level.one]) bv64Type (.bvar 0) mPcNext))
        mPNext)
      .default
    let rawChunkTy := mkApp4 (mkConst ``AtomSep.Reaches) onExit pc0 P0 midPost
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
        subGoal ← stepSingleMlkemInstr subGoal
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
        throwError "mlkem_chunk_steps: internal error unifying chunk boundary state"
      subGoal.assign (mkApp3 (mkConst ``AtomSep.Reaches.refl) onExit pcE pE)
      Pure.pure (← instantiateMVars pcE, ← instantiateMVars pE)
    let chunkPrf ← instantiateMVars mChunk
    let chunkTy ← instantiateMVars rawChunkTy
    let nextGoalTy := mkApp4 (mkConst ``AtomSep.Reaches) onExit pcEnd PEnd post
    let mNext ← mkFreshExprSyntheticOpaqueMVar nextGoalTy
    let cutBody := mkAppN (mkConst ``AtomSep.Reaches.cut_at)
      #[onExit, pc0, pcEnd, P0, PEnd, post, .bvar 0, mNext]
    let cutLam := Expr.lam `_hChunk chunkTy cutBody .default
    curGoal.assign (mkApp cutLam chunkPrf)
    let latchedNext ← latchGoalRegsIfNeeded mNext.mvarId! latchMode
    return (latchedNext, stepsDone, reachedStop, lastErr?)

def mlkemChunkStepsCore (mvarId0 : MVarId) (chunkSize : Nat := 64) (maxChunks : Nat := 256)
    (stopOff? : Option Nat := none) (latchMode : LatchMode := .auto) : MetaM MVarId :=
  withStepperRecDepth <| withDeepSliceMode do
    let mut curGoal ← normGoalRegsInPlace mvarId0 (etaBareFVar := false)
    let initBaseExpr ← curGoal.withContext do
      let goalTy := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
      let some (initPl, initAtomId, _, _) ← parseAtomPc? (goalTy.getArg! 1)
        | throwError "mlkem_chunk_steps: PC is not at `pl.atomAddr <id> [+ <off>]`"
      Pure.pure (mkApp2 (mkConst ``AtomSep.ObjLink.LinkPlacement.atomAddr) initPl initAtomId)
    let mut chunksDone := 0
    let mut totalSteps := 0
    let mut lastErr? : Option Exception := none
    while chunksDone < maxChunks do
      if let some stopOff := stopOff? then
        if (← isGoalAtAtomStopOff curGoal initBaseExpr stopOff) then
          break
      let stillOnAtom ← curGoal.withContext do
        let gTy := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
        if gTy.isAppOfArity ``AtomSep.Reaches 4 then
          Pure.pure (← parseAtomPc? (gTy.getArg! 1)).isSome
        else Pure.pure false
      if !stillOnAtom && totalSteps > 0 then break
      let (nextGoal, stepsInChunk, reachedStop, err?) ←
        runMlkemChunkCut curGoal initBaseExpr stopOff? chunkSize latchMode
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
            throwError "mlkem_chunk_steps: stopped early at {atMsg} before {fmtHexOff stopOff}: {err.toMessageData}"
          | none =>
            throwError "mlkem_chunk_steps: reached chunk limit at {atMsg} before {fmtHexOff stopOff}"
    return curGoal

elab "mlkem_step" : tactic => withMainContext do
  let g ← getMainGoal
  let g' ← withStepperRecDepth (withDeepSliceMode (stepSingleMlkemInstr g))
  replaceMainGoal [g']

syntax (name := mlkemChunkStepsTac)
  "mlkem_chunk_steps" (" (" symChunkKV,* ")")? (ppSpace colGt &"to" ppSpace colGt num)? : tactic

@[tactic mlkemChunkStepsTac]
def evalMlkemChunkSteps : Tactic := fun stx => withRef stx <| withMainContext do
  let (kvs, stopOff?) ← match stx with
    | `(tactic| mlkem_chunk_steps ( $[$ks:symChunkKV],* ) to $off:num) =>
      Pure.pure (ks, some off.getNat)
    | `(tactic| mlkem_chunk_steps ( $[$ks:symChunkKV],* )) =>
      Pure.pure (ks, none)
    | `(tactic| mlkem_chunk_steps to $off:num) =>
      Pure.pure (#[], some off.getNat)
    | `(tactic| mlkem_chunk_steps) =>
      Pure.pure (#[], none)
    | _ => throwUnsupportedSyntax
  let (chunkSize, maxChunks, latchMode) ← parseSymChunkKVs kvs
  let g ← getMainGoal
  let g' ← mlkemChunkStepsCore g chunkSize maxChunks stopOff? latchMode
  replaceMainGoal [g']

end LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
