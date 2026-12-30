/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5.FunctionalizeBlock

import ProofLib.Arm64.Sep.Tactics

/-!
# Certified Counted-Loop & Multi-Block CFG Functionalization (`ProofLib.Arm64.V5.FunctionalizeLoop`)

- **Layer / Role**: Untrusted AArch64 V5 metatheory (`prooflib-arm64`, `Role::Proof`, `0 TCB`).
- **Exports**:
  1. **Multi-Block Functional CFG Evaluator** (`checkFuncFn`, `evalFuncCfg`, `evalCtFuncCfg`):
     executes straight-line DAGs, branches, switches, and concrete-count loops in one pure Lean
     function, backed by one-time soundness metatheorems `wpBlockTerm_of_evalFuncCfg`,
     `wpFnTerm_of_evalFuncCfg`, `wpTracedBlock_of_evalCtFuncCfg`, and `wpTracedFn_of_evalCtFuncCfg`.
  2. **Symbolic-`n` Pure Counted-Loop Functionalization** (`PureLoopInfo`, `checkPureCountedLoop`,
     `PureLoopInfo.iterArgs`, `PureLoopInfo.runN`):
     decidably certifies a pure + crypto/high-mul self-looping block (`by decide`), lifting
     symbolic-trip-count execution directly into total Lean iteration (`wpBlockTerm_of_pureCountedLoop`,
     `wpBlockTerm_of_pureCountedLoop_iter`) and exact trip-count-only `.traced` CT traces
     (`wpTracedBlock_of_ditSafePureCountedLoop`).
  3. **Symbolic-`n` Memory + SIMD Counted-Loop Functionalization**:
     lifts memory-mutating counted loops (including early-exit paths) over `(List Val × FuncMem)`
     with zero separation logic inside the loop (`wpBlockTerm_of_funcCountedLoop`,
     `wpTracedBlock_of_ctFuncCountedLoop`).
  4. **Affine Countdown Loop Combinators**: `affineCountdown32_step`, `affineCountdown32_done`,
     `affineCountdown64_step`, and `affineCountdown64_done` discharging standard decrement-by-1
     (`cnt - 1 ≠ 0`) loop termination conditions cleanly.
-/

set_option autoImplicit false

namespace ProofLib.Arm64.V5

open AtomSep.Effects

public section

open _root_.Arm64 AtomSep AtomSep.IPM ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5

/-! ## 1. Multi-Block Functional CFG Evaluator (DAGs & Concrete-Count Loops) -/

/-- Decidable check that every block in `fn` is functionalizable over `FuncMem`. -/
@[expose] def checkFuncFn (fn : V4Fn) : Bool :=
  fn.blocks.all checkFuncBlock

/-- Decidable check that every block in `fn` is CT-functionalizable over `FuncMem`. -/
@[expose] def checkCtFuncFn (fn : V4Fn) : Bool :=
  fn.blocks.all checkCtFuncBlock

/-- Fuel-bounded pure executable multi-block CFG evaluator over `FuncMem`. -/
@[expose] def evalFuncCfg (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (fn : V4Fn) (slotMap : BlockId → List (Option Nat)) :
    Nat → BlockId → List Val → FuncMem → Option (List Val × FuncMem)
  | 0, _, _, _ => none
  | fuel + 1, blkId, args, mem =>
      match evalFuncBlock symAddr ab tls fn blkId (slotMap blkId) args mem with
      | none => none
      | some (.ret retVals, mem') => some (retVals, mem')
      | some (.jump nextBlk nextArgs, mem') =>
          evalFuncCfg symAddr ab tls fn slotMap fuel nextBlk nextArgs mem'

/-- Fuel-bounded pure executable multi-block CT CFG evaluator returning `(retVals, mem', tr')`. -/
@[expose] def evalCtFuncCfg (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (fn : V4Fn) (slotMap : BlockId → List (Option Nat)) :
    Nat → BlockId → List Val → FuncMem → List _root_.Arm64.Effect →
    Option (List Val × FuncMem × List _root_.Arm64.Effect)
  | 0, _, _, _, _ => none
  | fuel + 1, blkId, args, mem, tr =>
      match evalCtFuncBlock symAddr ab tls fn blkId (slotMap blkId) args mem tr with
      | none => none
      | some (.ret retVals, mem', tr') => some (retVals, mem', tr')
      | some (.jump nextBlk nextArgs, mem', tr') =>
          evalCtFuncCfg symAddr ab tls fn slotMap fuel nextBlk nextArgs mem' tr'

private theorem checkBlock_of_checkFuncFn {fn : V4Fn} {blkId : BlockId} {blk : V4Block}
    (hFn : checkFuncFn fn = true) (hBlk : fn.blocks[blkId]? = some blk) :
    (fn.blocks[blkId]?.map checkFuncBlock).getD false = true := by
  simp only [hBlk, Option.map_some, Option.getD_some]
  unfold checkFuncFn at hFn
  rw [List.all_eq_true] at hFn
  exact hFn blk (List.mem_of_getElem? hBlk)

private theorem checkCtBlock_of_checkCtFuncFn {fn : V4Fn} {blkId : BlockId} {blk : V4Block}
    (hFn : checkCtFuncFn fn = true) (hBlk : fn.blocks[blkId]? = some blk) :
    (fn.blocks[blkId]?.map checkCtFuncBlock).getD false = true := by
  simp only [hBlk, Option.map_some, Option.getD_some]
  unfold checkCtFuncFn at hFn
  rw [List.all_eq_true] at hFn
  exact hFn blk (List.mem_of_getElem? hBlk)

/-- One-time `.erased` multi-block CFG functionalization metatheorem. -/
theorem wpBlockTerm_of_evalFuncCfg {A : V4Arch SepProp} [hRaw : HasArm64Raw A]
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {slotMap : BlockId → List (Option Nat)} {fuel : Nat} {blkId : BlockId}
    {args retVals : List Val} {mem mem' : FuncMem} {F : SepProp}
    (hCheck : checkFuncFn fn = true)
    (hEval : evalFuncCfg (A.symAddr envCtx) ab (A.tlsBase cfg) fn slotMap fuel blkId args mem =
      some (retVals, mem'))
    (hK : (interpFuncMem arm64V4Arch.logic mem' ∗ F) ⊢ post retVals) :
    (interpFuncMem arm64V4Arch.logic mem ∗ F) ⊢
      wpBlockTerm A .erased envCtx cfg fn ab post tailPost onExit blkId args := by
  induction fuel generalizing blkId args mem with
  | zero => simp [evalFuncCfg] at hEval
  | succ n ih =>
      simp only [evalFuncCfg] at hEval
      cases hStep : evalFuncBlock (A.symAddr envCtx) ab (A.tlsBase cfg) fn blkId (slotMap blkId) args mem with
      | none => simp [hStep] at hEval
      | some pair =>
          rcases pair with ⟨out, mem1⟩
          simp only [hStep] at hEval
          have hBlkSome : ∃ blk, fn.blocks[blkId]? = some blk := by
            unfold evalFuncBlock at hStep
            cases hB : fn.blocks[blkId]? with
            | none => simp [hB] at hStep
            | some b => exact ⟨b, rfl⟩
          obtain ⟨blk, hBlk⟩ := hBlkSome
          refine wpBlockTerm_of_evalFuncBlock (checkBlock_of_checkFuncFn hCheck hBlk) hStep ?_
          cases out with
          | ret rvs =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hEval
              rcases hEval with ⟨rfl, rfl⟩
              exact hK
          | jump nextBlk nextArgs =>
              exact ih hEval

/-- One-time `.erased` whole-function CFG functionalization into `wpFnTerm`. -/
theorem wpFnTerm_of_evalFuncCfg {A : V4Arch SepProp} [hRaw : HasArm64Raw A]
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {slotMap : BlockId → List (Option Nat)} {fuel : Nat}
    {args retVals : List Val} {mem mem' : FuncMem} {F : SepProp}
    (hCheck : checkFuncFn fn = true)
    (hEval : evalFuncCfg (A.symAddr envCtx) ab (A.tlsBase cfg) fn slotMap fuel fn.entry args mem =
      some (retVals, mem'))
    (hK : (interpFuncMem arm64V4Arch.logic mem' ∗ F) ⊢ post retVals) :
    (interpFuncMem arm64V4Arch.logic mem ∗ F) ⊢
      wpFnTerm A .erased envCtx cfg fn ab post tailPost onExit args :=
  wpBlockTerm_of_evalFuncCfg hCheck hEval hK

/-- One-time `.traced` CT multi-block CFG functionalization metatheorem. -/
theorem wpTracedBlock_of_evalCtFuncCfg
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {callRec : TracedCallHandler SepProp arm64TracedArch.arch.DivW}
    {callInd : TracedCallIndEnv SepProp arm64TracedArch.arch.DivW}
    {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → List _root_.Arm64.Effect → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {slotMap : BlockId → List (Option Nat)} {fuel : Nat} {blkId : BlockId}
    {args retVals : List Val} {mem mem' : FuncMem} {tr tr' : List _root_.Arm64.Effect} {F : SepProp}
    (hCallMono : TracedCallHandlerMono arm64V4Arch.logic callRec)
    (hCheck : checkCtFuncFn fn = true)
    (hEval : evalCtFuncCfg (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
      fn slotMap fuel blkId args mem tr = some (retVals, mem', tr'))
    (hK : (interpFuncMem arm64V4Arch.logic mem' ∗ ctUnboundedCtx ∗ ditOwn .discarded true ∗ F) ⊢
      post retVals tr') :
    (interpFuncMem arm64V4Arch.logic mem ∗ ctUnboundedCtx ∗ ditOwn .discarded true ∗ F) ⊢
      wpTracedBlock arm64TracedArch envCtx cfg callRec callInd fn ab post tailPost onExit
        blkId args tr := by
  induction fuel generalizing blkId args mem tr with
  | zero => simp [evalCtFuncCfg] at hEval
  | succ n ih =>
      simp only [evalCtFuncCfg] at hEval
      cases hStep : evalCtFuncBlock (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
          fn blkId (slotMap blkId) args mem tr with
      | none => simp [hStep] at hEval
      | some triple =>
          rcases triple with ⟨out, mem1, tr1⟩
          simp only [hStep] at hEval
          have hBlkSome : ∃ blk, fn.blocks[blkId]? = some blk := by
            unfold evalCtFuncBlock at hStep
            cases hB : fn.blocks[blkId]? with
            | none => simp [hB] at hStep
            | some b => exact ⟨b, rfl⟩
          obtain ⟨blk, hBlk⟩ := hBlkSome
          refine wpTracedBlock_of_evalCtFuncBlock hCallMono (checkCtBlock_of_checkCtFuncFn hCheck hBlk) hStep ?_
          cases out with
          | ret rvs =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hEval
              rcases hEval with ⟨rfl, rfl, rfl⟩
              exact hK
          | jump nextBlk nextArgs =>
              exact ih hEval

/-- One-time `.traced` CT whole-function CFG functionalization into `wpTracedFn`. -/
theorem wpTracedFn_of_evalCtFuncCfg
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {callRec : TracedCallHandler SepProp arm64TracedArch.arch.DivW}
    {callInd : TracedCallIndEnv SepProp arm64TracedArch.arch.DivW}
    {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → List _root_.Arm64.Effect → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {slotMap : BlockId → List (Option Nat)} {fuel : Nat}
    {args retVals : List Val} {mem mem' : FuncMem} {tr tr' : List _root_.Arm64.Effect} {F : SepProp}
    (hCallMono : TracedCallHandlerMono arm64V4Arch.logic callRec)
    (hCheck : checkCtFuncFn fn = true)
    (hEval : evalCtFuncCfg (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
      fn slotMap fuel fn.entry args mem tr = some (retVals, mem', tr'))
    (hK : (interpFuncMem arm64V4Arch.logic mem' ∗ ctUnboundedCtx ∗ ditOwn .discarded true ∗ F) ⊢
      post retVals tr') :
    (interpFuncMem arm64V4Arch.logic mem ∗ ctUnboundedCtx ∗ ditOwn .discarded true ∗ F) ⊢
      wpTracedFn arm64TracedArch envCtx cfg callRec callInd fn ab post tailPost onExit args tr :=
  wpTracedBlock_of_evalCtFuncCfg hCallMono hCheck hEval hK

/-! ## 2. Symbolic-`n` Pure Counted-Loop Functionalization (Total Evaluator) -/

/-- Decidably recognized pure-register self-looping basic block (`0` memory ops, total
    `evalPureTypedOps` body, conditional back-edge to `blkId` and exit edge to `exitBlk`). -/
structure PureLoopInfo where
  blk : V4Block
  tenvOut : List Ty
  condVar : VarId
  backOnTrue : Bool
  backArgs : List VarId
  exitBlk : BlockId
  exitArgs : List VarId
  deriving DecidableEq, Repr

/-- Decidable syntactic recognizer for a pure + legacy-crypto/high-mul self-looping block. -/
@[expose] def checkPureCountedLoop (fn : V4Fn) (blkId : BlockId) : Option PureLoopInfo :=
  match fn.blocks[blkId]? with
  | none => none
  | some blk =>
      match checkPureTypedOps blk.params.reverse blk.ops with
      | none => none
      | some tenvOut =>
          match blk.term with
          | .condBr cond tBlk tArgs eBlk eArgs =>
              if tBlk == blkId && eBlk != blkId then
                if checkArgTys tenvOut tArgs blk.params then
                  some ⟨blk, tenvOut, cond, true, tArgs, eBlk, eArgs⟩
                else none
              else if eBlk == blkId && tBlk != blkId then
                if checkArgTys tenvOut eArgs blk.params then
                  some ⟨blk, tenvOut, cond, false, eArgs, tBlk, tArgs⟩
                else none
              else none
          | _ => none

namespace PureLoopInfo

/-- Total pure 1-iteration body evaluator returning the exit SSA environment. -/
@[expose] def stepEnv (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (info : PureLoopInfo) (args : List Val) : List Val :=
  evalPureTypedOps symAddr ab tls info.blk.ops args.reverse

/-- Pure continuation predicate extracted from the exit SSA environment. -/
@[expose] def shouldContinue (info : PureLoopInfo) (env' : List Val) : Bool :=
  if info.backOnTrue then (envGet env' info.condVar).asBool
  else !(envGet env' info.condVar).asBool

/-- Pure back-edge arguments extracted from the exit SSA environment. -/
@[expose] def nextArgs (info : PureLoopInfo) (env' : List Val) : List Val :=
  envGetList env' info.backArgs

/-- Pure exit arguments extracted from the exit SSA environment. -/
@[expose] def exitVals (info : PureLoopInfo) (env' : List Val) : List Val :=
  envGetList env' info.exitArgs

/-- Single-pass strict step evaluator: forces `stepEnv` once into a flat cons-list in WHNF
    via `forceList` before extracting `(shouldContinue, nextArgs, exitVals)`, avoiding
    repeated re-evaluation of the loop body across back-edge and exit argument projections. -/
@[expose] def evalStep (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (info : PureLoopInfo) (args : List Val) :
    Bool × List Val × List Val :=
  forceList (info.stepEnv symAddr ab tls args) fun env' =>
    (info.shouldContinue env', info.nextArgs env', info.exitVals env')

theorem evalStep_eq (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (info : PureLoopInfo) (args : List Val) :
    info.evalStep symAddr ab tls args =
      let env' := info.stepEnv symAddr ab tls args
      (info.shouldContinue env', info.nextArgs env', info.exitVals env') := by
  simp only [evalStep, forceList_eq]

/-- Total `n`-step pure functional iterator over loop-header arguments. -/
@[expose] def iterArgs (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (info : PureLoopInfo) : Nat → List Val → List Val
  | 0, args => args
  | n + 1, args =>
      let env' := info.stepEnv symAddr ab tls args
      info.iterArgs symAddr ab tls n (info.nextArgs env')

/-- Total `(n + 1)`-iteration do-while loop output (runs `n` back-edge steps plus 1 exit step). -/
@[expose] def runN (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (info : PureLoopInfo) (n : Nat) (args : List Val) : List Val :=
  info.exitVals (info.stepEnv symAddr ab tls (info.iterArgs symAddr ab tls n args))

/-- Exact hardware effect trace emitted by `n` continuing iterations plus 1 exiting iteration of a
    `.ditSafe` pure counted loop at `blkId` (depends ONLY on `blkId`, `backOnTrue`, and `n`!). -/
@[expose] def ditSafeLoopTrace (blkId : BlockId) (backOnTrue : Bool) (n : Nat) :
    List _root_.Arm64.Effect :=
  let contBit : BitVec 64 := if backOnTrue then 1#64 else 0#64
  let exitBit : BitVec 64 := if backOnTrue then 0#64 else 1#64
  let oneCont : List _root_.Arm64.Effect :=
    [.pc (BitVec.ofNat 64 blkId), .pc (BitVec.ofNat 64 blkId), .pc contBit]
  let oneExit : List _root_.Arm64.Effect :=
    [.pc (BitVec.ofNat 64 blkId), .pc (BitVec.ofNat 64 blkId), .pc exitBit]
  (List.replicate n oneCont).flatten ++ oneExit

end PureLoopInfo

private theorem pureLoop_unpack {fn : V4Fn} {blkId : BlockId} {info : PureLoopInfo}
    (hLoop : checkPureCountedLoop fn blkId = some info) :
    fn.blocks[blkId]? = some info.blk ∧
    checkPureTypedOps info.blk.params.reverse info.blk.ops = some info.tenvOut ∧
    checkArgTys info.tenvOut info.backArgs info.blk.params = true ∧
    (if info.backOnTrue then
      info.blk.term = .condBr info.condVar blkId info.backArgs info.exitBlk info.exitArgs
     else
      info.blk.term = .condBr info.condVar info.exitBlk info.exitArgs blkId info.backArgs) := by
  unfold checkPureCountedLoop at hLoop
  cases hBlk : fn.blocks[blkId]? with
  | none => simp [hBlk] at hLoop
  | some blk =>
      simp only [hBlk] at hLoop
      cases hChk : checkPureTypedOps blk.params.reverse blk.ops with
      | none => simp [hChk] at hLoop
      | some tenvOut =>
          simp only [hChk] at hLoop
          cases hTerm : blk.term with
          | condBr cond tBlk tArgs eBlk eArgs =>
              simp only [hTerm] at hLoop
              split at hLoop
              · rename_i hT
                simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hT
                split at hLoop
                · rename_i hArg
                  simp only [Option.some.injEq] at hLoop
                  subst hLoop
                  exact ⟨rfl, hChk, hArg, by simp [hTerm, hT.1]⟩
                · cases hLoop
              · split at hLoop
                · rename_i hE
                  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hE
                  split at hLoop
                  · rename_i hArg
                    simp only [Option.some.injEq] at hLoop
                    subst hLoop
                    exact ⟨rfl, hChk, hArg, by simp [hTerm, hE.1]⟩
                  · cases hLoop
                · cases hLoop
          | _ => simp [hTerm] at hLoop

private theorem envGetList_tys_of_checkArgTys_local {env : List Val} {tenv : List Ty}
    {args : List VarId} {expected : List Ty}
    (hTys : valsHaveTys env tenv) (hChk : checkArgTys tenv args expected = true) :
    (envGetList env args).map Val.ty = expected := by
  induction args generalizing expected with
  | nil =>
      cases expected with
      | nil => rfl
      | cons _ _ => simp [checkArgTys] at hChk
  | cons a rest ih =>
      cases expected with
      | nil => simp [checkArgTys] at hChk
      | cons ty tys =>
          simp only [checkArgTys, List.length_cons, Nat.succ.injEq, List.zip_cons_cons,
            List.all_cons, Bool.and_eq_true, beq_iff_eq, tyEnvGet?] at hChk
          rcases hChk with ⟨hLenRest, hHead, hTail⟩
          have hSub : checkArgTys tenv rest tys = true := by
            simp only [checkArgTys, Bool.and_eq_true, beq_iff_eq]; exact ⟨hLenRest, hTail⟩
          cases hGet : tenv[a]? with
          | none => simp [hGet] at hHead
          | some ty' =>
              simp only [hGet, Option.some.injEq] at hHead
              subst hHead
              have hLt : a < env.length := by
                have hLen : env.length = tenv.length := by
                  rw [← List.length_map (f := Val.ty), hTys]
                rcases List.getElem?_eq_some_iff.mp hGet with ⟨hL, _⟩
                rw [hLen]; exact hL
              have hEnvTy : (envGet env a).ty = ty' := by
                have hMap := congrArg (fun l => l[a]?) hTys
                simp only [List.getElem?_map, List.getElem?_eq_getElem hLt, Option.map_some, hGet,
                  Option.some.injEq] at hMap
                simpa [envGet, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hLt] using hMap
              simp only [envGetList, List.map_cons, hEnvTy, ih hSub]

private theorem pureLoop_step_tys {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {fn : V4Fn} {blkId : BlockId} {info : PureLoopInfo} {args : List Val}
    (hLoop : checkPureCountedLoop fn blkId = some info)
    (hTys : valsHaveTys args info.blk.params) :
    valsHaveTys (info.nextArgs (info.stepEnv symAddr ab tls args)) info.blk.params := by
  obtain ⟨_, hChk, hArgChk, _⟩ := pureLoop_unpack hLoop
  have hRev : valsHaveTys args.reverse info.blk.params.reverse := by
    unfold valsHaveTys at hTys ⊢; rw [List.map_reverse, hTys]
  obtain ⟨_, _, hOutTys⟩ := evalPureOps_eq_evalPureTypedOps symAddr ab tls hChk hRev
  unfold PureLoopInfo.nextArgs PureLoopInfo.stepEnv valsHaveTys
  exact envGetList_tys_of_checkArgTys_local hOutTys hArgChk

/-- One-time Symbolic-`n` Pure Counted-Loop Functionalization Metatheorem (invariant form):
    discharges a pure/crypto/high-mul self-looping block of arbitrary symbolic trip count `n + 1`
    using a purely mathematical loop invariant `Inv : Nat → List Val → Prop` (zero SL or
    `wpBlockTerm` induction in the caller!). -/
theorem wpBlockTerm_of_pureCountedLoop {A : V4Arch SepProp} [hRaw : HasArm64Raw A]
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {blkId : BlockId} {info : PureLoopInfo} {P : SepProp}
    (hLoop : checkPureCountedLoop fn blkId = some info)
    (Inv : Nat → List Val → Prop)
    (hStep : ∀ k args, Inv (k + 1) args →
      let env' := info.stepEnv (A.symAddr envCtx) ab (A.tlsBase cfg) args
      info.shouldContinue env' = true ∧ Inv k (info.nextArgs env'))
    (hDone : ∀ args, Inv 0 args →
      let env' := info.stepEnv (A.symAddr envCtx) ab (A.tlsBase cfg) args
      info.shouldContinue env' = false)
    (hExit : ∀ finalArgs, Inv 0 finalArgs →
      let env' := info.stepEnv (A.symAddr envCtx) ab (A.tlsBase cfg) finalArgs
      P ⊢ wpBlockTerm A .erased envCtx cfg fn ab post tailPost onExit info.exitBlk (info.exitVals env'))
    (n : Nat) (initArgs : List Val)
    (hTys : valsHaveTys initArgs info.blk.params)
    (hInit : Inv n initArgs) :
    P ⊢ wpBlockTerm A .erased envCtx cfg fn ab post tailPost onExit blkId initArgs := by
  obtain ⟨hBlk, hChk, _, hTermEq⟩ := pureLoop_unpack hLoop
  induction n generalizing initArgs with
  | zero =>
      refine wpBlockTerm_of_pureTypedBlock hBlk hChk hTys ?_
      have hC := hDone initArgs hInit
      have hEx := hExit initArgs hInit
      cases hDir : info.backOnTrue with
      | true =>
          simp only [hDir, ↓reduceIte] at hTermEq
          simp only [PureLoopInfo.shouldContinue, PureLoopInfo.stepEnv, envGet,
            List.getD_eq_getElem?_getD, hDir, ↓reduceIte] at hC
          rw [hTermEq]
          exact wpTerm_of_evalFuncTerm (out := .jump info.exitBlk (info.exitVals _))
            (by simp [evalFuncTerm, PureLoopInfo.stepEnv, PureLoopInfo.exitVals, envGet,
              List.getD_eq_getElem?_getD, hC]) hEx
      | false =>
          simp only [hDir, Bool.false_eq_true, ↓reduceIte] at hTermEq
          simp only [PureLoopInfo.shouldContinue, PureLoopInfo.stepEnv, envGet,
            List.getD_eq_getElem?_getD, hDir, Bool.false_eq_true, ↓reduceIte,
            Bool.not_eq_false'] at hC
          rw [hTermEq]
          exact wpTerm_of_evalFuncTerm (out := .jump info.exitBlk (info.exitVals _))
            (by simp [evalFuncTerm, PureLoopInfo.stepEnv, PureLoopInfo.exitVals, envGet,
              List.getD_eq_getElem?_getD, hC]) hEx
  | succ k ih =>
      refine wpBlockTerm_of_pureTypedBlock hBlk hChk hTys ?_
      obtain ⟨hC, hNextInv⟩ := hStep k initArgs hInit
      have hNextTys := pureLoop_step_tys (symAddr := A.symAddr envCtx) (ab := ab)
        (tls := A.tlsBase cfg) hLoop hTys
      have hRec := ih _ hNextTys hNextInv
      cases hDir : info.backOnTrue with
      | true =>
          simp only [hDir, ↓reduceIte] at hTermEq
          simp only [PureLoopInfo.shouldContinue, PureLoopInfo.stepEnv, envGet,
            List.getD_eq_getElem?_getD, hDir, ↓reduceIte] at hC
          rw [hTermEq]
          exact wpTerm_of_evalFuncTerm (out := .jump blkId (info.nextArgs _))
            (by simp [evalFuncTerm, PureLoopInfo.stepEnv, PureLoopInfo.nextArgs, envGet,
              List.getD_eq_getElem?_getD, hC]) hRec
      | false =>
          simp only [hDir, Bool.false_eq_true, ↓reduceIte] at hTermEq
          simp only [PureLoopInfo.shouldContinue, PureLoopInfo.stepEnv, envGet,
            List.getD_eq_getElem?_getD, hDir, Bool.false_eq_true, ↓reduceIte,
            Bool.not_eq_true'] at hC
          rw [hTermEq]
          exact wpTerm_of_evalFuncTerm (out := .jump blkId (info.nextArgs _))
            (by simp [evalFuncTerm, PureLoopInfo.stepEnv, PureLoopInfo.nextArgs, envGet,
              List.getD_eq_getElem?_getD, hC]) hRec

/-- Direct iteration form of `wpBlockTerm_of_pureCountedLoop`: lifts a symbolic `n + 1`-iteration
    pure counted loop directly to `info.runN ... n initArgs` with zero explicit loop invariant! -/
theorem wpBlockTerm_of_pureCountedLoop_iter {A : V4Arch SepProp} [hRaw : HasArm64Raw A]
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {blkId : BlockId} {info : PureLoopInfo} {P : SepProp}
    (hLoop : checkPureCountedLoop fn blkId = some info)
    (n : Nat) (initArgs : List Val)
    (hTys : valsHaveTys initArgs info.blk.params)
    (hCont : ∀ j, j < n →
      info.shouldContinue (info.stepEnv (A.symAddr envCtx) ab (A.tlsBase cfg)
        (info.iterArgs (A.symAddr envCtx) ab (A.tlsBase cfg) j initArgs)) = true)
    (hStop : info.shouldContinue (info.stepEnv (A.symAddr envCtx) ab (A.tlsBase cfg)
        (info.iterArgs (A.symAddr envCtx) ab (A.tlsBase cfg) n initArgs)) = false)
    (hExit : P ⊢ wpBlockTerm A .erased envCtx cfg fn ab post tailPost onExit info.exitBlk
      (info.runN (A.symAddr envCtx) ab (A.tlsBase cfg) n initArgs)) :
    P ⊢ wpBlockTerm A .erased envCtx cfg fn ab post tailPost onExit blkId initArgs := by
  let sym := A.symAddr envCtx
  let tls := A.tlsBase cfg
  have hShift : ∀ (k : Nat) (args : List Val),
      info.iterArgs sym ab tls (k + 1) args =
        info.iterArgs sym ab tls k (info.nextArgs (info.stepEnv sym ab tls args)) := fun _ _ => rfl
  let Inv : Nat → List Val → Prop := fun rem cur =>
    rem ≤ n ∧ cur = info.iterArgs sym ab tls (n - rem) initArgs
  refine wpBlockTerm_of_pureCountedLoop hLoop Inv ?_ ?_ ?_ n initArgs hTys ⟨Nat.le_refl n, by simp [PureLoopInfo.iterArgs]⟩
  · intro k args ⟨hLe, hEq⟩
    subst hEq
    have hLt : n - (k + 1) < n := by omega
    refine ⟨hCont (n - (k + 1)) hLt, by omega, ?_⟩
    have hIdx : n - k = (n - (k + 1)) + 1 := by omega
    rw [hIdx]
    have hStepIter : ∀ (j : Nat) (cur : List Val),
        info.nextArgs (info.stepEnv sym ab tls (info.iterArgs sym ab tls j cur)) =
          info.iterArgs sym ab tls (j + 1) cur := by
      intro j
      induction j with
      | zero => intro cur; rfl
      | succ m ih => intro cur; exact ih _
    exact hStepIter (n - (k + 1)) initArgs
  · intro args ⟨_, hEq⟩
    subst hEq
    simpa using hStop
  · intro finalArgs ⟨_, hEq⟩
    subst hEq
    simpa [PureLoopInfo.runN] using hExit

private theorem evalCtPureOps_of_ditSafeTyped
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    {ops : List Op} {tenv tenv' : List Ty} {env : List Val}
    (hChk : checkPureTypedOps tenv ops = some tenv')
    (hDit : checkDitSafePureOps ops = true)
    (hTys : valsHaveTys env tenv) (mem : FuncMem) (tr : List _root_.Arm64.Effect) :
    checkCtFuncOps ops = true ∧
    evalCtFuncOps symAddr ab tls ops [] env mem tr =
      some (evalPureTypedOps symAddr ab tls ops env, mem, tr) := by
  induction ops generalizing tenv env with
  | nil => exact ⟨rfl, rfl⟩
  | cons op rest ih =>
      simp only [checkDitSafePureOps, List.all_cons, Bool.and_eq_true] at hDit
      rcases hDit with ⟨hOpDit, hRestDit⟩
      cases op with
      | pure pop args =>
          simp only [checkPureTypedOps] at hChk
          have hTys' : valsHaveTys (evalCorePureOp symAddr ab tls pop (envGetList env args) :: env)
              (pop.sig.2 :: tenv) := by
            unfold valsHaveTys at hTys ⊢
            simp only [List.map_cons, evalCorePureOp_ty, hTys]
          obtain ⟨hRestCt, hRestEv⟩ := ih hChk hRestDit hTys'
          cases pop with
          | bin bop w =>
              simp only [checkDitSafePureOp, Bool.not_eq_true'] at hOpDit
              refine ⟨by simp only [checkCtFuncOps, checkCtFuncOp, List.all_cons, Bool.and_eq_true, hOpDit, Bool.not_false]; exact ⟨trivial, hRestCt⟩, ?_⟩
              simpa [evalCtFuncOps, evalCtFuncOp, evalPureTypedOps, hOpDit] using hRestEv
          | _ =>
              refine ⟨by simp only [checkCtFuncOps, checkCtFuncOp, List.all_cons, Bool.true_and]; exact hRestCt, ?_⟩
              simpa [evalCtFuncOps, evalCtFuncOp, evalPureTypedOps] using hRestEv
      | isaRaw id args =>
          simp only [checkPureTypedOps] at hChk
          simp only [checkDitSafePureOp] at hOpDit
          obtain ⟨retTysD, hTabD, hNe⟩ := arm64RawTable_of_isDitSafeDetArm64Raw hOpDit
          cases hSig : arm64LegacyRawSig id with
          | none => simp [hSig] at hChk
          | some pair =>
              rcases pair with ⟨inTys, retTys⟩
              simp only [hSig] at hChk
              split at hChk
              · rename_i hArgTys
                have hOneChk : checkPureTypedOps tenv [.isaRaw id args] = some (retTys.reverse ++ tenv) := by
                  simp [checkPureTypedOps, hSig, hArgTys]
                obtain ⟨_, hOneEv, hTys'⟩ := evalPureOps_eq_evalPureTypedOps symAddr ab tls hOneChk hTys
                simp only [evalPureOps, evalPureOp, evalPureTypedOps] at hOneEv
                have hEv : arm64RawDetEval id (envGetList env args) =
                    some (arm64LegacyRawEvalTotal id (envGetList env args)) := by
                  cases hD : arm64RawDetEval id (envGetList env args) with
                  | none => simp [hD] at hOneEv
                  | some outs =>
                      simp only [hD, Option.some.injEq] at hOneEv
                      have hRevEq : outs.reverse = (arm64LegacyRawEvalTotal id (envGetList env args)).reverse :=
                        List.append_cancel_right hOneEv
                      have hOutsEq : outs = arm64LegacyRawEvalTotal id (envGetList env args) := by
                        simpa using congrArg List.reverse hRevEq
                      simp [hOutsEq]
                obtain ⟨hRestCt, hRestEv⟩ := ih hChk hRestDit hTys'
                have hTrRaw : isTracedDetArm64Raw id = true := by
                  unfold isTracedDetArm64Raw; simp [hTabD, hNe]
                refine ⟨by simp only [checkCtFuncOps, checkCtFuncOp, List.all_cons, Bool.and_eq_true]; exact ⟨hTrRaw, hRestCt⟩, ?_⟩
                simpa [evalCtFuncOps, evalCtFuncOp, evalPureTypedOps, hTabD, hEv, hNe] using hRestEv
              · cases hChk
      | _ => simp [checkPureTypedOps] at hChk

/-- One-time `.traced` Constant-Time Pure Counted-Loop Metatheorem:
    proves that a `.ditSafe` pure counted loop running for `n + 1` iterations produces BOTH
    the exact pure output state AND the exact secret-independent trace
    `PureLoopInfo.ditSafeLoopTrace blkId info.backOnTrue n` (depending ONLY on `n`!). -/
theorem wpTracedBlock_of_ditSafePureCountedLoop
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {callRec : TracedCallHandler SepProp arm64TracedArch.arch.DivW}
    {callInd : TracedCallIndEnv SepProp arm64TracedArch.arch.DivW}
    {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → List _root_.Arm64.Effect → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {blkId : BlockId} {info : PureLoopInfo} {F : SepProp}
    (hCallMono : TracedCallHandlerMono arm64V4Arch.logic callRec)
    (hLoop : checkPureCountedLoop fn blkId = some info)
    (hDit : checkDitSafePureOps info.blk.ops = true)
    (Inv : Nat → List Val → Prop)
    (hStep : ∀ k args, Inv (k + 1) args →
      let env' := info.stepEnv (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg) args
      info.shouldContinue env' = true ∧ Inv k (info.nextArgs env'))
    (hDone : ∀ args, Inv 0 args →
      let env' := info.stepEnv (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg) args
      info.shouldContinue env' = false)
    (n : Nat) (initArgs : List Val) (tr : List _root_.Arm64.Effect)
    (hTys : valsHaveTys initArgs info.blk.params)
    (hInit : Inv n initArgs)
    (hExit : ∀ finalArgs, Inv 0 finalArgs →
      let env' := info.stepEnv (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg) finalArgs
      (ditOwn .discarded true ∗ F) ⊢
        wpTracedBlock arm64TracedArch envCtx cfg callRec callInd fn ab post tailPost onExit
          info.exitBlk (info.exitVals env')
          (tr ++ PureLoopInfo.ditSafeLoopTrace blkId info.backOnTrue n)) :
    (ditOwn .discarded true ∗ F) ⊢
      wpTracedBlock arm64TracedArch envCtx cfg callRec callInd fn ab post tailPost onExit
        blkId initArgs tr := by
  obtain ⟨hBlk, hChk, _, hTermEq⟩ := pureLoop_unpack hLoop
  induction n generalizing initArgs tr with
  | zero =>
      refine wpTracedBlock_of_ditSafePureTypedBlock hCallMono hBlk hChk hDit hTys ?_
      have hC := hDone initArgs hInit
      have hEx := hExit initArgs hInit
      have hTrEq : tr ++ PureLoopInfo.ditSafeLoopTrace blkId info.backOnTrue 0 =
          (tr ++ [.pc (BitVec.ofNat 64 blkId)]) ++
          [.pc (BitVec.ofNat 64 blkId), .pc (if info.backOnTrue then 0#64 else 1#64)] := by
        simp [PureLoopInfo.ditSafeLoopTrace, List.append_assoc]
      cases hDir : info.backOnTrue with
      | true =>
          simp only [hDir, ↓reduceIte] at hTermEq
          simp only [PureLoopInfo.shouldContinue, PureLoopInfo.stepEnv, envGet,
            List.getD_eq_getElem?_getD, hDir, ↓reduceIte] at hC
          rw [hTermEq]
          exact wpTracedTerm_of_evalCtFuncTerm_dit
            (out := .jump info.exitBlk (info.exitVals _))
            (tr' := tr ++ PureLoopInfo.ditSafeLoopTrace blkId info.backOnTrue 0)
            (hNoSwitch := trivial)
            (by rw [hTrEq]; simp [evalCtFuncTerm, PureLoopInfo.stepEnv, PureLoopInfo.exitVals,
              envGet, List.getD_eq_getElem?_getD, hC, hDir]; exact List.append_assoc _ _ _) hEx
      | false =>
          simp only [hDir, Bool.false_eq_true, ↓reduceIte] at hTermEq
          simp only [PureLoopInfo.shouldContinue, PureLoopInfo.stepEnv, envGet,
            List.getD_eq_getElem?_getD, hDir, Bool.false_eq_true, ↓reduceIte,
            Bool.not_eq_false'] at hC
          rw [hTermEq]
          exact wpTracedTerm_of_evalCtFuncTerm_dit
            (out := .jump info.exitBlk (info.exitVals _))
            (tr' := tr ++ PureLoopInfo.ditSafeLoopTrace blkId info.backOnTrue 0)
            (hNoSwitch := trivial)
            (by rw [hTrEq]; simp [evalCtFuncTerm, PureLoopInfo.stepEnv, PureLoopInfo.exitVals,
              envGet, List.getD_eq_getElem?_getD, hC, hDir]; exact List.append_assoc _ _ _) hEx
  | succ k ih =>
      refine wpTracedBlock_of_ditSafePureTypedBlock hCallMono hBlk hChk hDit hTys ?_
      obtain ⟨hC, hNextInv⟩ := hStep k initArgs hInit
      have hNextTys := pureLoop_step_tys (symAddr := arm64V4Arch.symAddr envCtx) (ab := ab)
        (tls := arm64V4Arch.tlsBase cfg) hLoop hTys
      let tr1 := (tr ++ [.pc (BitVec.ofNat 64 blkId)]) ++
        [.pc (BitVec.ofNat 64 blkId), .pc (if info.backOnTrue then 1#64 else 0#64)]
      have hTrStep : tr1 ++ PureLoopInfo.ditSafeLoopTrace blkId info.backOnTrue k =
          tr ++ PureLoopInfo.ditSafeLoopTrace blkId info.backOnTrue (k + 1) := by
        simp [tr1, PureLoopInfo.ditSafeLoopTrace, List.replicate_succ, List.append_assoc]
      have hRec := ih _ tr1 hNextTys hNextInv (fun finalArgs hF => by rw [hTrStep]; exact hExit finalArgs hF)
      cases hDir : info.backOnTrue with
      | true =>
          simp only [hDir, ↓reduceIte] at hTermEq
          simp only [PureLoopInfo.shouldContinue, PureLoopInfo.stepEnv, envGet,
            List.getD_eq_getElem?_getD, hDir, ↓reduceIte] at hC
          rw [hTermEq]
          exact wpTracedTerm_of_evalCtFuncTerm_dit
            (out := .jump blkId (info.nextArgs _)) (tr' := tr1) (hNoSwitch := trivial)
            (by simp [tr1, evalCtFuncTerm, PureLoopInfo.stepEnv, PureLoopInfo.nextArgs,
              envGet, List.getD_eq_getElem?_getD, hC, hDir]; exact List.append_assoc _ _ _) hRec
      | false =>
          simp only [hDir, Bool.false_eq_true, ↓reduceIte] at hTermEq
          simp only [PureLoopInfo.shouldContinue, PureLoopInfo.stepEnv, envGet,
            List.getD_eq_getElem?_getD, hDir, Bool.false_eq_true, ↓reduceIte,
            Bool.not_eq_true'] at hC
          rw [hTermEq]
          exact wpTracedTerm_of_evalCtFuncTerm_dit
            (out := .jump blkId (info.nextArgs _)) (tr' := tr1) (hNoSwitch := trivial)
            (by simp [tr1, evalCtFuncTerm, PureLoopInfo.stepEnv, PureLoopInfo.nextArgs,
              envGet, List.getD_eq_getElem?_getD, hC, hDir]; exact List.append_assoc _ _ _) hRec

/-! ## 3. Symbolic-`n` Memory + SIMD Counted-Loop Functionalization (`FuncMem`) -/

/-- One-time Symbolic-`n` Memory + SIMD Counted-Loop Metatheorem (supports early-exit loops too!):
    lifts any memory-mutating counted loop whose single-iteration body is certified by
    `evalFuncBlock` directly to a pure invariant `Inv : Nat → List Val → FuncMem → Prop` with
    zero separation logic inside the loop. -/
theorem wpBlockTerm_of_funcCountedLoop {A : V4Arch SepProp} [hRaw : HasArm64Raw A]
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {blkId : BlockId} {slots : List (Option Nat)} {F : SepProp}
    (hCheck : (fn.blocks[blkId]?.map checkFuncBlock).getD false = true)
    (Inv : Nat → List Val → FuncMem → Prop)
    (hStep : ∀ k args mem, Inv (k + 1) args mem →
      ∃ out mem',
        evalFuncBlock (A.symAddr envCtx) ab (A.tlsBase cfg) fn blkId slots args mem = some (out, mem') ∧
        match out with
        | .jump tgt nextArgs =>
            if tgt = blkId then Inv k nextArgs mem'
            else (interpFuncMem arm64V4Arch.logic mem' ∗ F) ⊢
              wpBlockTerm A .erased envCtx cfg fn ab post tailPost onExit tgt nextArgs
        | .ret retVals =>
            (interpFuncMem arm64V4Arch.logic mem' ∗ F) ⊢ post retVals)
    (hZero : ∀ args mem, Inv 0 args mem →
      ∃ out mem',
        evalFuncBlock (A.symAddr envCtx) ab (A.tlsBase cfg) fn blkId slots args mem = some (out, mem') ∧
        match out with
        | .jump tgt nextArgs =>
            tgt ≠ blkId ∧
            ((interpFuncMem arm64V4Arch.logic mem' ∗ F) ⊢
              wpBlockTerm A .erased envCtx cfg fn ab post tailPost onExit tgt nextArgs)
        | .ret retVals =>
            (interpFuncMem arm64V4Arch.logic mem' ∗ F) ⊢ post retVals)
    (n : Nat) (args : List Val) (mem : FuncMem) (hInit : Inv n args mem) :
    (interpFuncMem arm64V4Arch.logic mem ∗ F) ⊢
      wpBlockTerm A .erased envCtx cfg fn ab post tailPost onExit blkId args := by
  induction n generalizing args mem with
  | zero =>
      obtain ⟨out, mem', hEv, hOut⟩ := hZero args mem hInit
      refine wpBlockTerm_of_evalFuncBlock hCheck hEv ?_
      cases out with
      | ret rvs => exact hOut
      | jump tgt nextArgs => exact hOut.2
  | succ k ih =>
      obtain ⟨out, mem', hEv, hOut⟩ := hStep k args mem hInit
      refine wpBlockTerm_of_evalFuncBlock hCheck hEv ?_
      cases out with
      | ret rvs => exact hOut
      | jump tgt nextArgs =>
          dsimp only [] at hOut
          split at hOut
          · rename_i hEq; subst hEq; exact ih nextArgs mem' hOut
          · exact hOut

/-- One-time `.traced` CT Symbolic-`n` Memory + SIMD Counted-Loop Metatheorem. -/
theorem wpTracedBlock_of_ctFuncCountedLoop
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {callRec : TracedCallHandler SepProp arm64TracedArch.arch.DivW}
    {callInd : TracedCallIndEnv SepProp arm64TracedArch.arch.DivW}
    {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → List _root_.Arm64.Effect → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {blkId : BlockId} {slots : List (Option Nat)} {F : SepProp}
    (hCallMono : TracedCallHandlerMono arm64V4Arch.logic callRec)
    (hCheck : (fn.blocks[blkId]?.map checkCtFuncBlock).getD false = true)
    (Inv : Nat → List Val → FuncMem → List _root_.Arm64.Effect → Prop)
    (hStep : ∀ k args mem tr, Inv (k + 1) args mem tr →
      ∃ out mem' tr',
        evalCtFuncBlock (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
          fn blkId slots args mem tr = some (out, mem', tr') ∧
        match out with
        | .jump tgt nextArgs =>
            if tgt = blkId then Inv k nextArgs mem' tr'
            else (interpFuncMem arm64V4Arch.logic mem' ∗ ctUnboundedCtx ∗ ditOwn .discarded true ∗ F) ⊢
              wpTracedBlock arm64TracedArch envCtx cfg callRec callInd fn ab post tailPost onExit
                tgt nextArgs tr'
        | .ret retVals =>
            (interpFuncMem arm64V4Arch.logic mem' ∗ ctUnboundedCtx ∗ ditOwn .discarded true ∗ F) ⊢
              post retVals tr')
    (hZero : ∀ args mem tr, Inv 0 args mem tr →
      ∃ out mem' tr',
        evalCtFuncBlock (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
          fn blkId slots args mem tr = some (out, mem', tr') ∧
        match out with
        | .jump tgt nextArgs =>
            tgt ≠ blkId ∧
            ((interpFuncMem arm64V4Arch.logic mem' ∗ ctUnboundedCtx ∗ ditOwn .discarded true ∗ F) ⊢
              wpTracedBlock arm64TracedArch envCtx cfg callRec callInd fn ab post tailPost onExit
                tgt nextArgs tr')
        | .ret retVals =>
            (interpFuncMem arm64V4Arch.logic mem' ∗ ctUnboundedCtx ∗ ditOwn .discarded true ∗ F) ⊢
              post retVals tr')
    (n : Nat) (args : List Val) (mem : FuncMem) (tr : List _root_.Arm64.Effect)
    (hInit : Inv n args mem tr) :
    (interpFuncMem arm64V4Arch.logic mem ∗ ctUnboundedCtx ∗ ditOwn .discarded true ∗ F) ⊢
      wpTracedBlock arm64TracedArch envCtx cfg callRec callInd fn ab post tailPost onExit
        blkId args tr := by
  induction n generalizing args mem tr with
  | zero =>
      obtain ⟨out, mem', tr', hEv, hOut⟩ := hZero args mem tr hInit
      refine wpTracedBlock_of_evalCtFuncBlock hCallMono hCheck hEv ?_
      cases out with
      | ret rvs => exact hOut
      | jump tgt nextArgs => exact hOut.2
  | succ k ih =>
      obtain ⟨out, mem', tr', hEv, hOut⟩ := hStep k args mem tr hInit
      refine wpTracedBlock_of_evalCtFuncBlock hCallMono hCheck hEv ?_
      cases out with
      | ret rvs => exact hOut
      | jump tgt nextArgs =>
          dsimp only [] at hOut
          split at hOut
          · rename_i hEq; subst hEq; exact ih nextArgs mem' tr' hOut
          · exact hOut

/-! ## 4. Affine Countdown Counter Helper Lemmas -/

/-- Standard 32-bit affine countdown helper: if `cnt.toNat = k + 2`, then `(cnt - 1#32).toNat = k + 1`
    and `!(cnt - 1#32 == 0#32) = true`. -/
theorem affineCountdown32_step {cnt : BitVec 32} {k : Nat} (h : cnt.toNat = k + 2) :
    (cnt - 1#32).toNat = k + 1 ∧ (!(cnt - 1#32 == 0#32)) = true := by
  have hLe : (1#32 : BitVec 32) ≤ cnt := BitVec.le_def.mpr (by change 1 ≤ cnt.toNat; omega)
  have hSub : (cnt - 1#32).toNat = k + 1 := by
    rw [BitVec.toNat_sub_of_le hLe]; change cnt.toNat - 1 = k + 1; omega
  refine ⟨hSub, ?_⟩
  simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
  intro hEq
  have := congrArg BitVec.toNat hEq
  simp [hSub] at this

/-- Standard 32-bit affine countdown termination: if `cnt.toNat = 1`, then `!(cnt - 1#32 == 0#32) = false`. -/
theorem affineCountdown32_done {cnt : BitVec 32} (h : cnt.toNat = 1) :
    (!(cnt - 1#32 == 0#32)) = false := by
  have h1 : cnt = 1#32 := BitVec.eq_of_toNat_eq (by simpa using h)
  simp [h1]

/-- Standard 64-bit affine countdown helper: if `cnt.toNat = k + 2`, then `(cnt - 1#64).toNat = k + 1`
    and `!(cnt - 1#64 == 0#64) = true`. -/
theorem affineCountdown64_step {cnt : BitVec 64} {k : Nat} (h : cnt.toNat = k + 2) :
    (cnt - 1#64).toNat = k + 1 ∧ (!(cnt - 1#64 == 0#64)) = true := by
  have hLe : (1#64 : BitVec 64) ≤ cnt := BitVec.le_def.mpr (by change 1 ≤ cnt.toNat; omega)
  have hSub : (cnt - 1#64).toNat = k + 1 := by
    rw [BitVec.toNat_sub_of_le hLe]; change cnt.toNat - 1 = k + 1; omega
  refine ⟨hSub, ?_⟩
  simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
  intro hEq
  have := congrArg BitVec.toNat hEq
  simp [hSub] at this

/-- Standard 64-bit affine countdown termination: if `cnt.toNat = 1`, then `!(cnt - 1#64 == 0#64) = false`. -/
theorem affineCountdown64_done {cnt : BitVec 64} (h : cnt.toNat = 1) :
    (!(cnt - 1#64 == 0#64)) = false := by
  have h1 : cnt = 1#64 := BitVec.eq_of_toNat_eq (by simpa using h)
  simp [h1]

end

end ProofLib.Arm64.V5
