/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import ProofLib.Core.V5.MidProg.Rules
public import ProofLib.Core.V5.MidProg.Tactics
public import ProofLib.Core.V5.CorePureEval

/-!
# Trace-Threaded V5 Constant-Time WP Semantics, Stepping Rules, & Tactics (`ProofLib.Core.V5.MidProg.TracedRules`)

- **Layer / Role**: ISA-agnostic constant-time verification core (`prooflib-core`, `Role::Proof`,
  ZERO target-ISA imports, ZERO TCB edits).
- **Soundness Design**:
  Every IR leakage event (`blockEntry`, `branch`, `switchArm`, `memRead`, `memWrite`, `divOp`,
  `indTarget`, `rawInputs`, `syscallObs`) explicitly advances the running concrete effect trace
  `tr : List (AsmCore.Effect T.arch.DivW)` via `T.leakToEffects?` while consuming `T.leakRes ev`,
  and `.rawVarTime _` fails closed to `⌜False⌝`. Consequently, secret-dependent branches,
  switches, memory addresses, divisions, or `.leakInputs` operands produce distinct traces `tr`
  and can never satisfy a secret-independent constant-time trace delta.
- **Exports**:
  1. **Carriers**: `TracedArch`, `V4TracedCallSpec`, `TracedCallHandler`, `TracedCallEnv`,
     `TracedCallIndEnv`, `effStep`.
  2. **Trace-Threaded WP**: `wpTracedOp`, `wpTracedOps`, `wpTracedTerm`, `wpTracedBlockStep`,
     `wpTracedBlock`, `wpTracedFn`, monotonicity, `wpTracedOps_append`,
     left frame rules, `wpTracedBlock_elim`, and strong `Nat` loop induction
     (`wpTracedBlock_loop_gen`).
  3. **Multi-Function `MidProg` Traced Calls**: `wpTracedProgCallStep`, `wpTracedProgCall`,
     `wpTracedProgCall_unfold`, `wpTracedProgCall_ind`, `wpTracedProgCall_mono`,
     `wpTracedProgCall_enter`, `wpTracedProgCall_enter_noAllocas`, `wpTracedProgOps_call`.
  4. **Stepping Rules**: pure non-div, loads/stores (exact and slice), `isaRaw` (`.ditSafe`,
     `.leakInputs`, fail-closed `.varTime`), and terminators (`br`, `condBr`, `ret`).
  5. **Tactics**: `O(N)` `CorePureEval`-backed `traced_pure`, `traced_pure_n`, `traced_nil`,
     `traced_br`, `traced_ret`.
-/

set_option autoImplicit false

public section

namespace ProofLib.Core.V5

open AtomSep
open AtomSep.IPM
open ProofLib.V4

/-! ## 1. `TracedArch`, `V4TracedCallSpec`, & `effStep` -/

/-- Architecture carrier for trace-threaded V5 constant-time weakest preconditions.
    Pairs a `V4Arch Prop_` with its exact `LeakEvent` effect translator `leakToEffects?`
    (returning `none` on fail-closed `.rawVarTime _`) and per-event separation-logic resource
    obligation `leakRes` (e.g. `memCredits` + `ditOwn`). Linkage to hardware `ctTraceOwn` is
    discharged at the target-ISA lowering boundary. -/
structure TracedArch (Prop_ : Type) where
  arch : V4Arch Prop_
  leakToEffects? : LeakEvent → Option (List (AsmCore.Effect arch.DivW))
  leakRes : LeakEvent → Prop_
  varTime_none : ∀ id : RawId, leakToEffects? (.rawVarTime id) = none

/-- Trace-threaded call specification for external or modular callees: given call arguments `args`,
    requires `pre args` and produces `post args rets delta`, where `delta` is the exact
    `List (AsmCore.Effect DivW)` emitted by the callee execution. -/
structure V4TracedCallSpec (Prop_ DivW : Type) where
  cc : CallConvId
  pre : List Val → Prop_
  post : List Val → List Val → List (AsmCore.Effect DivW) → Prop_

/-- Trace-threaded call handler taking `(sym, cc, args, tr, k)` and advancing `tr` to `tr'`. -/
abbrev TracedCallHandler (Prop_ DivW : Type) : Type :=
  SymId → CallConvId → List Val → List (AsmCore.Effect DivW) →
    (List Val → List (AsmCore.Effect DivW) → Prop_) → Prop_

/-- Pointwise entailment ordering on `TracedCallHandler` (used for Knaster-Tarski LFP). -/
@[expose] def TracedCallHandlerLe {Prop_ DivW : Type} (L : IpmLogic Prop_)
    (h1 h2 : TracedCallHandler Prop_ DivW) : Prop :=
  ∀ sym cc args tr k, L.Entails (h1 sym cc args tr k) (h2 sym cc args tr k)

/-- Direct external call environment for trace-threaded V5 proofs. -/
abbrev TracedCallEnv (Prop_ DivW : Type) : Type :=
  SymId → CallConvId → V4TracedCallSpec Prop_ DivW → Prop

/-- Indirect call environment for trace-threaded V5 proofs. -/
abbrev TracedCallIndEnv (Prop_ DivW : Type) : Type :=
  BitVec 64 → CallConvId → V4TracedCallSpec Prop_ DivW → Prop

/-- Empty direct external call environment. -/
@[expose] def TracedCallEnv.empty {Prop_ DivW : Type} : TracedCallEnv Prop_ DivW :=
  fun _ _ _ => False

/-- Empty indirect external call environment. -/
@[expose] def TracedCallIndEnv.empty {Prop_ DivW : Type} : TracedCallIndEnv Prop_ DivW :=
  fun _ _ _ => False

/-- Single leakage-event transition: fails closed to `⌜False⌝` when `T.leakToEffects? ev = none`
    (e.g. `.rawVarTime _`), and otherwise requires `T.leakRes ev` and advances `tr` to
    `tr ++ effs`. -/
@[expose] def effStep {Prop_ : Type} (T : TracedArch Prop_) (ev : LeakEvent)
    (tr : List (AsmCore.Effect T.arch.DivW))
    (K : List (AsmCore.Effect T.arch.DivW) → Prop_) : Prop_ :=
  match T.leakToEffects? ev with
  | none => T.arch.logic.pure False
  | some effs => T.arch.logic.sepConj (T.leakRes ev) (K (tr ++ effs))

/-- Monotonicity of `effStep` in its trace continuation `K`. -/
theorem effStep_mono {Prop_ : Type} {T : TracedArch Prop_} {ev : LeakEvent}
    {tr : List (AsmCore.Effect T.arch.DivW)}
    {K1 K2 : List (AsmCore.Effect T.arch.DivW) → Prop_}
    (h : ∀ tr', T.arch.logic.Entails (K1 tr') (K2 tr')) :
    T.arch.logic.Entails (effStep T ev tr K1) (effStep T ev tr K2) := by
  letI : IpmLogic Prop_ := T.arch.logic
  unfold effStep
  cases T.leakToEffects? ev with
  | none => exact T.arch.logic.entails_refl _
  | some effs => exact IpmLogic.sepConj_mono_right _ (h (tr ++ effs))

/-- Left frame rule pushing a resource `R` into `effStep`. -/
theorem effStep_frame_l {Prop_ : Type} {T : TracedArch Prop_} {ev : LeakEvent}
    {tr : List (AsmCore.Effect T.arch.DivW)}
    {K : List (AsmCore.Effect T.arch.DivW) → Prop_} (R : Prop_) :
    T.arch.logic.Entails (T.arch.logic.sepConj R (effStep T ev tr K))
      (effStep T ev tr fun tr' => T.arch.logic.sepConj R (K tr')) := by
  letI : IpmLogic Prop_ := T.arch.logic
  unfold effStep
  cases T.leakToEffects? ev with
  | none =>
      rw [T.arch.logic.sepConj_comm]
      exact T.arch.logic.pure_sepConj_elim_left False.elim
  | some effs =>
      rw [← T.arch.logic.sepConj_assoc, T.arch.logic.sepConj_comm R (T.leakRes ev),
        T.arch.logic.sepConj_assoc]
      exact T.arch.logic.entails_refl _

/-- Fail-closed reduction of `effStep` on any `.rawVarTime` event to `⌜False⌝`. -/
theorem effStep_rawVarTime {Prop_ : Type} (T : TracedArch Prop_) (id : RawId)
    (tr : List (AsmCore.Effect T.arch.DivW))
    (K : List (AsmCore.Effect T.arch.DivW) → Prop_) :
    effStep T (.rawVarTime id) tr K = T.arch.logic.pure False := by
  unfold effStep
  rw [T.varTime_none id]

/-! ## 2. Trace-Threaded V5 WP (`wpTracedOp`, `wpTracedOps`, `wpTracedTerm`, `wpTracedBlock`, `wpTracedFn`) -/

/-- Trace-threaded weakest precondition for a single V4 IR operation `op` executing in SSA
    environment `env` with accumulated concrete effect trace `tr`. -/
@[expose] def wpTracedOp {Prop_ : Type} (T : TracedArch Prop_)
    (envCtx : T.arch.EnvCtx) (cfg : T.arch.CallCfg)
    (callRec : TracedCallHandler Prop_ T.arch.DivW)
    (callInd : TracedCallIndEnv Prop_ T.arch.DivW)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect T.arch.DivW) → Prop)
    (op : Op) (env : List Val) (tr : List (AsmCore.Effect T.arch.DivW))
    (k : List Val → List (AsmCore.Effect T.arch.DivW) → Prop_) : Prop_ :=
  let L := T.arch.logic
  match op with
  | .pure pop args =>
      let argVals := envGetList env args
      let v := evalCorePureOp (T.arch.symAddr envCtx) ab (T.arch.tlsBase cfg) pop argVals
      match pop with
      | .bin bop w =>
          if bop.isDiv then
            let a64 := ((argAt argVals 0).asInt w).zeroExtend 64
            let b64 := ((argAt argVals 1).asInt w).zeroExtend 64
            effStep T (.divOp w bop.isSignedDiv a64 b64) tr fun tr' => k (v :: env) tr'
          else
            k (v :: env) tr
      | _ => k (v :: env) tr
  | .undef ty =>
      L.sepForallT fun v : Val => L.sepImp (L.pure (v.ty = ty)) (k (v :: env) tr)
  | .assert cond =>
      L.sepConj (L.pure ((envGet env cond).asBool = true)) (k env tr)
  | .load w addr =>
      let a := (envGet env addr).as64
      effStep T (.memRead a w) tr fun tr' =>
        L.sepOr
          (L.sepExistsT fun dq : AtomSep.Dfrac =>
            L.sepExistsT fun bs : List (BitVec 8) =>
              L.sepConj (L.pure (bs.length = w.bytes))
                (L.sepConj (L.ptsTo a dq bs)
                  (L.sepImp (L.ptsTo a dq bs) (k (Val.decodeLE w bs :: env) tr'))))
          (L.sepConj (L.ptsToUninit a w.bytes)
            (L.sepForallT fun bs : List (BitVec 8) =>
              L.sepImp (L.pure (bs.length = w.bytes))
                (L.sepImp (L.ptsTo a .full bs) (k (Val.decodeLE w bs :: env) tr'))))
  | .store w addr val =>
      let a := (envGet env addr).as64
      let v := envGet env val
      effStep T (.memWrite a w) tr fun tr' =>
        L.bupd (L.sepConj (wpWritable L a w.bytes)
          (L.sepImp (L.ptsTo a .full (Val.encodeLE w v)) (k env tr')))
  | .loadAtm w _ord addr =>
      let a := (envGet env addr).as64
      effStep T (.memRead a w) tr fun tr' =>
        L.sepExistsT fun dq : AtomSep.Dfrac =>
          L.sepExistsT fun bs : List (BitVec 8) =>
            L.sepConj (L.pure (bs.length = w.bytes))
              (L.sepConj (L.ptsTo a dq bs)
                (L.sepImp (L.ptsTo a dq bs) (k (Val.decodeLE w bs :: env) tr')))
  | .storeAtm w _ord addr val =>
      let a := (envGet env addr).as64
      let v := envGet env val
      effStep T (.memWrite a w) tr fun tr' =>
        L.bupd (L.sepConj (wpWritable L a w.bytes)
          (L.sepImp (L.ptsTo a .full (Val.encodeLE w v)) (k env tr')))
  | .rmwAtm rop w _ord addr val =>
      let a := (envGet env addr).as64
      let v := envGet env val
      effStep T (.memRead a w) tr fun tr1 =>
        effStep T (.memWrite a w) tr1 fun tr2 =>
          L.sepExistsT fun bs : List (BitVec 8) =>
            let old := Val.decodeLE w bs
            let next := evalRmwVal rop w old v
            L.sepConj (L.pure (bs.length = w.bytes))
              (L.sepConj (L.ptsTo a .full bs)
                (L.sepImp (L.ptsTo a .full (Val.encodeLE w next)) (k (old :: env) tr2)))
  | .casAtm w _ordSucc _ordFail addr expected desired =>
      let a := (envGet env addr).as64
      let exp := envGet env expected
      let des := envGet env desired
      effStep T (.memRead a w) tr fun tr1 =>
        L.sepExistsT fun bs : List (BitVec 8) =>
          let old := Val.decodeLE w bs
          let matched := decide (old = exp)
          let newBs := if matched then Val.encodeLE w des else bs
          L.sepConj (L.pure (bs.length = w.bytes))
            (if matched then
              effStep T (.memWrite a w) tr1 fun tr2 =>
                L.sepConj (L.ptsTo a .full bs)
                  (L.sepImp (L.ptsTo a .full newBs) (k (old :: env) tr2))
            else
              L.sepConj (L.ptsTo a .full bs)
                (L.sepImp (L.ptsTo a .full newBs) (k (old :: env) tr1)))
  | .loadExcl w _ord addr =>
      let a := (envGet env addr).as64
      effStep T (.memRead a w) tr fun tr' =>
        L.sepExistsT fun dq : AtomSep.Dfrac =>
          L.sepExistsT fun bs : List (BitVec 8) =>
            L.sepConj (L.pure (bs.length = w.bytes))
              (L.sepConj (L.ptsTo a dq bs)
                (L.sepImp (L.ptsTo a dq bs) (k (Val.decodeLE w bs :: env) tr')))
  | .storeExcl w _ord addr val =>
      let a := (envGet env addr).as64
      let v := envGet env val
      L.sepExistsT fun fuel : Nat =>
        L.sepConj (T.arch.exclFuel fuel)
          (effStep T (.memWrite a w) tr fun tr' =>
            L.sepOr
              (L.sepConj (L.ptsToUninit a w.bytes)
                (L.sepForallT fun succeeded : Bool =>
                  if succeeded then
                    L.sepImp (L.ptsTo a .full (Val.encodeLE w v)) (k (.bool true :: env) tr')
                  else
                    L.sepImp (L.pure (0 < fuel))
                      (L.sepImp (T.arch.exclFuel (fuel - 1))
                        (L.sepImp (L.ptsToUninit a w.bytes) (k (.bool false :: env) tr')))))
              (L.sepExistsT fun oldBs : List (BitVec 8) =>
                L.sepConj (L.pure (oldBs.length = w.bytes))
                  (L.sepConj (L.ptsTo a .full oldBs)
                    (L.sepForallT fun succeeded : Bool =>
                      if succeeded then
                        L.sepImp (L.ptsTo a .full (Val.encodeLE w v)) (k (.bool true :: env) tr')
                      else
                        L.sepImp (L.pure (0 < fuel))
                          (L.sepImp (T.arch.exclFuel (fuel - 1))
                            (L.sepImp (L.ptsTo a .full oldBs) (k (.bool false :: env) tr')))))))
  | .call sym cc args =>
      callRec sym cc (envGetList env args) tr fun retVals tr' => k (retVals.reverse ++ env) tr'
  | .callInd target cc args =>
      let tgt := (envGet env target).as64
      let argVals := envGetList env args
      effStep T (.indTarget tgt) tr fun tr' =>
        L.sepExistsT fun spec : V4TracedCallSpec Prop_ T.arch.DivW =>
          L.sepConj (L.pure (callInd tgt cc spec))
            (L.sepConj (spec.pre argVals)
              (L.sepForallT fun retVals : List Val =>
                L.sepForallT fun delta : List (AsmCore.Effect T.arch.DivW) =>
                  L.sepImp (spec.post argVals retVals delta)
                    (k (retVals.reverse ++ env) (tr' ++ delta))))
  | .syscall nr args =>
      let nr64 := (envGet env nr).as64
      let argVals := envGetList env args
      let arg64s := argVals.map Val.as64
      effStep T (.syscallObs nr64 arg64s) tr fun tr' =>
        T.arch.wpSyscall .traced cfg onExit nr64 argVals (fun r => k (r :: env) tr')
  | .isaRaw id args =>
      let argVals := envGetList env args
      match T.arch.rawTable id with
      | none => L.pure False
      | some (_eff, timing, retTys) =>
          match timing with
          | .ditSafe =>
              L.sepForallT fun outs : List Val =>
                L.sepImp
                  (L.pure (T.arch.rawRel cfg id argVals outs ∧ outs.length = retTys.length))
                  (k (outs.reverse ++ env) tr)
          | .leakInputs =>
              effStep T (.rawInputs id argVals) tr fun tr' =>
                L.sepForallT fun outs : List Val =>
                  L.sepImp
                    (L.pure (T.arch.rawRel cfg id argVals outs ∧ outs.length = retTys.length))
                    (k (outs.reverse ++ env) tr')
          | .varTime => effStep T (.rawVarTime id) tr fun _ => L.pure False

/-- Trace-threaded weakest precondition for a sequence of V4 IR operations. -/
@[expose] def wpTracedOps {Prop_ : Type} (T : TracedArch Prop_)
    (envCtx : T.arch.EnvCtx) (cfg : T.arch.CallCfg)
    (callRec : TracedCallHandler Prop_ T.arch.DivW)
    (callInd : TracedCallIndEnv Prop_ T.arch.DivW)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect T.arch.DivW) → Prop)
    (ops : List Op) (env : List Val) (tr : List (AsmCore.Effect T.arch.DivW))
    (k : List Val → List (AsmCore.Effect T.arch.DivW) → Prop_) : Prop_ :=
  match ops with
  | [] => k env tr
  | op :: rest =>
      wpTracedOp T envCtx cfg callRec callInd ab onExit op env tr fun env' tr' =>
        wpTracedOps T envCtx cfg callRec callInd ab onExit rest env' tr' k

/-- Trace-threaded weakest precondition for a basic-block terminator `t` in block `blkId`. -/
@[expose] def wpTracedTerm {Prop_ : Type} (T : TracedArch Prop_)
    (_envCtx : T.arch.EnvCtx)
    (callRec : TracedCallHandler Prop_ T.arch.DivW)
    (callInd : TracedCallIndEnv Prop_ T.arch.DivW)
    (blkId : BlockId)
    (jump : BlockId → List Val → List (AsmCore.Effect T.arch.DivW) → Prop_)
    (post tailPost : List Val → List (AsmCore.Effect T.arch.DivW) → Prop_)
    (t : Term) (env : List Val) (tr : List (AsmCore.Effect T.arch.DivW)) : Prop_ :=
  let L := T.arch.logic
  match t with
  | .br target args =>
      jump target (envGetList env args) tr
  | .condBr cond thenBlk thenArgs elseBlk elseArgs =>
      let taken := (envGet env cond).asBool
      effStep T (.branch blkId taken) tr fun tr' =>
        if taken then
          jump thenBlk (envGetList env thenArgs) tr'
        else
          jump elseBlk (envGetList env elseArgs) tr'
  | .switch scrut arms defTgt =>
      let idx := (envGet env scrut).asNat
      match arms[idx]? with
      | some (tgt, args) =>
          effStep T (.switchArm blkId idx) tr fun tr' => jump tgt (envGetList env args) tr'
      | none =>
          match defTgt with
          | some (tgt, args) =>
              effStep T (.switchArm blkId idx) tr fun tr' => jump tgt (envGetList env args) tr'
          | none => L.pure False
  | .ret vals =>
      post (envGetList env vals) tr
  | .tailCall sym cc args =>
      callRec sym cc (envGetList env args) tr tailPost
  | .tailCallInd target cc args =>
      let tgt := (envGet env target).as64
      let argVals := envGetList env args
      effStep T (.indTarget tgt) tr fun tr' =>
        L.sepExistsT fun spec : V4TracedCallSpec Prop_ T.arch.DivW =>
          L.sepConj (L.pure (callInd tgt cc spec))
            (L.sepConj (spec.pre argVals)
              (L.sepForallT fun retVals : List Val =>
                L.sepForallT fun delta : List (AsmCore.Effect T.arch.DivW) =>
                  L.sepImp (spec.post argVals retVals delta)
                    (tailPost retVals (tr' ++ delta))))
  | .unreachable =>
      L.pure False

/-- One basic-block transition step of trace-threaded `wpTracedBlock`. -/
@[expose] def wpTracedBlockStep {Prop_ : Type} (T : TracedArch Prop_)
    (envCtx : T.arch.EnvCtx) (cfg : T.arch.CallCfg)
    (callRec : TracedCallHandler Prop_ T.arch.DivW)
    (callInd : TracedCallIndEnv Prop_ T.arch.DivW)
    (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → List (AsmCore.Effect T.arch.DivW) → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect T.arch.DivW) → Prop)
    (jump : BlockId → List Val → List (AsmCore.Effect T.arch.DivW) → Prop_)
    (blkId : BlockId) (args : List Val) (tr : List (AsmCore.Effect T.arch.DivW)) : Prop_ :=
  match fn.blocks[blkId]? with
  | none => T.arch.logic.pure False
  | some blk =>
      effStep T (.blockEntry blkId) tr fun tr' =>
        wpTracedOps T envCtx cfg callRec callInd ab onExit blk.ops args.reverse tr' fun env' tr'' =>
          wpTracedTerm T envCtx callRec callInd blkId jump post tailPost blk.term env' tr''

/-- Total-correctness Knaster-Tarski LFP trace-threaded block WP. -/
@[expose] def wpTracedBlock {Prop_ : Type} (T : TracedArch Prop_)
    (envCtx : T.arch.EnvCtx) (cfg : T.arch.CallCfg)
    (callRec : TracedCallHandler Prop_ T.arch.DivW)
    (callInd : TracedCallIndEnv Prop_ T.arch.DivW)
    (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → List (AsmCore.Effect T.arch.DivW) → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect T.arch.DivW) → Prop)
    (blkId : BlockId) (args : List Val) (tr : List (AsmCore.Effect T.arch.DivW)) : Prop_ :=
  T.arch.logic.sepForallT fun (Φ : BlockId → List Val → List (AsmCore.Effect T.arch.DivW) → Prop_) =>
    T.arch.logic.sepImp
      (T.arch.logic.pure (∀ b vs t,
        T.arch.logic.Entails
          (wpTracedBlockStep T envCtx cfg callRec callInd fn ab post tailPost onExit Φ b vs t)
          (Φ b vs t)))
      (Φ blkId args tr)

/-- Total-correctness trace-threaded function WP starting at `fn.entry`. -/
@[expose] def wpTracedFn {Prop_ : Type} (T : TracedArch Prop_)
    (envCtx : T.arch.EnvCtx) (cfg : T.arch.CallCfg)
    (callRec : TracedCallHandler Prop_ T.arch.DivW)
    (callInd : TracedCallIndEnv Prop_ T.arch.DivW)
    (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → List (AsmCore.Effect T.arch.DivW) → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect T.arch.DivW) → Prop)
    (args : List Val) (tr : List (AsmCore.Effect T.arch.DivW)) : Prop_ :=
  wpTracedBlock T envCtx cfg callRec callInd fn ab post tailPost onExit fn.entry args tr

/-! ### Monotonicity, Append, Unfold, Induction, & Loop Combinators -/

/-- A `TracedCallHandler` is monotone in its continuation `k`. -/
@[expose] def TracedCallHandlerMono {Prop_ DivW : Type} (L : IpmLogic Prop_)
    (h : TracedCallHandler Prop_ DivW) : Prop :=
  ∀ sym cc args tr k1 k2,
    (∀ vs tr', L.Entails (k1 vs tr') (k2 vs tr')) →
    L.Entails (h sym cc args tr k1) (h sym cc args tr k2)

/-- Monotonicity of `wpTracedOp` in the call handler, exit predicate, and continuation. -/
theorem wpTracedOp_mono {Prop_ : Type} {T : TracedArch Prop_}
    {envCtx : T.arch.EnvCtx} {cfg : T.arch.CallCfg}
    {callRec1 callRec2 : TracedCallHandler Prop_ T.arch.DivW}
    {callInd : TracedCallIndEnv Prop_ T.arch.DivW}
    {ab : AllocaId → BitVec 64}
    {onExit1 onExit2 : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect T.arch.DivW) → Prop}
    {op : Op} {env : List Val} {tr : List (AsmCore.Effect T.arch.DivW)}
    {k1 k2 : List Val → List (AsmCore.Effect T.arch.DivW) → Prop_}
    (hCall : ∀ sym cc args t f1 f2,
      (∀ r t', T.arch.logic.Entails (f1 r t') (f2 r t')) →
      T.arch.logic.Entails (callRec1 sym cc args t f1) (callRec2 sym cc args t f2))
    (hExit : ∀ o t, onExit1 o t → onExit2 o t)
    (hk : ∀ env' tr', T.arch.logic.Entails (k1 env' tr') (k2 env' tr')) :
    T.arch.logic.Entails
      (wpTracedOp T envCtx cfg callRec1 callInd ab onExit1 op env tr k1)
      (wpTracedOp T envCtx cfg callRec2 callInd ab onExit2 op env tr k2) := by
  let L := T.arch.logic
  letI : IpmLogic Prop_ := L
  cases op with
  | pure pop args =>
      dsimp only [wpTracedOp]
      cases pop with
      | bin bop w =>
          cases hDiv : bop.isDiv
          · simpa only [hDiv, Bool.false_eq_true, ↓reduceIte] using hk _ tr
          · simpa only [hDiv, ↓reduceIte] using effStep_mono fun tr' => hk _ tr'
      | _ => exact hk _ tr
  | undef ty =>
      dsimp only [wpTracedOp]
      exact L.sepForallT_intro fun v =>
        L.entails_trans (L.sepForallT_elim _ v) (IpmLogic.sepImp_mono (L.entails_refl _) (hk _ tr))
  | assert cond =>
      dsimp only [wpTracedOp]
      exact IpmLogic.sepConj_mono_right _ (hk env tr)
  | load w addr =>
      dsimp only [wpTracedOp]
      refine effStep_mono fun tr' => L.sepOr_elim ?_ ?_
      · refine L.entails_trans ?_ (L.sepOr_intro_left _ _)
        refine L.sepExistsT_elim fun dq => L.sepExistsT_elim fun bs => ?_
        refine L.entails_trans ?_ (L.sepExistsT_intro _ dq)
        refine L.entails_trans ?_ (L.sepExistsT_intro _ bs)
        exact IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_right _
          (IpmLogic.sepImp_mono (L.entails_refl _) (hk _ tr')))
      · refine L.entails_trans ?_ (L.sepOr_intro_right _ _)
        refine IpmLogic.sepConj_mono_right _ (L.sepForallT_intro fun bs =>
          L.entails_trans (L.sepForallT_elim _ bs)
            (IpmLogic.sepImp_mono (L.entails_refl _)
              (IpmLogic.sepImp_mono (L.entails_refl _) (hk _ tr'))))
  | store w addr val =>
      dsimp only [wpTracedOp]
      exact effStep_mono fun tr' => L.bupd_mono (IpmLogic.sepConj_mono_right _
        (IpmLogic.sepImp_mono (L.entails_refl _) (hk env tr')))
  | loadAtm w ord addr =>
      dsimp only [wpTracedOp]
      refine effStep_mono fun tr' => L.sepExistsT_elim fun dq => L.sepExistsT_elim fun bs => ?_
      refine L.entails_trans ?_ (L.sepExistsT_intro _ dq)
      refine L.entails_trans ?_ (L.sepExistsT_intro _ bs)
      exact IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_right _
        (IpmLogic.sepImp_mono (L.entails_refl _) (hk _ tr')))
  | storeAtm w ord addr val =>
      dsimp only [wpTracedOp]
      exact effStep_mono fun tr' => L.bupd_mono (IpmLogic.sepConj_mono_right _
        (IpmLogic.sepImp_mono (L.entails_refl _) (hk env tr')))
  | rmwAtm rop w ord addr val =>
      dsimp only [wpTracedOp]
      refine effStep_mono fun tr1 => effStep_mono fun tr2 => L.sepExistsT_elim fun bs => ?_
      refine L.entails_trans ?_ (L.sepExistsT_intro _ bs)
      exact IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_right _
        (IpmLogic.sepImp_mono (L.entails_refl _) (hk _ tr2)))
  | casAtm w os of addr exp des =>
      dsimp only [wpTracedOp]
      refine effStep_mono fun tr1 => L.sepExistsT_elim fun bs => ?_
      refine L.entails_trans ?_ (L.sepExistsT_intro _ bs)
      refine IpmLogic.sepConj_mono_right _ ?_
      split
      · exact effStep_mono fun tr2 => IpmLogic.sepConj_mono_right _
          (IpmLogic.sepImp_mono (L.entails_refl _) (hk _ tr2))
      · exact IpmLogic.sepConj_mono_right _ (IpmLogic.sepImp_mono (L.entails_refl _) (hk _ tr1))
  | loadExcl w ord addr =>
      dsimp only [wpTracedOp]
      refine effStep_mono fun tr' => L.sepExistsT_elim fun dq => L.sepExistsT_elim fun bs => ?_
      refine L.entails_trans ?_ (L.sepExistsT_intro _ dq)
      refine L.entails_trans ?_ (L.sepExistsT_intro _ bs)
      exact IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_right _
        (IpmLogic.sepImp_mono (L.entails_refl _) (hk _ tr')))
  | storeExcl w ord addr val =>
      dsimp only [wpTracedOp]
      refine L.sepExistsT_elim fun fuel => L.entails_trans ?_ (L.sepExistsT_intro _ fuel)
      refine IpmLogic.sepConj_mono_right _ (effStep_mono fun tr' => L.sepOr_elim ?_ ?_)
      · refine L.entails_trans ?_ (L.sepOr_intro_left _ _)
        refine IpmLogic.sepConj_mono_right _ (L.sepForallT_intro fun b =>
          L.entails_trans (L.sepForallT_elim _ b) ?_)
        cases b
        · exact IpmLogic.sepImp_mono (L.entails_refl _) (IpmLogic.sepImp_mono (L.entails_refl _)
            (IpmLogic.sepImp_mono (L.entails_refl _) (hk _ tr')))
        · exact IpmLogic.sepImp_mono (L.entails_refl _) (hk _ tr')
      · refine L.entails_trans ?_ (L.sepOr_intro_right _ _)
        refine L.sepExistsT_elim fun bs => L.entails_trans ?_ (L.sepExistsT_intro _ bs)
        refine IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_right _
          (L.sepForallT_intro fun b => L.entails_trans (L.sepForallT_elim _ b) ?_))
        cases b
        · exact IpmLogic.sepImp_mono (L.entails_refl _) (IpmLogic.sepImp_mono (L.entails_refl _)
            (IpmLogic.sepImp_mono (L.entails_refl _) (hk _ tr')))
        · exact IpmLogic.sepImp_mono (L.entails_refl _) (hk _ tr')
  | call sym cc args =>
      dsimp only [wpTracedOp]
      exact hCall sym cc _ tr _ _ fun rets tr' => hk (rets.reverse ++ env) tr'
  | callInd target cc args =>
      dsimp only [wpTracedOp]
      refine effStep_mono fun tr' => L.sepExistsT_elim fun spec => ?_
      refine L.entails_trans ?_ (L.sepExistsT_intro _ spec)
      refine IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_right _ ?_)
      exact L.sepForallT_intro fun rets => L.sepForallT_intro fun delta =>
        L.entails_trans (L.sepForallT_elim _ rets)
          (L.entails_trans (L.sepForallT_elim _ delta)
            (IpmLogic.sepImp_mono (L.entails_refl _) (hk _ (tr' ++ delta))))
  | syscall nr args =>
      dsimp only [wpTracedOp]
      exact effStep_mono fun tr' =>
        T.arch.wpSyscall_mono .traced cfg onExit1 onExit2 _ _ _ _ hExit (fun r => hk (r :: env) tr')
  | isaRaw id args =>
      dsimp only [wpTracedOp]
      cases T.arch.rawTable id with
      | none => exact L.entails_refl _
      | some entry =>
          rcases entry with ⟨_eff, timing, retTys⟩
          cases timing with
          | ditSafe =>
              exact L.sepForallT_intro fun outs =>
                L.entails_trans (L.sepForallT_elim _ outs)
                  (IpmLogic.sepImp_mono (L.entails_refl _) (hk _ tr))
          | leakInputs =>
              exact effStep_mono fun tr' => L.sepForallT_intro fun outs =>
                L.entails_trans (L.sepForallT_elim _ outs)
                  (IpmLogic.sepImp_mono (L.entails_refl _) (hk _ tr'))
          | varTime => exact L.entails_refl _

/-- Monotonicity of `wpTracedOps` in the call handler, exit predicate, and continuation. -/
theorem wpTracedOps_mono {Prop_ : Type} {T : TracedArch Prop_}
    {envCtx : T.arch.EnvCtx} {cfg : T.arch.CallCfg}
    {callRec1 callRec2 : TracedCallHandler Prop_ T.arch.DivW}
    {callInd : TracedCallIndEnv Prop_ T.arch.DivW}
    {ab : AllocaId → BitVec 64}
    {onExit1 onExit2 : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect T.arch.DivW) → Prop}
    {ops : List Op} {env : List Val} {tr : List (AsmCore.Effect T.arch.DivW)}
    {k1 k2 : List Val → List (AsmCore.Effect T.arch.DivW) → Prop_}
    (hCall : ∀ sym cc args t f1 f2,
      (∀ r t', T.arch.logic.Entails (f1 r t') (f2 r t')) →
      T.arch.logic.Entails (callRec1 sym cc args t f1) (callRec2 sym cc args t f2))
    (hExit : ∀ o t, onExit1 o t → onExit2 o t)
    (hk : ∀ env' tr', T.arch.logic.Entails (k1 env' tr') (k2 env' tr')) :
    T.arch.logic.Entails
      (wpTracedOps T envCtx cfg callRec1 callInd ab onExit1 ops env tr k1)
      (wpTracedOps T envCtx cfg callRec2 callInd ab onExit2 ops env tr k2) := by
  induction ops generalizing env tr with
  | nil => exact hk env tr
  | cons op rest ih =>
      exact wpTracedOp_mono hCall hExit fun env' tr' => ih

/-- Sequential composition law splitting `wpTracedOps` across `ops1 ++ ops2`. -/
theorem wpTracedOps_append {Prop_ : Type} (T : TracedArch Prop_)
    (envCtx : T.arch.EnvCtx) (cfg : T.arch.CallCfg)
    (callRec : TracedCallHandler Prop_ T.arch.DivW)
    (callInd : TracedCallIndEnv Prop_ T.arch.DivW)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect T.arch.DivW) → Prop)
    (ops1 ops2 : List Op) (env : List Val) (tr : List (AsmCore.Effect T.arch.DivW))
    (k : List Val → List (AsmCore.Effect T.arch.DivW) → Prop_) :
    wpTracedOps T envCtx cfg callRec callInd ab onExit (ops1 ++ ops2) env tr k =
      wpTracedOps T envCtx cfg callRec callInd ab onExit ops1 env tr
        (fun env' tr' => wpTracedOps T envCtx cfg callRec callInd ab onExit ops2 env' tr' k) := by
  induction ops1 generalizing env tr with
  | nil => rfl
  | cons op rest ih =>
      dsimp only [List.cons_append, wpTracedOps]
      congr 1; funext env' tr'; exact ih env' tr'

/-- Monotonicity of `wpTracedTerm` in its call handler, jump target, and postconditions. -/
theorem wpTracedTerm_mono {Prop_ : Type} {T : TracedArch Prop_}
    {envCtx : T.arch.EnvCtx}
    {callRec1 callRec2 : TracedCallHandler Prop_ T.arch.DivW}
    {callInd : TracedCallIndEnv Prop_ T.arch.DivW}
    {blkId : BlockId}
    {jump1 jump2 : BlockId → List Val → List (AsmCore.Effect T.arch.DivW) → Prop_}
    {post1 post2 tailPost1 tailPost2 : List Val → List (AsmCore.Effect T.arch.DivW) → Prop_}
    {t : Term} {env : List Val} {tr : List (AsmCore.Effect T.arch.DivW)}
    (hCall : ∀ sym cc args t0 f1 f2,
      (∀ r t', T.arch.logic.Entails (f1 r t') (f2 r t')) →
      T.arch.logic.Entails (callRec1 sym cc args t0 f1) (callRec2 sym cc args t0 f2))
    (hJump : ∀ b vs tr', T.arch.logic.Entails (jump1 b vs tr') (jump2 b vs tr'))
    (hPost : ∀ vs tr', T.arch.logic.Entails (post1 vs tr') (post2 vs tr'))
    (hTail : ∀ vs tr', T.arch.logic.Entails (tailPost1 vs tr') (tailPost2 vs tr')) :
    T.arch.logic.Entails
      (wpTracedTerm T envCtx callRec1 callInd blkId jump1 post1 tailPost1 t env tr)
      (wpTracedTerm T envCtx callRec2 callInd blkId jump2 post2 tailPost2 t env tr) := by
  let L := T.arch.logic
  letI : IpmLogic Prop_ := L
  cases t with
  | br tgt args => exact hJump tgt _ tr
  | condBr c tb ta fb fa =>
      dsimp only [wpTracedTerm]
      refine effStep_mono fun tr' => ?_
      split
      · exact hJump tb _ tr'
      · exact hJump fb _ tr'
  | switch sc arms defTgt =>
      dsimp only [wpTracedTerm]
      cases arms[(envGet env sc).asNat]? with
      | some p => exact effStep_mono fun tr' => hJump p.1 _ tr'
      | none =>
          cases defTgt with
          | some p => exact effStep_mono fun tr' => hJump p.1 _ tr'
          | none => exact L.entails_refl _
  | ret vals => exact hPost _ tr
  | tailCall sym cc args => exact hCall sym cc _ tr tailPost1 tailPost2 hTail
  | tailCallInd tgt cc args =>
      dsimp only [wpTracedTerm]
      refine effStep_mono fun tr' => L.sepExistsT_elim fun spec => ?_
      refine L.entails_trans ?_ (L.sepExistsT_intro _ spec)
      refine IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_right _ ?_)
      exact L.sepForallT_intro fun rets => L.sepForallT_intro fun delta =>
        L.entails_trans (L.sepForallT_elim _ rets)
          (L.entails_trans (L.sepForallT_elim _ delta)
            (IpmLogic.sepImp_mono (L.entails_refl _) (hTail rets (tr' ++ delta))))
  | unreachable => exact L.entails_refl _

/-- Monotonicity of one block step `wpTracedBlockStep`. -/
theorem wpTracedBlockStep_mono {Prop_ : Type} {T : TracedArch Prop_}
    {envCtx : T.arch.EnvCtx} {cfg : T.arch.CallCfg}
    {callRec1 callRec2 : TracedCallHandler Prop_ T.arch.DivW}
    {callInd : TracedCallIndEnv Prop_ T.arch.DivW}
    {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post1 post2 tailPost1 tailPost2 : List Val → List (AsmCore.Effect T.arch.DivW) → Prop_}
    {onExit1 onExit2 : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect T.arch.DivW) → Prop}
    {jump1 jump2 : BlockId → List Val → List (AsmCore.Effect T.arch.DivW) → Prop_}
    {blkId : BlockId} {args : List Val} {tr : List (AsmCore.Effect T.arch.DivW)}
    (hCall : ∀ sym cc a t0 f1 f2,
      (∀ r t', T.arch.logic.Entails (f1 r t') (f2 r t')) →
      T.arch.logic.Entails (callRec1 sym cc a t0 f1) (callRec2 sym cc a t0 f2))
    (hExit : ∀ o t, onExit1 o t → onExit2 o t)
    (hJump : ∀ b vs tr', T.arch.logic.Entails (jump1 b vs tr') (jump2 b vs tr'))
    (hPost : ∀ vs tr', T.arch.logic.Entails (post1 vs tr') (post2 vs tr'))
    (hTail : ∀ vs tr', T.arch.logic.Entails (tailPost1 vs tr') (tailPost2 vs tr')) :
    T.arch.logic.Entails
      (wpTracedBlockStep T envCtx cfg callRec1 callInd fn ab post1 tailPost1 onExit1 jump1 blkId args tr)
      (wpTracedBlockStep T envCtx cfg callRec2 callInd fn ab post2 tailPost2 onExit2 jump2 blkId args tr) := by
  unfold wpTracedBlockStep
  cases fn.blocks[blkId]? with
  | none => exact T.arch.logic.entails_refl _
  | some blk =>
      exact effStep_mono fun tr' =>
        wpTracedOps_mono hCall hExit fun env' tr'' =>
          wpTracedTerm_mono hCall hJump hPost hTail

/-- Knaster-Tarski induction principle for `wpTracedBlock`. -/
theorem wpTracedBlock_ind {Prop_ : Type} {T : TracedArch Prop_}
    {envCtx : T.arch.EnvCtx} {cfg : T.arch.CallCfg}
    {callRec : TracedCallHandler Prop_ T.arch.DivW}
    {callInd : TracedCallIndEnv Prop_ T.arch.DivW}
    {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → List (AsmCore.Effect T.arch.DivW) → Prop_}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect T.arch.DivW) → Prop}
    (Φ : BlockId → List Val → List (AsmCore.Effect T.arch.DivW) → Prop_)
    (hClosed : ∀ b vs tr,
      T.arch.logic.Entails
        (wpTracedBlockStep T envCtx cfg callRec callInd fn ab post tailPost onExit Φ b vs tr)
        (Φ b vs tr))
    (blkId : BlockId) (args : List Val) (tr : List (AsmCore.Effect T.arch.DivW)) :
    T.arch.logic.Entails
      (wpTracedBlock T envCtx cfg callRec callInd fn ab post tailPost onExit blkId args tr)
      (Φ blkId args tr) := by
  let L := T.arch.logic
  letI : IpmLogic Prop_ := L
  unfold wpTracedBlock
  refine L.entails_trans (L.sepForallT_elim _ Φ) ?_
  refine L.entails_trans (L.pure_sepConj_intro_left hClosed (L.entails_refl _)) ?_
  exact IpmLogic.sepImp_mp_symm _ _

/-- Knaster-Tarski fold/unfold rule for `wpTracedBlock` (requires monotone `callRec`). -/
theorem wpTracedBlock_unfold {Prop_ : Type} {T : TracedArch Prop_}
    {envCtx : T.arch.EnvCtx} {cfg : T.arch.CallCfg}
    {callRec : TracedCallHandler Prop_ T.arch.DivW}
    {callInd : TracedCallIndEnv Prop_ T.arch.DivW}
    {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → List (AsmCore.Effect T.arch.DivW) → Prop_}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect T.arch.DivW) → Prop}
    (hCallMono : TracedCallHandlerMono T.arch.logic callRec)
    (blkId : BlockId) (args : List Val) (tr : List (AsmCore.Effect T.arch.DivW)) :
    T.arch.logic.Entails
      (wpTracedBlockStep T envCtx cfg callRec callInd fn ab post tailPost onExit
        (wpTracedBlock T envCtx cfg callRec callInd fn ab post tailPost onExit) blkId args tr)
      (wpTracedBlock T envCtx cfg callRec callInd fn ab post tailPost onExit blkId args tr) := by
  let L := T.arch.logic
  letI : IpmLogic Prop_ := L
  unfold wpTracedBlock
  refine L.sepForallT_intro fun Φ => L.sepImp_intro ?_
  rw [L.sepConj_comm]
  refine L.pure_sepConj_elim_left fun hClosed => ?_
  refine L.entails_trans
    (wpTracedBlockStep_mono
      (fun sym cc a t f1 f2 hf => hCallMono sym cc a t f1 f2 hf)
      (fun _ _ h => h)
      (fun b vs t => wpTracedBlock_ind Φ hClosed b vs t)
      (fun _ _ => L.entails_refl _)
      (fun _ _ => L.entails_refl _))
    (hClosed blkId args tr)

/-- One-step elimination direction of `wpTracedBlock` (for fail-closed / negative proofs). -/
theorem wpTracedBlock_elim {Prop_ : Type} {T : TracedArch Prop_}
    {envCtx : T.arch.EnvCtx} {cfg : T.arch.CallCfg}
    {callRec : TracedCallHandler Prop_ T.arch.DivW}
    {callInd : TracedCallIndEnv Prop_ T.arch.DivW}
    {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → List (AsmCore.Effect T.arch.DivW) → Prop_}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect T.arch.DivW) → Prop}
    (hCallMono : TracedCallHandlerMono T.arch.logic callRec)
    (blkId : BlockId) (args : List Val) (tr : List (AsmCore.Effect T.arch.DivW)) :
    T.arch.logic.Entails
      (wpTracedBlock T envCtx cfg callRec callInd fn ab post tailPost onExit blkId args tr)
      (wpTracedBlockStep T envCtx cfg callRec callInd fn ab post tailPost onExit
        (wpTracedBlock T envCtx cfg callRec callInd fn ab post tailPost onExit) blkId args tr) := by
  let L := T.arch.logic
  refine wpTracedBlock_ind
    (wpTracedBlockStep T envCtx cfg callRec callInd fn ab post tailPost onExit
      (wpTracedBlock T envCtx cfg callRec callInd fn ab post tailPost onExit))
    (fun b vs t =>
      wpTracedBlockStep_mono
        (fun sym cc a t0 f1 f2 hf => hCallMono sym cc a t0 f1 f2 hf)
        (fun _ _ h => h)
        (fun b' vs' t' => wpTracedBlock_unfold hCallMono b' vs' t')
        (fun _ _ => L.entails_refl _)
        (fun _ _ => L.entails_refl _))
    blkId args tr

/-- Monotonicity of `wpTracedBlock` in its call handler, exit predicate, and postconditions. -/
theorem wpTracedBlock_mono {Prop_ : Type} {T : TracedArch Prop_}
    {envCtx : T.arch.EnvCtx} {cfg : T.arch.CallCfg}
    {callRec1 callRec2 : TracedCallHandler Prop_ T.arch.DivW}
    {callInd : TracedCallIndEnv Prop_ T.arch.DivW}
    {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post1 post2 tailPost1 tailPost2 : List Val → List (AsmCore.Effect T.arch.DivW) → Prop_}
    {onExit1 onExit2 : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect T.arch.DivW) → Prop}
    (hCall : ∀ sym cc a t0 f1 f2,
      (∀ r t', T.arch.logic.Entails (f1 r t') (f2 r t')) →
      T.arch.logic.Entails (callRec1 sym cc a t0 f1) (callRec2 sym cc a t0 f2))
    (hCall2Mono : TracedCallHandlerMono T.arch.logic callRec2)
    (hExit : ∀ o t, onExit1 o t → onExit2 o t)
    (hPost : ∀ vs tr', T.arch.logic.Entails (post1 vs tr') (post2 vs tr'))
    (hTail : ∀ vs tr', T.arch.logic.Entails (tailPost1 vs tr') (tailPost2 vs tr'))
    (blkId : BlockId) (args : List Val) (tr : List (AsmCore.Effect T.arch.DivW)) :
    T.arch.logic.Entails
      (wpTracedBlock T envCtx cfg callRec1 callInd fn ab post1 tailPost1 onExit1 blkId args tr)
      (wpTracedBlock T envCtx cfg callRec2 callInd fn ab post2 tailPost2 onExit2 blkId args tr) :=
  wpTracedBlock_ind
    (wpTracedBlock T envCtx cfg callRec2 callInd fn ab post2 tailPost2 onExit2)
    (fun b vs t =>
      T.arch.logic.entails_trans
        (wpTracedBlockStep_mono hCall hExit (fun _ _ _ => T.arch.logic.entails_refl _) hPost hTail)
        (wpTracedBlock_unfold hCall2Mono b vs t))
    blkId args tr

/-- Monotonicity of `wpTracedFn` in its call handler, exit predicate, and postconditions. -/
theorem wpTracedFn_mono {Prop_ : Type} {T : TracedArch Prop_}
    {envCtx : T.arch.EnvCtx} {cfg : T.arch.CallCfg}
    {callRec1 callRec2 : TracedCallHandler Prop_ T.arch.DivW}
    {callInd : TracedCallIndEnv Prop_ T.arch.DivW}
    {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post1 post2 tailPost1 tailPost2 : List Val → List (AsmCore.Effect T.arch.DivW) → Prop_}
    {onExit1 onExit2 : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect T.arch.DivW) → Prop}
    (hCall : ∀ sym cc a t0 f1 f2,
      (∀ r t', T.arch.logic.Entails (f1 r t') (f2 r t')) →
      T.arch.logic.Entails (callRec1 sym cc a t0 f1) (callRec2 sym cc a t0 f2))
    (hCall2Mono : TracedCallHandlerMono T.arch.logic callRec2)
    (hExit : ∀ o t, onExit1 o t → onExit2 o t)
    (hPost : ∀ vs tr', T.arch.logic.Entails (post1 vs tr') (post2 vs tr'))
    (hTail : ∀ vs tr', T.arch.logic.Entails (tailPost1 vs tr') (tailPost2 vs tr'))
    (args : List Val) (tr : List (AsmCore.Effect T.arch.DivW)) :
    T.arch.logic.Entails
      (wpTracedFn T envCtx cfg callRec1 callInd fn ab post1 tailPost1 onExit1 args tr)
      (wpTracedFn T envCtx cfg callRec2 callInd fn ab post2 tailPost2 onExit2 args tr) :=
  wpTracedBlock_mono hCall hCall2Mono hExit hPost hTail fn.entry args tr

/-- Strong `Nat` loop induction over trace-threaded `wpTracedBlock`. -/
theorem wpTracedBlock_loop_gen {Prop_ : Type} {T : TracedArch Prop_}
    {envCtx : T.arch.EnvCtx} {cfg : T.arch.CallCfg}
    {callRec : TracedCallHandler Prop_ T.arch.DivW}
    {callInd : TracedCallIndEnv Prop_ T.arch.DivW}
    {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → List (AsmCore.Effect T.arch.DivW) → Prop_}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect T.arch.DivW) → Prop}
    (loopBlk : BlockId) (inv : Nat → List Val → List (AsmCore.Effect T.arch.DivW) → Prop_)
    (hStep : ∀ (n : Nat) (args : List Val) (tr : List (AsmCore.Effect T.arch.DivW)),
      (∀ m args' tr', m < n →
        T.arch.logic.Entails (inv m args' tr')
          (wpTracedBlock T envCtx cfg callRec callInd fn ab post tailPost onExit loopBlk args' tr')) →
      T.arch.logic.Entails (inv n args tr)
        (wpTracedBlock T envCtx cfg callRec callInd fn ab post tailPost onExit loopBlk args tr)) :
    ∀ (n : Nat) (args : List Val) (tr : List (AsmCore.Effect T.arch.DivW)),
      T.arch.logic.Entails (inv n args tr)
        (wpTracedBlock T envCtx cfg callRec callInd fn ab post tailPost onExit loopBlk args tr) := by
  intro n
  refine Nat.strongRecOn n fun k ih => ?_
  intro args tr
  exact hStep k args tr (fun m args' tr' hm => ih m hm args' tr')

/-! ## 3. Multi-Function Traced `MidProg` Semantics (`wpTracedProgCall`) -/

/-- External traced call handler backed by `extCalls : TracedCallEnv`. -/
@[expose] def extTracedCallHandler {Prop_ : Type} (T : TracedArch Prop_)
    (extCalls : TracedCallEnv Prop_ T.arch.DivW) : TracedCallHandler Prop_ T.arch.DivW :=
  let L := T.arch.logic
  fun sym cc args tr k =>
    L.sepExistsT fun spec : V4TracedCallSpec Prop_ T.arch.DivW =>
      L.sepConj (L.pure (extCalls sym cc spec))
        (L.sepConj (spec.pre args)
          (L.sepForallT fun retVals : List Val =>
            L.sepForallT fun delta : List (AsmCore.Effect T.arch.DivW) =>
              L.sepImp (spec.post args retVals delta) (k retVals (tr ++ delta))))

/-- Monotonicity of `extTracedCallHandler` in its continuation. -/
theorem extTracedCallHandler_mono {Prop_ : Type} (T : TracedArch Prop_)
    (extCalls : TracedCallEnv Prop_ T.arch.DivW) :
    TracedCallHandlerMono T.arch.logic (extTracedCallHandler T extCalls) := by
  let L := T.arch.logic
  letI : IpmLogic Prop_ := L
  intro sym cc args tr k1 k2 hk
  unfold extTracedCallHandler
  refine L.sepExistsT_elim fun spec => L.entails_trans ?_ (L.sepExistsT_intro _ spec)
  refine IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_right _ ?_)
  exact L.sepForallT_intro fun rets => L.sepForallT_intro fun delta =>
    L.entails_trans (L.sepForallT_elim _ rets)
      (L.entails_trans (L.sepForallT_elim _ delta)
        (IpmLogic.sepImp_mono (L.entails_refl _) (hk rets (tr ++ delta))))

/-- One-step functor for multi-function trace-threaded `MidProg` calls.
    For each internal function `P.fns sym = some mf`, executes `mf.fn` from `tr = []` and appends
    `hwCompileOf sym delta` to the caller's running trace `tr`. For external symbols
    (`P.fns sym = none`), dispatches to `extTracedCallHandler T extCalls`. -/
@[expose] def wpTracedProgCallStep {Prop_ : Type} (T : TracedArch Prop_)
    (P : MidProg) (hwCompileOf : SymId → List (AsmCore.Effect T.arch.DivW) → List (AsmCore.Effect T.arch.DivW))
    (envCtx : T.arch.EnvCtx)
    (extCalls : TracedCallEnv Prop_ T.arch.DivW)
    (extInd : TracedCallIndEnv Prop_ T.arch.DivW)
    (cfg : T.arch.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect T.arch.DivW) → Prop)
    (callRec : TracedCallHandler Prop_ T.arch.DivW) : TracedCallHandler Prop_ T.arch.DivW :=
  let L := T.arch.logic
  fun sym cc args tr k =>
    uninitBupd L <|
      match P.fns sym with
      | none => extTracedCallHandler T extCalls sym cc args tr k
      | some mf =>
          L.sepConj (L.pure (mf.cc = cc))
            (L.sepForallT fun ab : AllocaId → BitVec 64 =>
              L.sepImp (L.pure (mf.abPred ab))
                (L.sepImp (midAllocaRes L mf.fn.allocas ab)
                  (wpTracedFn T envCtx cfg callRec extInd mf.fn ab
                    (fun rets delta => L.bupd (L.sepConj (midAllocaRes L mf.fn.allocas ab)
                      (k rets (tr ++ hwCompileOf sym delta))))
                    (fun rets delta => L.bupd (L.sepConj (midAllocaRes L mf.fn.allocas ab)
                      (k rets (tr ++ hwCompileOf sym delta))))
                    onExit args [])))

/-- Monotonicity of one step of `wpTracedProgCallStep` in its recursive handler and continuation. -/
theorem wpTracedProgCallStep_mono {Prop_ : Type} {T : TracedArch Prop_}
    {P : MidProg} {hwCompileOf : SymId → List (AsmCore.Effect T.arch.DivW) → List (AsmCore.Effect T.arch.DivW)}
    {envCtx : T.arch.EnvCtx}
    {extCalls : TracedCallEnv Prop_ T.arch.DivW}
    {extInd : TracedCallIndEnv Prop_ T.arch.DivW}
    {cfg : T.arch.CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect T.arch.DivW) → Prop}
    {h1 h2 : TracedCallHandler Prop_ T.arch.DivW}
    (hLe : ∀ sym cc a t f1 f2,
      (∀ r t', T.arch.logic.Entails (f1 r t') (f2 r t')) →
      T.arch.logic.Entails (h1 sym cc a t f1) (h2 sym cc a t f2))
    (h2Mono : TracedCallHandlerMono T.arch.logic h2)
    (sym : SymId) (cc : CallConvId) (args : List Val) (tr : List (AsmCore.Effect T.arch.DivW))
    {k1 k2 : List Val → List (AsmCore.Effect T.arch.DivW) → Prop_}
    (hk : ∀ r t', T.arch.logic.Entails (k1 r t') (k2 r t')) :
    T.arch.logic.Entails
      (wpTracedProgCallStep T P hwCompileOf envCtx extCalls extInd cfg onExit h1 sym cc args tr k1)
      (wpTracedProgCallStep T P hwCompileOf envCtx extCalls extInd cfg onExit h2 sym cc args tr k2) := by
  let L := T.arch.logic
  letI : IpmLogic Prop_ := L
  unfold wpTracedProgCallStep
  refine uninitBupd_mono L ?_
  cases P.fns sym with
  | none => exact extTracedCallHandler_mono T extCalls sym cc args tr k1 k2 hk
  | some mf =>
      refine IpmLogic.sepConj_mono_right _ (L.sepForallT_intro fun ab =>
        L.entails_trans (L.sepForallT_elim _ ab)
          (IpmLogic.sepImp_mono (L.entails_refl _)
            (IpmLogic.sepImp_mono (L.entails_refl _) ?_)))
      exact wpTracedFn_mono hLe h2Mono (fun _ _ h => h)
        (fun rets delta => L.bupd_mono (IpmLogic.sepConj_mono_right _ (hk rets _)))
        (fun rets delta => L.bupd_mono (IpmLogic.sepConj_mono_right _ (hk rets _)))
        args []

/-- Whole-program trace-threaded call WP for a multi-function `MidProg` (Knaster-Tarski LFP
    over `wpTracedProgCallStep`).

    **Constant-time soundness caveat**: `wpTracedProgCall` is parameterized by an arbitrary
    IR-to-hardware trace compiler `hwCompileOf`. Constant-time soundness requires pairing
    `wpTracedProgCall` with a linked target-ISA lowering proof (such as `Arm64ProgLinkedTraced`)
    that pins `hwCompileOf sym` to the actual compiled machine trace of every symbol `sym`;
    instantiating `wpTracedProgCall` standalone with a degenerate/constant `hwCompileOf` would
    collapse callee deltas without a machine lowering proof. -/
@[expose] def wpTracedProgCall {Prop_ : Type} (T : TracedArch Prop_)
    (P : MidProg)
    (hwCompileOf : SymId → List (AsmCore.Effect T.arch.DivW) → List (AsmCore.Effect T.arch.DivW))
    (envCtx : T.arch.EnvCtx)
    (extCalls : TracedCallEnv Prop_ T.arch.DivW)
    (extInd : TracedCallIndEnv Prop_ T.arch.DivW)
    (cfg : T.arch.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect T.arch.DivW) → Prop) :
    TracedCallHandler Prop_ T.arch.DivW :=
  let L := T.arch.logic
  fun sym cc args tr k =>
    L.sepForallT fun Φ : TracedCallHandler Prop_ T.arch.DivW =>
      L.sepImp
        (L.pure (TracedCallHandlerMono L Φ ∧
          TracedCallHandlerLe L
            (wpTracedProgCallStep T P hwCompileOf envCtx extCalls extInd cfg onExit Φ) Φ))
        (Φ sym cc args tr k)

/-- Induction principle for `wpTracedProgCall` (requires monotone invariant `Φ`). -/
theorem wpTracedProgCall_ind {Prop_ : Type} {T : TracedArch Prop_}
    {P : MidProg}
    {hwCompileOf : SymId → List (AsmCore.Effect T.arch.DivW) → List (AsmCore.Effect T.arch.DivW)}
    {envCtx : T.arch.EnvCtx}
    {extCalls : TracedCallEnv Prop_ T.arch.DivW}
    {extInd : TracedCallIndEnv Prop_ T.arch.DivW}
    {cfg : T.arch.CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect T.arch.DivW) → Prop}
    (Φ : TracedCallHandler Prop_ T.arch.DivW)
    (hMono : TracedCallHandlerMono T.arch.logic Φ)
    (hClosed : TracedCallHandlerLe T.arch.logic
      (wpTracedProgCallStep T P hwCompileOf envCtx extCalls extInd cfg onExit Φ) Φ) :
    TracedCallHandlerLe T.arch.logic
      (wpTracedProgCall T P hwCompileOf envCtx extCalls extInd cfg onExit) Φ := by
  let L := T.arch.logic
  letI : IpmLogic Prop_ := L
  intro sym cc args tr k
  unfold wpTracedProgCall
  refine L.entails_trans (L.sepForallT_elim _ Φ) ?_
  refine L.entails_trans (L.pure_sepConj_intro_left (And.intro hMono hClosed) (L.entails_refl _)) ?_
  exact IpmLogic.sepImp_mp_symm _ _

/-- Monotonicity of `wpTracedProgCall` in its continuation. -/
theorem wpTracedProgCall_mono {Prop_ : Type} {T : TracedArch Prop_}
    {P : MidProg}
    {hwCompileOf : SymId → List (AsmCore.Effect T.arch.DivW) → List (AsmCore.Effect T.arch.DivW)}
    {envCtx : T.arch.EnvCtx}
    {extCalls : TracedCallEnv Prop_ T.arch.DivW}
    {extInd : TracedCallIndEnv Prop_ T.arch.DivW}
    {cfg : T.arch.CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect T.arch.DivW) → Prop} :
    TracedCallHandlerMono T.arch.logic
      (wpTracedProgCall T P hwCompileOf envCtx extCalls extInd cfg onExit) := by
  let L := T.arch.logic
  letI : IpmLogic Prop_ := L
  intro sym cc args tr k1 k2 hk
  unfold wpTracedProgCall
  refine L.sepForallT_intro fun Φ => L.sepImp_intro ?_
  rw [L.sepConj_comm]
  refine L.pure_sepConj_elim_left fun ⟨hM, hC⟩ => ?_
  refine L.entails_trans (L.sepForallT_elim _ Φ) ?_
  refine L.entails_trans (L.pure_sepConj_intro_left (And.intro hM hC) (L.entails_refl _)) ?_
  refine L.entails_trans (IpmLogic.sepImp_mp_symm _ _) ?_
  exact hM sym cc args tr k1 k2 hk

/-- Knaster-Tarski fold/unfold rule for `wpTracedProgCall`. -/
theorem wpTracedProgCall_unfold {Prop_ : Type} {T : TracedArch Prop_}
    {P : MidProg}
    {hwCompileOf : SymId → List (AsmCore.Effect T.arch.DivW) → List (AsmCore.Effect T.arch.DivW)}
    {envCtx : T.arch.EnvCtx}
    {extCalls : TracedCallEnv Prop_ T.arch.DivW}
    {extInd : TracedCallIndEnv Prop_ T.arch.DivW}
    {cfg : T.arch.CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect T.arch.DivW) → Prop} :
    TracedCallHandlerLe T.arch.logic
      (wpTracedProgCallStep T P hwCompileOf envCtx extCalls extInd cfg onExit
        (wpTracedProgCall T P hwCompileOf envCtx extCalls extInd cfg onExit))
      (wpTracedProgCall T P hwCompileOf envCtx extCalls extInd cfg onExit) := by
  let L := T.arch.logic
  letI : IpmLogic Prop_ := L
  intro sym cc args tr k
  unfold wpTracedProgCall
  refine L.sepForallT_intro fun Φ => L.sepImp_intro ?_
  rw [L.sepConj_comm]
  refine L.pure_sepConj_elim_left fun ⟨hM, hC⟩ => ?_
  refine L.entails_trans
    (wpTracedProgCallStep_mono
      (fun s c a t f1 f2 hf =>
        L.entails_trans (wpTracedProgCall_ind Φ hM hC s c a t f1) (hM s c a t f1 f2 hf))
      hM sym cc args tr (fun _ _ => L.entails_refl _))
    (hC sym cc args tr k)

/-- Left frame rule on `wpTracedOp` when `callRec` and `T.arch.wpSyscall` satisfy left framing. -/
theorem wpTracedOp_frame_l {Prop_ : Type} {T : TracedArch Prop_}
    {envCtx : T.arch.EnvCtx} {cfg : T.arch.CallCfg}
    {callRec : TracedCallHandler Prop_ T.arch.DivW}
    {callInd : TracedCallIndEnv Prop_ T.arch.DivW}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect T.arch.DivW) → Prop}
    (hCallFrame : ∀ (R : Prop_) sym cc args tr k,
      T.arch.logic.Entails (T.arch.logic.sepConj R (callRec sym cc args tr k))
        (callRec sym cc args tr fun rets tr' => T.arch.logic.sepConj R (k rets tr')))
    (hSyscFrame : ∀ (R : Prop_) nr args k,
      T.arch.logic.Entails (T.arch.logic.sepConj R (T.arch.wpSyscall .traced cfg onExit nr args k))
        (T.arch.wpSyscall .traced cfg onExit nr args fun r => T.arch.logic.sepConj R (k r)))
    (R : Prop_) (op : Op) (env : List Val) (tr : List (AsmCore.Effect T.arch.DivW))
    (k : List Val → List (AsmCore.Effect T.arch.DivW) → Prop_) :
    T.arch.logic.Entails
      (T.arch.logic.sepConj R (wpTracedOp T envCtx cfg callRec callInd ab onExit op env tr k))
      (wpTracedOp T envCtx cfg callRec callInd ab onExit op env tr fun env' tr' =>
        T.arch.logic.sepConj R (k env' tr')) := by
  let L := T.arch.logic
  letI : IpmLogic Prop_ := L
  cases op with
  | pure pop args =>
      dsimp only [wpTracedOp]
      cases pop with
      | bin bop w =>
          cases hDiv : bop.isDiv
          · simpa only [hDiv, Bool.false_eq_true, ↓reduceIte] using L.entails_refl _
          · simpa only [hDiv, ↓reduceIte] using effStep_frame_l R
      | _ => exact L.entails_refl _
  | undef ty =>
      dsimp only [wpTracedOp]
      refine L.sepForallT_intro fun v => L.sepImp_intro ?_
      rw [L.sepConj_assoc]
      refine IpmLogic.sepConj_mono_right R ?_
      refine L.entails_trans (IpmLogic.sepConj_mono_left _ (L.sepForallT_elim _ v)) ?_
      exact IpmLogic.sepImp_mp _ _
  | assert cond =>
      dsimp only [wpTracedOp]
      rw [← L.sepConj_assoc, L.sepConj_comm R (L.pure _), L.sepConj_assoc]
      exact L.entails_refl _
  | load w addr =>
      dsimp only [wpTracedOp]
      refine L.entails_trans (effStep_frame_l R) (effStep_mono fun tr' => ?_)
      rw [L.sepConj_comm R, L.sepOr_sepConj_left]
      refine L.sepOr_elim ?_ ?_
      · refine L.entails_trans ?_ (L.sepOr_intro_left _ _)
        rw [IpmLogic.sepExistsT_sepConj_left]
        refine L.sepExistsT_elim fun dq => L.entails_trans ?_ (L.sepExistsT_intro _ dq)
        rw [IpmLogic.sepExistsT_sepConj_left]
        refine L.sepExistsT_elim fun bs => L.entails_trans ?_ (L.sepExistsT_intro _ bs)
        rw [L.sepConj_assoc, L.sepConj_assoc]
        refine IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_right _ (L.sepImp_intro ?_))
        rw [L.sepConj_comm _ R, L.sepConj_assoc]
        exact IpmLogic.sepConj_mono_right R (IpmLogic.sepImp_mp _ _)
      · refine L.entails_trans ?_ (L.sepOr_intro_right _ _)
        rw [L.sepConj_comm _ R, ← L.sepConj_assoc, L.sepConj_comm R (L.ptsToUninit _ _), L.sepConj_assoc]
        refine IpmLogic.sepConj_mono_right _ (L.sepForallT_intro fun bs => L.sepImp_intro (L.sepImp_intro ?_))
        rw [L.sepConj_assoc, L.sepConj_assoc]
        refine IpmLogic.sepConj_mono_right R ?_
        rw [← L.sepConj_assoc]
        refine L.entails_trans (IpmLogic.sepConj_mono_left _
          (L.entails_trans (IpmLogic.sepConj_mono_left _ (L.sepForallT_elim _ bs))
            (IpmLogic.sepImp_mp _ _))) ?_
        exact IpmLogic.sepImp_mp _ _
  | store w addr val =>
      dsimp only [wpTracedOp]
      refine L.entails_trans (effStep_frame_l R) (effStep_mono fun tr' => ?_)
      refine L.entails_trans (L.bupd_frame_l R _) (L.bupd_mono ?_)
      rw [← L.sepConj_assoc, L.sepConj_comm R (wpWritable _ _ _), L.sepConj_assoc]
      refine IpmLogic.sepConj_mono_right _ (L.sepImp_intro ?_)
      rw [L.sepConj_assoc]
      exact IpmLogic.sepConj_mono_right R (IpmLogic.sepImp_mp _ _)
  | loadAtm w ord addr =>
      dsimp only [wpTracedOp]
      refine L.entails_trans (effStep_frame_l R) (effStep_mono fun tr' => ?_)
      rw [L.sepConj_comm R, IpmLogic.sepExistsT_sepConj_left]
      refine L.sepExistsT_elim fun dq => L.entails_trans ?_ (L.sepExistsT_intro _ dq)
      rw [IpmLogic.sepExistsT_sepConj_left]
      refine L.sepExistsT_elim fun bs => L.entails_trans ?_ (L.sepExistsT_intro _ bs)
      rw [L.sepConj_assoc, L.sepConj_assoc]
      refine IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_right _ (L.sepImp_intro ?_))
      rw [L.sepConj_comm _ R, L.sepConj_assoc]
      exact IpmLogic.sepConj_mono_right R (IpmLogic.sepImp_mp _ _)
  | storeAtm w ord addr val =>
      dsimp only [wpTracedOp]
      refine L.entails_trans (effStep_frame_l R) (effStep_mono fun tr' => ?_)
      refine L.entails_trans (L.bupd_frame_l R _) (L.bupd_mono ?_)
      rw [← L.sepConj_assoc, L.sepConj_comm R (wpWritable _ _ _), L.sepConj_assoc]
      refine IpmLogic.sepConj_mono_right _ (L.sepImp_intro ?_)
      rw [L.sepConj_assoc]
      exact IpmLogic.sepConj_mono_right R (IpmLogic.sepImp_mp _ _)
  | rmwAtm rop w ord addr val =>
      dsimp only [wpTracedOp]
      refine L.entails_trans (effStep_frame_l R) (effStep_mono fun tr1 =>
        L.entails_trans (effStep_frame_l R) (effStep_mono fun tr2 => ?_))
      rw [L.sepConj_comm R, IpmLogic.sepExistsT_sepConj_left]
      refine L.sepExistsT_elim fun bs => L.entails_trans ?_ (L.sepExistsT_intro _ bs)
      rw [L.sepConj_assoc, L.sepConj_assoc]
      refine IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_right _ (L.sepImp_intro ?_))
      rw [L.sepConj_comm _ R, L.sepConj_assoc]
      exact IpmLogic.sepConj_mono_right R (IpmLogic.sepImp_mp _ _)
  | casAtm w os of addr exp des =>
      dsimp only [wpTracedOp]
      refine L.entails_trans (effStep_frame_l R) (effStep_mono fun tr1 => ?_)
      rw [L.sepConj_comm R, IpmLogic.sepExistsT_sepConj_left]
      refine L.sepExistsT_elim fun bs => L.entails_trans ?_ (L.sepExistsT_intro _ bs)
      rw [L.sepConj_assoc]
      refine IpmLogic.sepConj_mono_right _ ?_
      rw [L.sepConj_comm _ R]
      split
      · refine L.entails_trans (effStep_frame_l R) (effStep_mono fun tr2 => ?_)
        rw [← L.sepConj_assoc, L.sepConj_comm R (L.ptsTo _ _ _), L.sepConj_assoc]
        refine IpmLogic.sepConj_mono_right _ (L.sepImp_intro ?_)
        rw [L.sepConj_assoc]
        exact IpmLogic.sepConj_mono_right R (IpmLogic.sepImp_mp _ _)
      · rw [← L.sepConj_assoc, L.sepConj_comm R (L.ptsTo _ _ _), L.sepConj_assoc]
        refine IpmLogic.sepConj_mono_right _ (L.sepImp_intro ?_)
        rw [L.sepConj_assoc]
        exact IpmLogic.sepConj_mono_right R (IpmLogic.sepImp_mp _ _)
  | loadExcl w ord addr =>
      dsimp only [wpTracedOp]
      refine L.entails_trans (effStep_frame_l R) (effStep_mono fun tr' => ?_)
      rw [L.sepConj_comm R, IpmLogic.sepExistsT_sepConj_left]
      refine L.sepExistsT_elim fun dq => L.entails_trans ?_ (L.sepExistsT_intro _ dq)
      rw [IpmLogic.sepExistsT_sepConj_left]
      refine L.sepExistsT_elim fun bs => L.entails_trans ?_ (L.sepExistsT_intro _ bs)
      rw [L.sepConj_assoc, L.sepConj_assoc]
      refine IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_right _ (L.sepImp_intro ?_))
      rw [L.sepConj_comm _ R, L.sepConj_assoc]
      exact IpmLogic.sepConj_mono_right R (IpmLogic.sepImp_mp _ _)
  | storeExcl w ord addr val =>
      dsimp only [wpTracedOp]
      rw [L.sepConj_comm R, IpmLogic.sepExistsT_sepConj_left]
      refine L.sepExistsT_elim fun fuel => L.entails_trans ?_ (L.sepExistsT_intro _ fuel)
      rw [L.sepConj_assoc]
      refine IpmLogic.sepConj_mono_right _ ?_
      rw [L.sepConj_comm _ R]
      refine L.entails_trans (effStep_frame_l R) (effStep_mono fun tr' => ?_)
      rw [L.sepConj_comm R, L.sepOr_sepConj_left]
      refine L.sepOr_elim ?_ ?_
      · refine L.entails_trans ?_ (L.sepOr_intro_left _ _)
        rw [L.sepConj_comm _ R, ← L.sepConj_assoc, L.sepConj_comm R (L.ptsToUninit _ _), L.sepConj_assoc]
        refine IpmLogic.sepConj_mono_right _ (L.sepForallT_intro fun b => ?_)
        cases b
        · refine L.sepImp_intro (L.sepImp_intro (L.sepImp_intro ?_))
          rw [L.sepConj_assoc, L.sepConj_assoc, L.sepConj_assoc]
          refine IpmLogic.sepConj_mono_right R ?_
          rw [← L.sepConj_assoc, ← L.sepConj_assoc]
          refine L.entails_trans (IpmLogic.sepConj_mono_left _
            (L.entails_trans (IpmLogic.sepConj_mono_left _
              (L.entails_trans (IpmLogic.sepConj_mono_left _ (L.sepForallT_elim _ false))
                (IpmLogic.sepImp_mp _ _)))
              (IpmLogic.sepImp_mp _ _))) ?_
          exact IpmLogic.sepImp_mp _ _
        · refine L.sepImp_intro ?_
          rw [L.sepConj_assoc]
          exact IpmLogic.sepConj_mono_right R
            (L.entails_trans (IpmLogic.sepConj_mono_left _ (L.sepForallT_elim _ true))
              (IpmLogic.sepImp_mp _ _))
      · refine L.entails_trans ?_ (L.sepOr_intro_right _ _)
        rw [IpmLogic.sepExistsT_sepConj_left]
        refine L.sepExistsT_elim fun bs => L.entails_trans ?_ (L.sepExistsT_intro _ bs)
        rw [L.sepConj_assoc, L.sepConj_assoc]
        refine IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_right _
          (L.sepForallT_intro fun b => ?_))
        cases b
        · refine L.sepImp_intro (L.sepImp_intro (L.sepImp_intro ?_))
          rw [L.sepConj_comm _ R, L.sepConj_assoc, L.sepConj_assoc, L.sepConj_assoc]
          refine IpmLogic.sepConj_mono_right R ?_
          rw [← L.sepConj_assoc, ← L.sepConj_assoc]
          refine L.entails_trans (IpmLogic.sepConj_mono_left _
            (L.entails_trans (IpmLogic.sepConj_mono_left _
              (L.entails_trans (IpmLogic.sepConj_mono_left _ (L.sepForallT_elim _ false))
                (IpmLogic.sepImp_mp _ _)))
              (IpmLogic.sepImp_mp _ _))) ?_
          exact IpmLogic.sepImp_mp _ _
        · refine L.sepImp_intro ?_
          rw [L.sepConj_comm _ R, L.sepConj_assoc]
          exact IpmLogic.sepConj_mono_right R
            (L.entails_trans (IpmLogic.sepConj_mono_left _ (L.sepForallT_elim _ true))
              (IpmLogic.sepImp_mp _ _))
  | call sym cc args =>
      dsimp only [wpTracedOp]
      exact hCallFrame R sym cc _ tr _
  | callInd target cc args =>
      dsimp only [wpTracedOp]
      refine L.entails_trans (effStep_frame_l R) (effStep_mono fun tr' => ?_)
      rw [L.sepConj_comm R, IpmLogic.sepExistsT_sepConj_left]
      refine L.sepExistsT_elim fun spec => L.entails_trans ?_ (L.sepExistsT_intro _ spec)
      rw [L.sepConj_assoc, L.sepConj_assoc]
      refine IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_right _
        (L.sepForallT_intro fun rets => L.sepForallT_intro fun delta => L.sepImp_intro ?_))
      rw [L.sepConj_comm _ R, L.sepConj_assoc]
      exact IpmLogic.sepConj_mono_right R
        (L.entails_trans (IpmLogic.sepConj_mono_left _
          (L.entails_trans (L.sepForallT_elim _ rets) (L.sepForallT_elim _ delta)))
          (IpmLogic.sepImp_mp _ _))
  | syscall nr args =>
      dsimp only [wpTracedOp]
      exact L.entails_trans (effStep_frame_l R) (effStep_mono fun tr' => hSyscFrame R _ _ _)
  | isaRaw id args =>
      dsimp only [wpTracedOp]
      cases T.arch.rawTable id with
      | none =>
          rw [L.sepConj_comm]; exact L.pure_sepConj_elim_left False.elim
      | some entry =>
          rcases entry with ⟨_eff, timing, retTys⟩
          cases timing with
          | ditSafe =>
              refine L.sepForallT_intro fun outs => L.sepImp_intro ?_
              rw [L.sepConj_assoc]
              exact IpmLogic.sepConj_mono_right R
                (L.entails_trans (IpmLogic.sepConj_mono_left _ (L.sepForallT_elim _ outs))
                  (IpmLogic.sepImp_mp _ _))
          | leakInputs =>
              refine L.entails_trans (effStep_frame_l R) (effStep_mono fun tr' =>
                L.sepForallT_intro fun outs => L.sepImp_intro ?_)
              rw [L.sepConj_assoc]
              exact IpmLogic.sepConj_mono_right R
                (L.entails_trans (IpmLogic.sepConj_mono_left _ (L.sepForallT_elim _ outs))
                  (IpmLogic.sepImp_mp _ _))
          | varTime =>
              rw [effStep_rawVarTime, L.sepConj_comm]
              exact L.pure_sepConj_elim_left False.elim

/-- Left frame rule on `wpTracedOps`. -/
theorem wpTracedOps_frame_l {Prop_ : Type} {T : TracedArch Prop_}
    {envCtx : T.arch.EnvCtx} {cfg : T.arch.CallCfg}
    {callRec : TracedCallHandler Prop_ T.arch.DivW}
    {callInd : TracedCallIndEnv Prop_ T.arch.DivW}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect T.arch.DivW) → Prop}
    (hCallMono : TracedCallHandlerMono T.arch.logic callRec)
    (hCallFrame : ∀ (R : Prop_) sym cc args tr k,
      T.arch.logic.Entails (T.arch.logic.sepConj R (callRec sym cc args tr k))
        (callRec sym cc args tr fun rets tr' => T.arch.logic.sepConj R (k rets tr')))
    (hSyscFrame : ∀ (R : Prop_) nr args k,
      T.arch.logic.Entails (T.arch.logic.sepConj R (T.arch.wpSyscall .traced cfg onExit nr args k))
        (T.arch.wpSyscall .traced cfg onExit nr args fun r => T.arch.logic.sepConj R (k r)))
    (R : Prop_) (ops : List Op) (env : List Val) (tr : List (AsmCore.Effect T.arch.DivW))
    (k : List Val → List (AsmCore.Effect T.arch.DivW) → Prop_) :
    T.arch.logic.Entails
      (T.arch.logic.sepConj R (wpTracedOps T envCtx cfg callRec callInd ab onExit ops env tr k))
      (wpTracedOps T envCtx cfg callRec callInd ab onExit ops env tr fun env' tr' =>
        T.arch.logic.sepConj R (k env' tr')) := by
  induction ops generalizing env tr with
  | nil => exact T.arch.logic.entails_refl _
  | cons op rest ih =>
      exact T.arch.logic.entails_trans
        (wpTracedOp_frame_l hCallFrame hSyscFrame R op env tr _)
        (wpTracedOp_mono (fun s c a t f1 f2 hf => hCallMono s c a t f1 f2 hf)
          (fun _ _ h => h) fun env' tr' => ih env' tr')

/-- Left frame rule on `wpTracedTerm`. -/
theorem wpTracedTerm_frame_l {Prop_ : Type} {T : TracedArch Prop_}
    {envCtx : T.arch.EnvCtx}
    {callRec : TracedCallHandler Prop_ T.arch.DivW}
    {callInd : TracedCallIndEnv Prop_ T.arch.DivW}
    {blkId : BlockId}
    (hCallFrame : ∀ (R : Prop_) sym cc args tr k,
      T.arch.logic.Entails (T.arch.logic.sepConj R (callRec sym cc args tr k))
        (callRec sym cc args tr fun rets tr' => T.arch.logic.sepConj R (k rets tr')))
    (R : Prop_)
    (jump : BlockId → List Val → List (AsmCore.Effect T.arch.DivW) → Prop_)
    (post tailPost : List Val → List (AsmCore.Effect T.arch.DivW) → Prop_)
    (t : Term) (env : List Val) (tr : List (AsmCore.Effect T.arch.DivW)) :
    T.arch.logic.Entails
      (T.arch.logic.sepConj R (wpTracedTerm T envCtx callRec callInd blkId jump post tailPost t env tr))
      (wpTracedTerm T envCtx callRec callInd blkId
        (fun b vs tr' => T.arch.logic.sepConj R (jump b vs tr'))
        (fun vs tr' => T.arch.logic.sepConj R (post vs tr'))
        (fun vs tr' => T.arch.logic.sepConj R (tailPost vs tr'))
        t env tr) := by
  let L := T.arch.logic
  letI : IpmLogic Prop_ := L
  cases t with
  | br tgt args => exact L.entails_refl _
  | condBr c tb ta fb fa =>
      dsimp only [wpTracedTerm]
      refine L.entails_trans (effStep_frame_l R) (effStep_mono fun tr' => ?_)
      split <;> exact L.entails_refl _
  | switch sc arms defTgt =>
      dsimp only [wpTracedTerm]
      cases arms[(envGet env sc).asNat]? with
      | some p => exact effStep_frame_l R
      | none =>
          cases defTgt with
          | some p => exact effStep_frame_l R
          | none =>
              rw [L.sepConj_comm]; exact L.pure_sepConj_elim_left False.elim
  | ret vals => exact L.entails_refl _
  | tailCall sym cc args => exact hCallFrame R sym cc _ tr tailPost
  | tailCallInd tgt cc args =>
      dsimp only [wpTracedTerm]
      refine L.entails_trans (effStep_frame_l R) (effStep_mono fun tr' => ?_)
      rw [L.sepConj_comm R, IpmLogic.sepExistsT_sepConj_left]
      refine L.sepExistsT_elim fun spec => L.entails_trans ?_ (L.sepExistsT_intro _ spec)
      rw [L.sepConj_assoc, L.sepConj_assoc]
      refine IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_right _
        (L.sepForallT_intro fun rets => L.sepForallT_intro fun delta => L.sepImp_intro ?_))
      rw [L.sepConj_comm _ R, L.sepConj_assoc]
      exact IpmLogic.sepConj_mono_right R
        (L.entails_trans (IpmLogic.sepConj_mono_left _
          (L.entails_trans (L.sepForallT_elim _ rets) (L.sepForallT_elim _ delta)))
          (IpmLogic.sepImp_mp _ _))
  | unreachable =>
      rw [L.sepConj_comm]; exact L.pure_sepConj_elim_left False.elim

/-- Left frame rule on `wpTracedBlock`. -/
theorem wpTracedBlock_frame_l {Prop_ : Type} {T : TracedArch Prop_}
    {envCtx : T.arch.EnvCtx} {cfg : T.arch.CallCfg}
    {callRec : TracedCallHandler Prop_ T.arch.DivW}
    {callInd : TracedCallIndEnv Prop_ T.arch.DivW}
    {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → List (AsmCore.Effect T.arch.DivW) → Prop_}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect T.arch.DivW) → Prop}
    (hCallMono : TracedCallHandlerMono T.arch.logic callRec)
    (hCallFrame : ∀ (R : Prop_) sym cc args tr k,
      T.arch.logic.Entails (T.arch.logic.sepConj R (callRec sym cc args tr k))
        (callRec sym cc args tr fun rets tr' => T.arch.logic.sepConj R (k rets tr')))
    (hSyscFrame : ∀ (R : Prop_) nr args k,
      T.arch.logic.Entails (T.arch.logic.sepConj R (T.arch.wpSyscall .traced cfg onExit nr args k))
        (T.arch.wpSyscall .traced cfg onExit nr args fun r => T.arch.logic.sepConj R (k r)))
    (R : Prop_) (blkId : BlockId) (args : List Val) (tr : List (AsmCore.Effect T.arch.DivW)) :
    T.arch.logic.Entails
      (T.arch.logic.sepConj R
        (wpTracedBlock T envCtx cfg callRec callInd fn ab post tailPost onExit blkId args tr))
      (wpTracedBlock T envCtx cfg callRec callInd fn ab
        (fun vs tr' => T.arch.logic.sepConj R (post vs tr'))
        (fun vs tr' => T.arch.logic.sepConj R (tailPost vs tr'))
        onExit blkId args tr) := by
  let L := T.arch.logic
  letI : IpmLogic Prop_ := L
  have hInd : L.Entails
      (wpTracedBlock T envCtx cfg callRec callInd fn ab post tailPost onExit blkId args tr)
      (L.sepImp R (wpTracedBlock T envCtx cfg callRec callInd fn ab
        (fun vs tr' => L.sepConj R (post vs tr'))
        (fun vs tr' => L.sepConj R (tailPost vs tr'))
        onExit blkId args tr)) := by
    refine wpTracedBlock_ind
      (fun b vs t => L.sepImp R (wpTracedBlock T envCtx cfg callRec callInd fn ab
        (fun vs' tr' => L.sepConj R (post vs' tr'))
        (fun vs' tr' => L.sepConj R (tailPost vs' tr'))
        onExit b vs t))
      (fun b vs t => L.sepImp_intro ?_) blkId args tr
    rw [L.sepConj_comm]
    refine L.entails_trans ?_ (wpTracedBlock_unfold hCallMono b vs t)
    unfold wpTracedBlockStep
    cases fn.blocks[b]? with
    | none => rw [L.sepConj_comm]; exact L.pure_sepConj_elim_left False.elim
    | some blk =>
        refine L.entails_trans (effStep_frame_l R) (effStep_mono fun tr' => ?_)
        refine L.entails_trans (wpTracedOps_frame_l hCallMono hCallFrame hSyscFrame R blk.ops _ tr' _) ?_
        refine wpTracedOps_mono (fun s c a t0 f1 f2 hf => hCallMono s c a t0 f1 f2 hf)
          (fun _ _ h => h) fun env' tr'' => ?_
        refine L.entails_trans (wpTracedTerm_frame_l hCallFrame R _ post tailPost blk.term env' tr'') ?_
        exact wpTracedTerm_mono (fun s c a t0 f1 f2 hf => hCallMono s c a t0 f1 f2 hf)
          (fun b' vs' tr''' => IpmLogic.sepImp_mp_symm _ _)
          (fun _ _ => L.entails_refl _)
          (fun _ _ => L.entails_refl _)
  exact L.entails_trans (IpmLogic.sepConj_mono_right R hInd) (IpmLogic.sepImp_mp_symm _ _)

/-- Left frame rule on `wpTracedProgCall`. -/
theorem wpTracedProgCall_frame_l {Prop_ : Type} {T : TracedArch Prop_}
    {P : MidProg}
    {hwCompileOf : SymId → List (AsmCore.Effect T.arch.DivW) → List (AsmCore.Effect T.arch.DivW)}
    {envCtx : T.arch.EnvCtx}
    {extCalls : TracedCallEnv Prop_ T.arch.DivW}
    {extInd : TracedCallIndEnv Prop_ T.arch.DivW}
    {cfg : T.arch.CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect T.arch.DivW) → Prop}
    [hSysc : HasSyscallFrame T.arch .traced]
    (R : Prop_) (sym : SymId) (cc : CallConvId) (args : List Val)
    (tr : List (AsmCore.Effect T.arch.DivW))
    (k : List Val → List (AsmCore.Effect T.arch.DivW) → Prop_) :
    T.arch.logic.Entails
      (T.arch.logic.sepConj R
        (wpTracedProgCall T P hwCompileOf envCtx extCalls extInd cfg onExit sym cc args tr k))
      (wpTracedProgCall T P hwCompileOf envCtx extCalls extInd cfg onExit sym cc args tr
        fun rets tr' => T.arch.logic.sepConj R (k rets tr')) := by
  let L := T.arch.logic
  letI : IpmLogic Prop_ := L
  let Φ : TracedCallHandler Prop_ T.arch.DivW :=
    fun s c a t k' =>
      L.sepForallT fun R' : Prop_ =>
        L.sepImp R' (wpTracedProgCall T P hwCompileOf envCtx extCalls extInd cfg onExit s c a t
          fun rets tr' => L.sepConj R' (k' rets tr'))
  have hΦMono : TracedCallHandlerMono L Φ := by
    intro s c a t k1 k2 hk
    refine L.sepForallT_intro fun R' => L.sepImp_intro ?_
    refine L.entails_trans (IpmLogic.sepConj_mono_left R' (L.sepForallT_elim _ R')) ?_
    refine L.entails_trans (IpmLogic.sepImp_mp _ _) ?_
    exact wpTracedProgCall_mono s c a t _ _ fun r t' => IpmLogic.sepConj_mono_right R' (hk r t')
  have hΦFrame : ∀ (R' : Prop_) s c a t k',
      L.Entails (L.sepConj R' (Φ s c a t k')) (Φ s c a t fun r t' => L.sepConj R' (k' r t')) := by
    intro R' s c a t k'
    refine L.sepForallT_intro fun R'' => L.sepImp_intro ?_
    have hStep : L.Entails (L.sepConj (L.sepConj R' (Φ s c a t k')) R'')
        (wpTracedProgCall T P hwCompileOf envCtx extCalls extInd cfg onExit s c a t
          fun r t' => L.sepConj (L.sepConj R'' R') (k' r t')) := by
      rw [L.sepConj_comm (L.sepConj R' _), ← L.sepConj_assoc]
      refine L.entails_trans (IpmLogic.sepConj_mono_right _ (L.sepForallT_elim _ (L.sepConj R'' R'))) ?_
      exact IpmLogic.sepImp_mp_symm _ _
    refine L.entails_trans hStep (wpTracedProgCall_mono s c a t _ _ fun r t' => ?_)
    rw [L.sepConj_assoc]; exact L.entails_refl _
  have hΦClosed : TracedCallHandlerLe L
      (wpTracedProgCallStep T P hwCompileOf envCtx extCalls extInd cfg onExit Φ) Φ := by
    intro s c a t k'
    refine L.sepForallT_intro fun R' => L.sepImp_intro ?_
    rw [L.sepConj_comm]
    refine L.entails_trans ?_ (wpTracedProgCall_unfold s c a t _)
    unfold wpTracedProgCallStep
    refine L.entails_trans (uninitBupd_frame_l L R' _) (uninitBupd_mono L ?_)
    cases P.fns s with
    | none =>
        unfold extTracedCallHandler
        rw [L.sepConj_comm R', IpmLogic.sepExistsT_sepConj_left]
        refine L.sepExistsT_elim fun spec => L.entails_trans ?_ (L.sepExistsT_intro _ spec)
        rw [L.sepConj_assoc, L.sepConj_assoc]
        refine IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_right _
          (L.sepForallT_intro fun rets => L.sepForallT_intro fun delta => L.sepImp_intro ?_))
        rw [L.sepConj_comm _ R', L.sepConj_assoc]
        exact IpmLogic.sepConj_mono_right R'
          (L.entails_trans (IpmLogic.sepConj_mono_left _
            (L.entails_trans (L.sepForallT_elim _ rets) (L.sepForallT_elim _ delta)))
            (IpmLogic.sepImp_mp _ _))
    | some mf =>
        rw [← L.sepConj_assoc, L.sepConj_comm R' (L.pure _), L.sepConj_assoc]
        refine IpmLogic.sepConj_mono_right _ (L.sepForallT_intro fun ab =>
          L.sepImp_intro (L.sepImp_intro ?_))
        have hBody : L.Entails
            (L.sepConj (L.sepConj (L.sepConj R'
              (L.sepForallT fun ab' => L.sepImp (L.pure (mf.abPred ab'))
                (L.sepImp (midAllocaRes L mf.fn.allocas ab')
                  (wpTracedFn T envCtx cfg Φ extInd mf.fn ab'
                    (fun rets delta => L.bupd (L.sepConj (midAllocaRes L mf.fn.allocas ab')
                      (k' rets (t ++ hwCompileOf s delta))))
                    (fun rets delta => L.bupd (L.sepConj (midAllocaRes L mf.fn.allocas ab')
                      (k' rets (t ++ hwCompileOf s delta))))
                    onExit a [])))) (L.pure (mf.abPred ab))) (midAllocaRes L mf.fn.allocas ab))
            (L.sepConj R'
              (wpTracedFn T envCtx cfg Φ extInd mf.fn ab
                (fun rets delta => L.bupd (L.sepConj (midAllocaRes L mf.fn.allocas ab)
                  (k' rets (t ++ hwCompileOf s delta))))
                (fun rets delta => L.bupd (L.sepConj (midAllocaRes L mf.fn.allocas ab)
                  (k' rets (t ++ hwCompileOf s delta))))
                onExit a [])) := by
          rw [L.sepConj_assoc, L.sepConj_assoc]
          refine IpmLogic.sepConj_mono_right R' ?_
          rw [← L.sepConj_assoc]
          refine L.entails_trans (IpmLogic.sepConj_mono_left _
            (L.entails_trans (IpmLogic.sepConj_mono_left _ (L.sepForallT_elim _ ab))
              (IpmLogic.sepImp_mp _ _))) ?_
          exact IpmLogic.sepImp_mp _ _
        refine L.entails_trans hBody ?_
        refine L.entails_trans
          (wpTracedBlock_frame_l hΦMono hΦFrame
            (fun R'' nr argVals kk => hSysc.frame_l cfg onExit R'' nr argVals kk)
            R' mf.fn.entry a []) ?_
        refine wpTracedFn_mono
          (fun s' c' a' t' f1 f2 hf =>
            L.entails_trans
              (L.entails_trans
                (L.sepForallT_elim
                  (fun R'' => L.sepImp R'' (wpTracedProgCall T P hwCompileOf envCtx extCalls extInd cfg onExit
                    s' c' a' t' (fun r' t'' => L.sepConj R'' (f1 r' t''))))
                  L.emp)
                (L.entails_trans (IpmLogic.entails_of_eq (L.emp_sepConj _).symm)
                  (IpmLogic.sepImp_mp_symm _ _)))
              (wpTracedProgCall_mono s' c' a' t'
                (fun r' t'' => L.sepConj L.emp (f1 r' t'')) f2 fun r' t'' =>
                L.entails_trans (IpmLogic.entails_of_eq (L.emp_sepConj _)) (hf r' t'')))
          wpTracedProgCall_mono (fun _ _ h => h) ?_ ?_ a []
        · intro rets delta
          refine L.entails_trans (L.bupd_frame_l R' _) (L.bupd_mono ?_)
          rw [← L.sepConj_assoc, L.sepConj_comm R', L.sepConj_assoc]; exact L.entails_refl _
        · intro rets delta
          refine L.entails_trans (L.bupd_frame_l R' _) (L.bupd_mono ?_)
          rw [← L.sepConj_assoc, L.sepConj_comm R', L.sepConj_assoc]; exact L.entails_refl _
  have hMain := wpTracedProgCall_ind Φ hΦMono hΦClosed sym cc args tr k
  refine L.entails_trans (IpmLogic.sepConj_mono_right R (L.entails_trans hMain (L.sepForallT_elim _ R))) ?_
  exact IpmLogic.sepImp_mp_symm _ _

/-! ## 4. Clean Stepping Rules (`TracedRules`) -/

section SteppingRules

variable {Prop_ : Type} {T : TracedArch Prop_}
  {envCtx : T.arch.EnvCtx} {cfg : T.arch.CallCfg}
  {callRec : TracedCallHandler Prop_ T.arch.DivW}
  {callInd : TracedCallIndEnv Prop_ T.arch.DivW}
  {ab : AllocaId → BitVec 64}
  {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect T.arch.DivW) → Prop}

/-- Enter block `blkId` in `wpTracedBlock`, advancing `tr` by `effs` from `T.leakToEffects? (.blockEntry blkId)`. -/
theorem wpTracedBlock_enter {fn : V4Fn}
    {post tailPost : List Val → List (AsmCore.Effect T.arch.DivW) → Prop_}
    {blkId : BlockId} {args revArgs : List Val} {tr : List (AsmCore.Effect T.arch.DivW)}
    {effs : List (AsmCore.Effect T.arch.DivW)} {blk : V4Block} {Pre Rest : Prop_}
    (hCallMono : TracedCallHandlerMono T.arch.logic callRec)
    (hBlk : fn.blocks[blkId]? = some blk)
    (hRev : args.reverse = revArgs)
    (hEff : T.leakToEffects? (.blockEntry blkId) = some effs)
    (hRes : T.arch.logic.Entails Pre (T.arch.logic.sepConj (T.leakRes (.blockEntry blkId)) Rest))
    (hBody : T.arch.logic.Entails Rest
      (wpTracedOps T envCtx cfg callRec callInd ab onExit blk.ops revArgs (tr ++ effs) fun env' tr' =>
        wpTracedTerm T envCtx callRec callInd blkId
          (wpTracedBlock T envCtx cfg callRec callInd fn ab post tailPost onExit)
          post tailPost blk.term env' tr')) :
    T.arch.logic.Entails Pre
      (wpTracedBlock T envCtx cfg callRec callInd fn ab post tailPost onExit blkId args tr) := by
  letI : IpmLogic Prop_ := T.arch.logic
  refine T.arch.logic.entails_trans ?_ (wpTracedBlock_unfold hCallMono blkId args tr)
  unfold wpTracedBlockStep effStep
  rw [hBlk, hEff, hRev]
  exact T.arch.logic.entails_trans hRes (IpmLogic.sepConj_mono_right _ hBody)

/-- Step an empty operation list `[]` in `wpTracedOps`. -/
theorem wpTracedOps_nil {env : List Val} {tr : List (AsmCore.Effect T.arch.DivW)}
    {k : List Val → List (AsmCore.Effect T.arch.DivW) → Prop_} {P : Prop_}
    (hCont : T.arch.logic.Entails P (k env tr)) :
    T.arch.logic.Entails P (wpTracedOps T envCtx cfg callRec callInd ab onExit [] env tr k) :=
  hCont

/-- Step a non-division pure op (`pop.isDiv = false`) in `wpTracedOps` (zero trace change). -/
theorem wpTracedOps_pure_nonDiv {pop : CorePureOp} {argVars : List VarId} {rest : List Op}
    {env : List Val} {tr : List (AsmCore.Effect T.arch.DivW)}
    {k : List Val → List (AsmCore.Effect T.arch.DivW) → Prop_} {P : Prop_}
    (hNonDiv : pop.isDiv = false)
    (hCont : T.arch.logic.Entails P
      (wpTracedOps T envCtx cfg callRec callInd ab onExit rest
        (evalCorePureOp (T.arch.symAddr envCtx) ab (T.arch.tlsBase cfg) pop (envGetList env argVars) :: env) tr k)) :
    T.arch.logic.Entails P
      (wpTracedOps T envCtx cfg callRec callInd ab onExit (.pure pop argVars :: rest) env tr k) := by
  dsimp only [wpTracedOps, wpTracedOp]
  cases pop with
  | bin bop w =>
      have hb : bop.isDiv = false := hNonDiv
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      exact hCont
  | _ => exact hCont

/-- Step a non-division pure op with an explicit evaluated value `val` (used by `traced_pure`). -/
theorem wpTracedOps_pure_nonDiv_eval {pop : CorePureOp} {argVars : List VarId} {rest : List Op}
    {env : List Val} {tr : List (AsmCore.Effect T.arch.DivW)} {val : Val}
    {k : List Val → List (AsmCore.Effect T.arch.DivW) → Prop_} {P : Prop_}
    (hNonDiv : pop.isDiv = false)
    (hEval : evalCorePureOp (T.arch.symAddr envCtx) ab (T.arch.tlsBase cfg) pop (envGetList env argVars) = val)
    (hCont : T.arch.logic.Entails P
      (wpTracedOps T envCtx cfg callRec callInd ab onExit rest (val :: env) tr k)) :
    T.arch.logic.Entails P
      (wpTracedOps T envCtx cfg callRec callInd ab onExit (.pure pop argVars :: rest) env tr k) :=
  wpTracedOps_pure_nonDiv hNonDiv (by rwa [hEval])

/-- Step an exact-width `Op.load`, explicitly appending `.memRead` to `tr`. -/
theorem wpTracedOps_load {w : MemW} {addrVar : VarId} {rest : List Op}
    {env : List Val} {tr effs : List (AsmCore.Effect T.arch.DivW)}
    {k : List Val → List (AsmCore.Effect T.arch.DivW) → Prop_}
    {a : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {Pre Rest : Prop_}
    (hAddr : (envGet env addrVar).as64 = a)
    (hLen : bs.length = w.bytes)
    (hEff : T.leakToEffects? (.memRead a w) = some effs)
    (hRes : T.arch.logic.Entails Pre
      (T.arch.logic.sepConj (T.leakRes (.memRead a w))
        (T.arch.logic.sepConj (T.arch.logic.ptsTo a dq bs) Rest)))
    (hCont : T.arch.logic.Entails (T.arch.logic.sepConj (T.arch.logic.ptsTo a dq bs) Rest)
      (wpTracedOps T envCtx cfg callRec callInd ab onExit rest (Val.decodeLE w bs :: env) (tr ++ effs) k)) :
    T.arch.logic.Entails Pre
      (wpTracedOps T envCtx cfg callRec callInd ab onExit (.load w addrVar :: rest) env tr k) := by
  let L := T.arch.logic
  letI : IpmLogic Prop_ := L
  dsimp only [wpTracedOps, wpTracedOp]
  rw [hAddr]
  unfold effStep
  rw [hEff]
  refine L.entails_trans hRes (IpmLogic.sepConj_mono_right _ ?_)
  refine L.entails_trans ?_ (L.sepOr_intro_left _ _)
  refine L.entails_trans ?_ (L.sepExistsT_intro _ dq)
  refine L.entails_trans ?_ (L.sepExistsT_intro _ bs)
  refine L.pure_sepConj_intro_left hLen (IpmLogic.sepConj_mono_right _ (L.sepImp_intro ?_))
  rw [L.sepConj_comm]
  exact hCont

/-- Step a general-width slice `Op.load` from `ptsTo base dq bs` at offset `off`. -/
theorem wpTracedOps_load_slice {w : MemW} {addrVar : VarId} {rest : List Op}
    {env : List Val} {tr effs : List (AsmCore.Effect T.arch.DivW)}
    {k : List Val → List (AsmCore.Effect T.arch.DivW) → Prop_}
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat} {Pre Rest : Prop_}
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hBound : off + w.bytes ≤ bs.length)
    (hEff : T.leakToEffects? (.memRead (base + BitVec.ofNat 64 off) w) = some effs)
    (hRes : T.arch.logic.Entails Pre
      (T.arch.logic.sepConj (T.leakRes (.memRead (base + BitVec.ofNat 64 off) w))
        (T.arch.logic.sepConj (T.arch.logic.ptsTo base dq bs) Rest)))
    (hCont : T.arch.logic.Entails (T.arch.logic.sepConj (T.arch.logic.ptsTo base dq bs) Rest)
      (wpTracedOps T envCtx cfg callRec callInd ab onExit rest
        (Val.decodeLE w ((bs.drop off).take w.bytes) :: env) (tr ++ effs) k)) :
    T.arch.logic.Entails Pre
      (wpTracedOps T envCtx cfg callRec callInd ab onExit (.load w addrVar :: rest) env tr k) := by
  let L := T.arch.logic
  letI : IpmLogic Prop_ := L
  have hFocus := AtomSep.IPM.EnvsEntails.ptsTo_focus_ro_wandG (L := L)
    (base := base) (dq := dq) (bs := bs) (off := off) (len := w.bytes) hBound
  have hLen : ((bs.drop off).take w.bytes).length = w.bytes := by
    simp [List.length_take, List.length_drop]; omega
  refine wpTracedOps_load (a := base + BitVec.ofNat 64 off) (dq := dq)
    (bs := (bs.drop off).take w.bytes)
    (Rest := L.sepConj (L.sepImp (L.ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take w.bytes))
      (L.ptsTo base dq bs)) Rest)
    hAddr hLen hEff ?_ ?_
  · refine L.entails_trans hRes (IpmLogic.sepConj_mono_right _ ?_)
    refine L.entails_trans (IpmLogic.sepConj_mono_left Rest hFocus) ?_
    rw [L.sepConj_assoc]; exact L.entails_refl _
  · rw [← L.sepConj_assoc]
    exact L.entails_trans (IpmLogic.sepConj_mono_left Rest (IpmLogic.sepImp_mp_symm _ _)) hCont

/-- Step an exact-width `Op.store` into initialized `ptsTo a .full oldBs`, appending `.memWrite` to `tr`. -/
theorem wpTracedOps_store {w : MemW} {addrVar valVar : VarId} {rest : List Op}
    {env : List Val} {tr effs : List (AsmCore.Effect T.arch.DivW)}
    {k : List Val → List (AsmCore.Effect T.arch.DivW) → Prop_}
    {a : BitVec 64} {oldBs : List (BitVec 8)} {v : Val} {Pre Rest : Prop_}
    (hAddr : (envGet env addrVar).as64 = a)
    (hVal : envGet env valVar = v)
    (hLen : oldBs.length = w.bytes)
    (hEff : T.leakToEffects? (.memWrite a w) = some effs)
    (hRes : T.arch.logic.Entails Pre
      (T.arch.logic.sepConj (T.leakRes (.memWrite a w))
        (T.arch.logic.sepConj (T.arch.logic.ptsTo a .full oldBs) Rest)))
    (hCont : T.arch.logic.Entails
      (T.arch.logic.sepConj (T.arch.logic.ptsTo a .full (Val.encodeLE w v)) Rest)
      (wpTracedOps T envCtx cfg callRec callInd ab onExit rest env (tr ++ effs) k)) :
    T.arch.logic.Entails Pre
      (wpTracedOps T envCtx cfg callRec callInd ab onExit (.store w addrVar valVar :: rest) env tr k) := by
  let L := T.arch.logic
  letI : IpmLogic Prop_ := L
  dsimp only [wpTracedOps, wpTracedOp]
  rw [hAddr, hVal]
  unfold effStep
  rw [hEff]
  refine L.entails_trans hRes (IpmLogic.sepConj_mono_right _ (L.entails_trans ?_ (L.bupd_intro _)))
  have hWr : L.Entails (L.ptsTo a .full oldBs) (wpWritable L a w.bytes) := by
    unfold wpWritable
    refine L.entails_trans ?_ (L.sepOr_intro_right _ _)
    refine L.entails_trans ?_ (L.sepExistsT_intro _ oldBs)
    exact L.pure_sepConj_intro_left hLen (L.entails_refl _)
  refine L.sepConj_mono hWr (L.sepImp_intro ?_)
  rw [L.sepConj_comm]; exact hCont

/-- Step a general-width slice `Op.store` into `ptsTo base .full bs` at offset `off`. -/
theorem wpTracedOps_store_slice {w : MemW} {addrVar valVar : VarId} {rest : List Op}
    {env : List Val} {tr effs : List (AsmCore.Effect T.arch.DivW)}
    {k : List Val → List (AsmCore.Effect T.arch.DivW) → Prop_}
    {base : BitVec 64} {bs : List (BitVec 8)} {off : Nat} {v : Val} {Pre Rest : Prop_}
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hVal : envGet env valVar = v)
    (hBound : off + w.bytes ≤ bs.length)
    (hEff : T.leakToEffects? (.memWrite (base + BitVec.ofNat 64 off) w) = some effs)
    (hRes : T.arch.logic.Entails Pre
      (T.arch.logic.sepConj (T.leakRes (.memWrite (base + BitVec.ofNat 64 off) w))
        (T.arch.logic.sepConj (T.arch.logic.ptsTo base .full bs) Rest)))
    (hCont : T.arch.logic.Entails
      (T.arch.logic.sepConj
        (T.arch.logic.ptsTo base .full (bs.take off ++ Val.encodeLE w v ++ bs.drop (off + w.bytes))) Rest)
      (wpTracedOps T envCtx cfg callRec callInd ab onExit rest env (tr ++ effs) k)) :
    T.arch.logic.Entails Pre
      (wpTracedOps T envCtx cfg callRec callInd ab onExit (.store w addrVar valVar :: rest) env tr k) := by
  let L := T.arch.logic
  letI : IpmLogic Prop_ := L
  have hFocus := AtomSep.IPM.EnvsEntails.ptsTo_focus_wandG (L := L)
    (base := base) (bs := bs) (off := off) (len := w.bytes) (endOff := off + w.bytes) rfl hBound
  have hLenOld : ((bs.drop off).take w.bytes).length = w.bytes := by
    simp [List.length_take, List.length_drop]; omega
  refine wpTracedOps_store (a := base + BitVec.ofNat 64 off)
    (oldBs := (bs.drop off).take w.bytes)
    (Rest := L.sepConj
      (L.sepForallT fun nb : List (BitVec 8) =>
        L.sepImp (L.pure (nb.length = w.bytes))
          (L.sepImp (L.ptsTo (base + BitVec.ofNat 64 off) .full nb)
            (L.ptsTo base .full (bs.take off ++ nb ++ bs.drop (off + w.bytes))))) Rest)
    hAddr hVal hLenOld hEff ?_ ?_
  · refine L.entails_trans hRes (IpmLogic.sepConj_mono_right _ ?_)
    refine L.entails_trans (IpmLogic.sepConj_mono_left Rest hFocus) ?_
    rw [L.sepConj_assoc]; exact L.entails_refl _
  · rw [← L.sepConj_assoc]
    refine L.entails_trans (IpmLogic.sepConj_mono_left Rest ?_) hCont
    refine L.entails_trans (IpmLogic.sepConj_mono_right _ (L.sepForallT_elim _ (Val.encodeLE w v))) ?_
    refine L.entails_trans (IpmLogic.sepConj_mono_right _
      (L.entails_trans (L.pure_sepConj_intro_left (Val.encodeLE_length w v) (L.entails_refl _))
        (IpmLogic.sepImp_mp_symm _ _))) ?_
    exact IpmLogic.sepImp_mp_symm _ _

/-- Step a `.ditSafe` `Op.isaRaw` island (zero trace change, zero leakage resource). -/
theorem wpTracedOps_isaRaw_ditSafe {id : RawId} {eff : RawEffect} {retTys : List Ty}
    {argVars : List VarId} {rest : List Op}
    {env : List Val} {tr : List (AsmCore.Effect T.arch.DivW)}
    {k : List Val → List (AsmCore.Effect T.arch.DivW) → Prop_} {P : Prop_} {ins : List Val}
    (hTab : T.arch.rawTable id = some (eff, .ditSafe, retTys))
    (hIns : envGetList env argVars = ins)
    (hCont : ∀ outs : List Val, T.arch.rawRel cfg id ins outs → outs.length = retTys.length →
      T.arch.logic.Entails P
        (wpTracedOps T envCtx cfg callRec callInd ab onExit rest (outs.reverse ++ env) tr k)) :
    T.arch.logic.Entails P
      (wpTracedOps T envCtx cfg callRec callInd ab onExit (.isaRaw id argVars :: rest) env tr k) := by
  let L := T.arch.logic
  dsimp only [wpTracedOps, wpTracedOp]
  rw [hTab, hIns]
  refine L.sepForallT_intro fun outs => L.sepImp_intro ?_
  rw [L.sepConj_comm]
  exact L.pure_sepConj_elim_left fun ⟨hRel, hLen⟩ => hCont outs hRel hLen

/-- Step a `.leakInputs` `Op.isaRaw` island, explicitly appending its `.rawInputs` effects to `tr`. -/
theorem wpTracedOps_isaRaw_leakInputs {id : RawId} {eff : RawEffect} {retTys : List Ty}
    {argVars : List VarId} {rest : List Op}
    {env : List Val} {tr effs : List (AsmCore.Effect T.arch.DivW)}
    {k : List Val → List (AsmCore.Effect T.arch.DivW) → Prop_} {Pre Rest : Prop_} {ins : List Val}
    (hTab : T.arch.rawTable id = some (eff, .leakInputs, retTys))
    (hIns : envGetList env argVars = ins)
    (hEff : T.leakToEffects? (.rawInputs id ins) = some effs)
    (hRes : T.arch.logic.Entails Pre (T.arch.logic.sepConj (T.leakRes (.rawInputs id ins)) Rest))
    (hCont : ∀ outs : List Val, T.arch.rawRel cfg id ins outs → outs.length = retTys.length →
      T.arch.logic.Entails Rest
        (wpTracedOps T envCtx cfg callRec callInd ab onExit rest (outs.reverse ++ env) (tr ++ effs) k)) :
    T.arch.logic.Entails Pre
      (wpTracedOps T envCtx cfg callRec callInd ab onExit (.isaRaw id argVars :: rest) env tr k) := by
  let L := T.arch.logic
  letI : IpmLogic Prop_ := L
  dsimp only [wpTracedOps, wpTracedOp]
  rw [hTab, hIns]
  unfold effStep
  rw [hEff]
  refine L.entails_trans hRes (IpmLogic.sepConj_mono_right _
    (L.sepForallT_intro fun outs => L.sepImp_intro ?_))
  rw [L.sepConj_comm]
  exact L.pure_sepConj_elim_left fun ⟨hRel, hLen⟩ => hCont outs hRel hLen

/-- Fail-closed elimination for any `.varTime` `Op.isaRaw` island. -/
theorem wpTracedOps_isaRaw_varTime_failClosed {id : RawId} {eff : RawEffect} {retTys : List Ty}
    {argVars : List VarId} {rest : List Op}
    {env : List Val} {tr : List (AsmCore.Effect T.arch.DivW)}
    {k : List Val → List (AsmCore.Effect T.arch.DivW) → Prop_}
    (hTab : T.arch.rawTable id = some (eff, .varTime, retTys)) :
    T.arch.logic.Entails
      (wpTracedOps T envCtx cfg callRec callInd ab onExit (.isaRaw id argVars :: rest) env tr k)
      (T.arch.logic.pure False) := by
  dsimp only [wpTracedOps, wpTracedOp]
  rw [hTab, effStep_rawVarTime]
  exact T.arch.logic.entails_refl _

/-- Step an unconditional branch `Term.br` (zero trace change). -/
theorem wpTracedTerm_br {blkId tgt : BlockId}
    {jump : BlockId → List Val → List (AsmCore.Effect T.arch.DivW) → Prop_}
    {post tailPost : List Val → List (AsmCore.Effect T.arch.DivW) → Prop_}
    {argVars : List VarId} {env vals : List Val} {tr : List (AsmCore.Effect T.arch.DivW)} {P : Prop_}
    (hVals : envGetList env argVars = vals)
    (hJump : T.arch.logic.Entails P (jump tgt vals tr)) :
    T.arch.logic.Entails P
      (wpTracedTerm T envCtx callRec callInd blkId jump post tailPost (.br tgt argVars) env tr) := by
  dsimp only [wpTracedTerm]; rwa [hVals]

/-- Step `Term.condBr`, explicitly appending the branch direction effect to `tr`. -/
theorem wpTracedTerm_condBr {blkId tTgt fTgt : BlockId}
    {jump : BlockId → List Val → List (AsmCore.Effect T.arch.DivW) → Prop_}
    {post tailPost : List Val → List (AsmCore.Effect T.arch.DivW) → Prop_}
    {cVar : VarId} {tVars fVars : List VarId} {env tVals fVals : List Val}
    {tr effs : List (AsmCore.Effect T.arch.DivW)} {taken : Bool} {Pre Rest : Prop_}
    (hCond : (envGet env cVar).asBool = taken)
    (hT : envGetList env tVars = tVals)
    (hF : envGetList env fVars = fVals)
    (hEff : T.leakToEffects? (.branch blkId taken) = some effs)
    (hRes : T.arch.logic.Entails Pre (T.arch.logic.sepConj (T.leakRes (.branch blkId taken)) Rest))
    (hNext : T.arch.logic.Entails Rest
      (if taken = true then jump tTgt tVals (tr ++ effs) else jump fTgt fVals (tr ++ effs))) :
    T.arch.logic.Entails Pre
      (wpTracedTerm T envCtx callRec callInd blkId jump post tailPost
        (.condBr cVar tTgt tVars fTgt fVars) env tr) := by
  letI : IpmLogic Prop_ := T.arch.logic
  dsimp only [wpTracedTerm]
  rw [hCond, hT, hF]
  unfold effStep
  rw [hEff]
  exact T.arch.logic.entails_trans hRes (IpmLogic.sepConj_mono_right _ hNext)

/-- Step a return terminator `Term.ret`. -/
theorem wpTracedTerm_ret {blkId : BlockId}
    {jump : BlockId → List Val → List (AsmCore.Effect T.arch.DivW) → Prop_}
    {post tailPost : List Val → List (AsmCore.Effect T.arch.DivW) → Prop_}
    {retVars : List VarId} {env vals : List Val} {tr : List (AsmCore.Effect T.arch.DivW)} {P : Prop_}
    (hVals : envGetList env retVars = vals)
    (hPost : T.arch.logic.Entails P (post vals tr)) :
    T.arch.logic.Entails P
      (wpTracedTerm T envCtx callRec callInd blkId jump post tailPost (.ret retVars) env tr) := by
  dsimp only [wpTracedTerm]; rwa [hVals]

end SteppingRules

section ProgCallRules

variable {Prop_ : Type} {T : TracedArch Prop_}
  {P : MidProg}
  {hwCompileOf : SymId → List (AsmCore.Effect T.arch.DivW) → List (AsmCore.Effect T.arch.DivW)}
  {envCtx : T.arch.EnvCtx}
  {extCalls : TracedCallEnv Prop_ T.arch.DivW}
  {extInd : TracedCallIndEnv Prop_ T.arch.DivW}
  {cfg : T.arch.CallCfg}
  {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect T.arch.DivW) → Prop}

/-- Enter an internal `MidFn` in `wpTracedProgCall` (general alloca form). -/
theorem wpTracedProgCall_enter {sym : SymId} {cc : CallConvId} {mf : MidFn}
    {args : List Val} {tr : List (AsmCore.Effect T.arch.DivW)} {Pre : Prop_}
    {k : List Val → List (AsmCore.Effect T.arch.DivW) → Prop_}
    (hLookup : P.fns sym = some mf) (hCc : mf.cc = cc)
    (hBody : ∀ ab : AllocaId → BitVec 64, mf.abPred ab →
      T.arch.logic.Entails (T.arch.logic.sepConj Pre (midAllocaRes T.arch.logic mf.fn.allocas ab))
        (wpTracedFn T envCtx cfg
          (wpTracedProgCall T P hwCompileOf envCtx extCalls extInd cfg onExit) extInd
          mf.fn ab
          (fun rets delta => T.arch.logic.bupd (T.arch.logic.sepConj
            (midAllocaRes T.arch.logic mf.fn.allocas ab) (k rets (tr ++ hwCompileOf sym delta))))
          (fun rets delta => T.arch.logic.bupd (T.arch.logic.sepConj
            (midAllocaRes T.arch.logic mf.fn.allocas ab) (k rets (tr ++ hwCompileOf sym delta))))
          onExit args [])) :
    T.arch.logic.Entails Pre
      (wpTracedProgCall T P hwCompileOf envCtx extCalls extInd cfg onExit sym cc args tr k) := by
  let L := T.arch.logic
  refine L.entails_trans ?_ (wpTracedProgCall_unfold sym cc args tr k)
  unfold wpTracedProgCallStep
  rw [hLookup]
  refine L.entails_trans ?_ (uninitBupd_intro L _)
  refine L.pure_sepConj_intro_left hCc (L.sepForallT_intro fun ab =>
    L.sepImp_intro (L.sepImp_intro ?_))
  rw [L.sepConj_comm Pre (L.pure _), L.sepConj_assoc]
  exact L.pure_sepConj_elim_left fun hAb => hBody ab hAb

/-- Enter a zero-alloca internal `MidFn` in `wpTracedProgCall`. -/
theorem wpTracedProgCall_enter_noAllocas {sym : SymId} {cc : CallConvId} {mf : MidFn}
    {args : List Val} {tr : List (AsmCore.Effect T.arch.DivW)} {Pre : Prop_}
    {k : List Val → List (AsmCore.Effect T.arch.DivW) → Prop_}
    (hLookup : P.fns sym = some mf) (hCc : mf.cc = cc) (hNoAllocas : mf.fn.allocas = [])
    (hBody : ∀ ab : AllocaId → BitVec 64, mf.abPred ab →
      T.arch.logic.Entails Pre
        (wpTracedFn T envCtx cfg
          (wpTracedProgCall T P hwCompileOf envCtx extCalls extInd cfg onExit) extInd
          mf.fn ab
          (fun rets delta => k rets (tr ++ hwCompileOf sym delta))
          (fun rets delta => k rets (tr ++ hwCompileOf sym delta))
          onExit args [])) :
    T.arch.logic.Entails Pre
      (wpTracedProgCall T P hwCompileOf envCtx extCalls extInd cfg onExit sym cc args tr k) := by
  let L := T.arch.logic
  letI : IpmLogic Prop_ := L
  refine wpTracedProgCall_enter hLookup hCc fun ab hAb => ?_
  rw [hNoAllocas, midAllocaRes_nil, IpmLogic.sepConj_emp]
  refine L.entails_trans (hBody ab hAb) ?_
  exact wpTracedFn_mono
    (fun s c a t f1 f2 hf => wpTracedProgCall_mono s c a t f1 f2 hf)
    wpTracedProgCall_mono (fun _ _ h => h)
    (fun rets delta => by rw [L.emp_sepConj]; exact L.bupd_intro _)
    (fun rets delta => by rw [L.emp_sepConj]; exact L.bupd_intro _)
    args []

/-- Discharge an internal or external `Op.call` in `wpTracedOps` using a modular `wpTracedProgCall`
    lemma and frame `F`. -/
theorem wpTracedProgOps_call {ab : AllocaId → BitVec 64}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env : List Val} {tr : List (AsmCore.Effect T.arch.DivW)}
    {k : List Val → List (AsmCore.Effect T.arch.DivW) → Prop_}
    {Pre P_callee F : Prop_}
    {Q_callee : List Val → List (AsmCore.Effect T.arch.DivW) → Prop_}
    [HasSyscallFrame T.arch .traced]
    (hSpec : T.arch.logic.Entails P_callee
      (wpTracedProgCall T P hwCompileOf envCtx extCalls extInd cfg onExit
        sym cc (envGetList env argVars) tr Q_callee))
    (hPre : T.arch.logic.Entails Pre (T.arch.logic.sepConj P_callee F))
    (hCont : ∀ rets tr',
      T.arch.logic.Entails (T.arch.logic.sepConj (Q_callee rets tr') F)
        (wpTracedOps T envCtx cfg
          (wpTracedProgCall T P hwCompileOf envCtx extCalls extInd cfg onExit) extInd
          ab onExit rest (rets.reverse ++ env) tr' k)) :
    T.arch.logic.Entails Pre
      (wpTracedOps T envCtx cfg
        (wpTracedProgCall T P hwCompileOf envCtx extCalls extInd cfg onExit) extInd
        ab onExit (.call sym cc argVars :: rest) env tr k) := by
  let L := T.arch.logic
  letI : IpmLogic Prop_ := L
  dsimp only [wpTracedOps, wpTracedOp]
  refine L.entails_trans hPre ?_
  rw [L.sepConj_comm P_callee F]
  refine L.entails_trans (IpmLogic.sepConj_mono_right F hSpec) ?_
  refine L.entails_trans (wpTracedProgCall_frame_l F sym cc _ tr Q_callee) ?_
  refine wpTracedProgCall_mono sym cc _ tr _ _ fun rets tr' => ?_
  rw [L.sepConj_comm F]
  exact hCont rets tr'

end ProgCallRules

/-! ## 5. Lightweight `O(N)` `CorePureEval`-Backed Traced Tactics -/

meta section

open Lean Elab Tactic Meta

private def isSyntacticallyNonDivPureOp (pop : Expr) : MetaM Bool := do
  let popW ← whnfR pop
  let fn := popW.getAppFn
  match fn with
  | .const nm _ =>
      if nm == ``CorePureOp.bin then
        let args := popW.getAppArgs
        if args.size ≥ 1 then
          let bopW ← whnfR args[0]!
          let bn := bopW.getAppFn
          match bn with
          | .const bnm _ =>
              return bnm == ``BinOp.add || bnm == ``BinOp.sub || bnm == ``BinOp.mul ||
                     bnm == ``BinOp.mulhU || bnm == ``BinOp.mulhS ||
                     bnm == ``BinOp.and || bnm == ``BinOp.or || bnm == ``BinOp.xor ||
                     bnm == ``BinOp.shl || bnm == ``BinOp.lshr || bnm == ``BinOp.ashr ||
                     bnm == ``BinOp.ror || bnm == ``BinOp.rol
          | _ => return false
        else return false
      else
        return nm == ``CorePureOp.const || nm == ``CorePureOp.constBool ||
               nm == ``CorePureOp.const128 || nm == ``CorePureOp.symAddr ||
               nm == ``CorePureOp.allocaAddr || nm == ``CorePureOp.tlsBase ||
               nm == ``CorePureOp.un || nm == ``CorePureOp.adc ||
               nm == ``CorePureOp.adcCarry || nm == ``CorePureOp.adcOvf ||
               nm == ``CorePureOp.sbb || nm == ``CorePureOp.sbbBorrow ||
               nm == ``CorePureOp.sbbOvf || nm == ``CorePureOp.cmp ||
               nm == ``CorePureOp.ovf || nm == ``CorePureOp.zext ||
               nm == ``CorePureOp.sext || nm == ``CorePureOp.trunc ||
               nm == ``CorePureOp.insertBits || nm == ``CorePureOp.insertLane128 ||
               nm == ``CorePureOp.parity8 || nm == ``CorePureOp.select ||
               nm == ``CorePureOp.boolNot || nm == ``CorePureOp.boolAnd ||
               nm == ``CorePureOp.boolOr || nm == ``CorePureOp.boolXor
  | _ => return false

/-- Linear `O(N)` traced non-division pure-op prefix stepper over `wpTracedOps`. -/
def runTracedPurePrefix (maxSteps : Nat := 512) : TacticM Bool := withMainContext do
  let goal ← getMainGoal
  let some (ops, pre, rhs) ← extractProgEntails? (← instantiateMVars (← goal.getType)) | return false
  let some wa := matchApp? (← whnfR rhs) ``wpTracedOps 12 | return false
  let (tArch, envCtx, cfg, callRec, callInd, ab, onExit, tr, k) :=
    (wa[1]!, wa[2]!, wa[3]!, wa[4]!, wa[5]!, wa[6]!, wa[7]!, wa[10]!, wa[11]!)
  let arch := mkApp2 (mkConst ``TracedArch.arch) ops.propTy tArch
  let symAddr := mkApp3 (mkConst ``V4Arch.symAddr) ops.propTy arch envCtx
  let tlsBase := mkApp3 (mkConst ``V4Arch.tlsBase) ops.propTy arch cfg
  let valTy := mkConst ``Val
  let (initElems, tail?) ← unpackListPrefix wa[9]!
  let mut curOps := wa[8]!
  let mut curElems := initElems
  let mut steps : Array (Expr × Expr × Expr × Expr × Expr × Expr) := #[]
  for _ in [:maxSteps] do
    let some ca := matchApp? (← whnfDefault curOps) ``List.cons 3 | break
    let some pa := matchApp? (← whnfR ca[1]!) ``Op.pure 2 | break
    if !(← isSyntacticallyNonDivPureOp pa[0]!) then break
    let some argIdxs ← unpackNatList? pa[1]! | break
    let curEnvExpr := packListPrefix valTy curElems tail?
    let argVals := argIdxs.map (lookupEnvVal curElems curEnvExpr)
    let (newVal, hVal) ← evalCorePureOpSafe symAddr ab tlsBase pa[0]! argVals
    steps := steps.push (pa[0]!, pa[1]!, ca[2]!, curEnvExpr, newVal, hVal)
    curElems := newVal :: curElems
    curOps := ca[2]!
  if steps.isEmpty then return false
  let contWp := mkAppN (mkConst ``wpTracedOps)
    #[ops.propTy, tArch, envCtx, cfg, callRec, callInd, ab, onExit, curOps,
      packListPrefix valTy curElems tail?, tr, k]
  let mv ← mkFreshExprMVar (mkEntailsExpr ops pre contWp)
  let mut pf : Expr := mv
  let hFalse := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) (mkConst ``Bool) (mkConst ``Bool.false)
  for idx in [:steps.size] do
    let (pop, argVarsExpr, nextOps, curEnvExpr, newVal, hVal) := steps[steps.size - 1 - idx]!
    pf := mkAppN (mkConst ``wpTracedOps_pure_nonDiv_eval)
      #[ops.propTy, tArch, envCtx, cfg, callRec, callInd, ab, onExit, pop, argVarsExpr, nextOps,
        curEnvExpr, tr, newVal, k, pre, hFalse, hVal, pf]
  goal.assign pf
  replaceMainGoal [mv.mvarId!]
  return true

/-- Step `wpTracedOps ... [] env tr k` to `k env tr`, or `wpTracedTerm` for `.br`/`.ret`. -/
def runTracedZeroLeakStep : TacticM Bool := withMainContext do
  let goal ← getMainGoal
  let some (ops, pre, rhs) ← extractProgEntails? (← instantiateMVars (← goal.getType)) | return false
  let rhsW ← whnfR rhs
  if let some wa := matchApp? rhsW ``wpTracedOps 12 then
    if (matchApp? (← whnfDefault wa[8]!) ``List.nil 1).isSome then
      let kApp := (mkApp2 wa[11]! wa[9]! wa[10]!).headBeta
      let mv ← mkFreshExprMVar (mkEntailsExpr ops pre kApp)
      goal.assign (mkAppN (mkConst ``wpTracedOps_nil)
        #[ops.propTy, wa[1]!, wa[2]!, wa[3]!, wa[4]!, wa[5]!, wa[6]!, wa[7]!,
          wa[9]!, wa[10]!, wa[11]!, pre, mv])
      replaceMainGoal [mv.mvarId!]
      return true
  if let some ta := matchApp? rhsW ``wpTracedTerm 12 then
    let termW ← whnfDefault ta[9]!
    let (tArch, envCtx, callRec, callInd, blkId, jump, post, tailPost, env, tr) :=
      (ta[1]!, ta[2]!, ta[3]!, ta[4]!, ta[5]!, ta[6]!, ta[7]!, ta[8]!, ta[10]!, ta[11]!)
    if let some ra := matchApp? termW ``Term.ret 1 then
      let (vals, hVals) ← evalEnvGetListPf env ra[0]!
      let mv ← mkFreshExprMVar (mkEntailsExpr ops pre (Expr.beta post #[vals, tr]))
      goal.assign (mkAppN (mkConst ``wpTracedTerm_ret)
        #[ops.propTy, tArch, envCtx, callRec, callInd, blkId, jump, post, tailPost,
          ra[0]!, env, vals, tr, pre, hVals, mv])
      replaceMainGoal [mv.mvarId!]
      return true
    if let some ba := matchApp? termW ``Term.br 2 then
      let (vals, hVals) ← evalEnvGetListPf env ba[1]!
      let mv ← mkFreshExprMVar (mkEntailsExpr ops pre (Expr.beta jump #[ba[0]!, vals, tr]))
      goal.assign (mkAppN (mkConst ``wpTracedTerm_br)
        #[ops.propTy, tArch, envCtx, callRec, callInd, blkId, ba[0]!, jump, post, tailPost,
          ba[1]!, env, vals, tr, pre, hVals, mv])
      replaceMainGoal [mv.mvarId!]
      return true
  return false

/-- Step all consecutive non-division pure ops at the head of a `wpTracedOps` goal. -/
elab "traced_pure" : tactic => do
  if !(← runTracedPurePrefix 512) then
    throwError "traced_pure: expected `P ⊢ wpTracedOps T ... (.pure nonDiv :: _) ...`"

/-- Step up to `n` consecutive non-division pure ops at the head of a `wpTracedOps` goal. -/
elab "traced_pure_n" n:num : tactic => do
  if !(← runTracedPurePrefix n.getNat) then
    throwError "traced_pure_n: expected `P ⊢ wpTracedOps T ... (.pure nonDiv :: _) ...`"

/-- Step `wpTracedOps T ... [] env tr k` to `k env tr`. -/
elab "traced_nil" : tactic => do
  if !(← runTracedZeroLeakStep) then
    throwError "traced_nil: expected `P ⊢ wpTracedOps T ... [] env tr k`"

/-- Step `wpTracedTerm T ... (.br tgt args) env tr` to `jump tgt vals tr`. -/
elab "traced_br" : tactic => do
  if !(← runTracedZeroLeakStep) then
    throwError "traced_br: expected `P ⊢ wpTracedTerm T ... (.br _ _) env tr`"

/-- Step `wpTracedTerm T ... (.ret args) env tr` to `post vals tr`. -/
elab "traced_ret" : tactic => do
  if !(← runTracedZeroLeakStep) then
    throwError "traced_ret: expected `P ⊢ wpTracedTerm T ... (.ret _) env tr`"

end

end ProofLib.Core.V5

end
