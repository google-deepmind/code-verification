/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5.FunctionalizeCore
public import ProofLib.Arm64.V5.Arm64Bridge

import ProofLib.Arm64.Sep.Tactics

/-!
# Certified Straight-Line & SIMD Block Functionalization (`ProofLib.Arm64.V5.FunctionalizeBlock`)

- **Layer / Role**: Untrusted AArch64 V5 metatheory (`prooflib-arm64`, `Role::Proof`, `0 TCB`).
- **Exports**:
  1. **Pure + SIMD Straight-Line Block Functionalization**:
     - Decidable checkers `checkPureOps`, `checkPureTypedOps` (total typed pure + legacy crypto/mul
       islands `0..11`), `checkCtPureOps`, `checkDitSafePureOps`.
     - Executable evaluators `evalPureOps` (`Option`), `evalPureTypedOps` (total).
     - One-time soundness metatheorems `wpOps_of_evalPureOps`, `wpOps_of_pureTypedOps`,
       `wpBlockTerm_of_pureTypedBlock`, `wpTracedOps_of_ditSafePureTypedOps`,
       `wpTracedBlock_of_ditSafePureTypedBlock`.
  2. **Memory + Pure + SIMD Block Functionalization (`FuncMem`)**:
     - Decidable checkers `checkFuncOps`, `checkCtFuncOps`, `checkFuncBlock`, `checkCtFuncBlock`.
     - Executable evaluators `evalFuncOps`, `evalFuncTerm`, `evalFuncBlock`, `evalCtFuncOps`,
       `evalCtFuncTerm`, `evalCtFuncBlock`.
     - One-time metatheorems `wpOps_of_evalFuncOps`, `wpBlockTerm_of_evalFuncBlock`,
       `wpFnTerm_of_evalFuncBlock`, `wpTracedOps_of_evalCtFuncOps`,
       `wpTracedBlock_of_evalCtFuncBlock`, `wpTracedFn_of_evalCtFuncBlock`.
  3. **DAG-Preserving Composition Laws**: `evalPureOps_append`, `evalPureTypedOps_append`,
     `evalPureTypedOps_envGet_old`, `evalFuncOps_append` so large blocks can be evaluated or
     reasoned about piecewise without proof-term duplication.
-/

set_option autoImplicit false

namespace ProofLib.Arm64.V5

public section

open _root_.Arm64 AtomSep AtomSep.Effects AtomSep.IPM ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5

/-! ## 1. Pure + SIMD Straight-Line Block Functionalization -/

/-- Decidable check that a single `Op` is pure or a deterministic AArch64 `isaRaw` island. -/
@[expose] def checkPureOp : Op → Bool
  | .pure _ _ => true
  | .isaRaw id _ => isDetArm64Raw id
  | _ => false

/-- Decidable check that every op in `ops` is pure or deterministic AArch64 `isaRaw`. -/
@[expose] def checkPureOps (ops : List Op) : Bool :=
  ops.all checkPureOp

/-- Decidable check that `op` is pure (non-div) or a traced-safe deterministic AArch64 `isaRaw`. -/
@[expose] def checkCtPureOp : Op → Bool
  | .pure (.bin bop _) _ => !bop.isDiv
  | .pure _ _ => true
  | .isaRaw id _ => isTracedDetArm64Raw id
  | _ => false

/-- Decidable check that every op in `ops` is traced-safe pure / deterministic `isaRaw`. -/
@[expose] def checkCtPureOps (ops : List Op) : Bool :=
  ops.all checkCtPureOp

/-- Decidable check that `op` is pure (non-div) or `.ditSafe` deterministic AArch64 `isaRaw`
    (emits zero leakage events in `.traced` mode). -/
@[expose] def checkDitSafePureOp : Op → Bool
  | .pure (.bin bop _) _ => !bop.isDiv
  | .pure _ _ => true
  | .isaRaw id _ => isDitSafeDetArm64Raw id
  | _ => false

/-- Decidable check that every op in `ops` emits zero trace events in `.traced` mode. -/
@[expose] def checkDitSafePureOps (ops : List Op) : Bool :=
  ops.all checkDitSafePureOp

/-- Pure executable single-op evaluator for `Op.pure` and deterministic AArch64 `Op.isaRaw`. -/
@[expose] def evalPureOp (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (op : Op) (env : List Val) : Option (List Val) :=
  match op with
  | .pure pop args =>
      some (evalCorePureOpCtor symAddr ab tls pop (envGetList env args) :: env)
  | .isaRaw id args =>
      match arm64RawDetEval id (envGetList env args) with
      | some outs => some (outs.reverse ++ env)
      | none => none
  | _ => none

/-- Pure executable evaluator for a list of pure/SIMD operations. -/
@[expose] def evalPureOps (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64) :
    List Op → List Val → Option (List Val)
  | [], env => some env
  | op :: rest, env =>
      match evalPureOp symAddr ab tls op env with
      | some env' => evalPureOps symAddr ab tls rest env'
      | none => none

/-- Concatenation law for `evalPureOps`. -/
theorem evalPureOps_append (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (ops₁ ops₂ : List Op) (env : List Val) :
    evalPureOps symAddr ab tls (ops₁ ++ ops₂) env =
      (evalPureOps symAddr ab tls ops₁ env).bind (evalPureOps symAddr ab tls ops₂) := by
  induction ops₁ generalizing env with
  | nil => rfl
  | cons op rest ih =>
      simp only [List.cons_append, evalPureOps]
      cases evalPureOp symAddr ab tls op env with
      | none => rfl
      | some env' => exact ih env'

private theorem wpOp_pure_erased {A : V4Arch SepProp} [hRaw : HasArm64Raw A]
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {pop : CorePureOp} {args : List VarId} {env : List Val} {k : List Val → SepProp} {P : SepProp}
    (hK : P ⊢ k (evalCorePureOp (A.symAddr envCtx) ab (A.tlsBase cfg) pop (envGetList env args) :: env)) :
    P ⊢ wpOp A .erased envCtx cfg ab onExit (.pure pop args) env k := by
  have hL : A.logic.Entails P (wpOp A .erased envCtx cfg ab onExit (.pure pop args) env k) := by
    dsimp only [wpOp]
    cases pop with
    | bin bop w =>
        dsimp only []
        split
        · rw [A.emitLeak_erased, A.logic.emp_sepConj, hRaw.logic_eq]; exact hK
        · rw [hRaw.logic_eq]; exact hK
    | _ => rw [hRaw.logic_eq]; exact hK
  rw [hRaw.logic_eq] at hL; exact hL

/-- One-time `.erased` straight-line pure/SIMD block functionalization metatheorem:
    lifts any verified pure + deterministic AArch64 `isaRaw` op list in a single step into
    `evalPureOps`. Works polymorphically across `arm64V4Arch`, `arm64V4ArchNoTpidr`, and `progArch`. -/
theorem wpOps_of_evalPureOps {A : V4Arch SepProp} [hRaw : HasArm64Raw A]
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {ops : List Op} {env env' : List Val} {k : List Val → SepProp} {P : SepProp}
    (hCheck : checkPureOps ops = true)
    (hEval : evalPureOps (A.symAddr envCtx) ab (A.tlsBase cfg) ops env = some env')
    (hK : P ⊢ k env') :
    P ⊢ wpOps A .erased envCtx cfg ab onExit ops env k := by
  induction ops generalizing env with
  | nil =>
      simp only [evalPureOps, Option.some.injEq] at hEval
      subst hEval; exact hK
  | cons op rest ih =>
      simp only [checkPureOps, List.all_cons, Bool.and_eq_true] at hCheck
      rcases hCheck with ⟨hOp, hRest⟩
      simp only [evalPureOps] at hEval
      cases hStep : evalPureOp (A.symAddr envCtx) ab (A.tlsBase cfg) op env with
      | none => simp [hStep] at hEval
      | some env1 =>
          simp only [hStep] at hEval
          dsimp only [wpOps]
          cases op with
          | pure pop args =>
              simp only [evalPureOp, evalCorePureOpCtor_eq, Option.some.injEq] at hStep
              subst hStep
              exact wpOp_pure_erased (ih hRest hEval)
          | isaRaw id args =>
              simp only [checkPureOp] at hOp
              simp only [evalPureOp] at hStep
              cases hEv : arm64RawDetEval id (envGetList env args) with
              | none => simp [hEv] at hStep
              | some outs =>
                  simp only [hEv, Option.some.injEq] at hStep
                  subst hStep
                  exact wpOp_isaRaw_arm64DetEval hOp hEv (ih hRest hEval)
          | _ => simp [checkPureOp] at hOp

/-! ### 1a. Total Typed Pure + Legacy Crypto/Mul Evaluator (Zero `Option` Overhead) -/

/-- Exact argument and return type signature for legacy deterministic AArch64 `Arm64RawId`s (`0..11`). -/
@[expose] def arm64LegacyRawSig (r : RawId) : Option (List Ty × List Ty) :=
  match Arm64RawId.ofRawId? r with
  | some .aese         => some ([.v128, .v128], [.v128])
  | some .aesd         => some ([.v128, .v128], [.v128])
  | some .aesmc        => some ([.v128], [.v128])
  | some .aesimc       => some ([.v128], [.v128])
  | some .pmull64      => some ([.v128, .v128], [.v128])
  | some .sha256h      => some ([.v128, .v128, .v128], [.v128])
  | some .simdCnt16B   => some ([.v128], [.v128])
  | some .fdivF64      => some ([.v128, .v128], [.v128])
  | some .fsqrtF64     => some ([.v128], [.v128])
  | some .smulh        => some ([.int .w64, .int .w64], [.int .w64])
  | some .umulh        => some ([.int .w64, .int .w64], [.int .w64])
  | some .simdSqadd16B => some ([.v128, .v128, .v128], [.v128])
  | none               => none

/-- Total evaluator for legacy `Arm64RawId`s (`0..11`), matching `arm64RawDetEval` whenever arguments
    match `arm64LegacyRawSig`. -/
@[expose] def arm64LegacyRawEvalTotal (r : RawId) (ins : List Val) : List Val :=
  match Arm64RawId.ofRawId? r with
  | some .aese         => [.v128 (evalAesOp .AESE (argAt ins 0).as128 (argAt ins 1).as128)]
  | some .aesd         => [.v128 (evalAesOp .AESD (argAt ins 0).as128 (argAt ins 1).as128)]
  | some .aesmc        => [.v128 (evalAesOp .AESMC 0#128 (argAt ins 0).as128)]
  | some .aesimc       => [.v128 (evalAesOp .AESIMC 0#128 (argAt ins 0).as128)]
  | some .pmull64      => [.v128 (evalPmull false true (argAt ins 0).as128 (argAt ins 1).as128)]
  | some .sha256h      => [.v128 (sha256Hash (argAt ins 0).as128 (argAt ins 1).as128 (argAt ins 2).as128 true)]
  | some .simdCnt16B   =>
      [.v128 (mapSimdLanes true 8 (argAt ins 0).as128 (fun a =>
        BitVec.ofNat 128 ((List.range 8).countP (fun i => a.getLsbD i))))]
  | some .fdivF64      =>
      [.v128 ((evalFp2Op64 0b0001#4 ((argAt ins 0).as128.truncate 64)
        ((argAt ins 1).as128.truncate 64)).zeroExtend 128)]
  | some .fsqrtF64     =>
      [.v128 ((evalFp1Op64 0b000011#6 ((argAt ins 0).as128.truncate 64)).zeroExtend 128)]
  | some .smulh        =>
      [.int .w64 ((((argAt ins 0).as64.signExtend 128 * (argAt ins 1).as64.signExtend 128) >>> 64).truncate 64)]
  | some .umulh        =>
      [.int .w64 ((((argAt ins 0).as64.zeroExtend 128 * (argAt ins 1).as64.zeroExtend 128) >>> 64).truncate 64)]
  | some .simdSqadd16B =>
      [.v128 (zipSimdLanes true 8 (argAt ins 0).as128 (argAt ins 1).as128 (fun a b =>
        aslSat 8 (simdLaneSInt 8 a + simdLaneSInt 8 b) false))]
  | none => []

/-- Pointwise typing predicate matching runtime values `env` against static types `tenv`. -/
@[expose] def valsHaveTys (env : List Val) (tenv : List Ty) : Prop :=
  env.map Val.ty = tenv

/-- Decidable static type-checker for a total pure + legacy-crypto/mul op list (`Op.pure` and
    `Op.isaRaw` in `0..11`). -/
@[expose] def checkPureTypedOps (tenv : List Ty) : List Op → Option (List Ty)
  | [] => some tenv
  | op :: rest =>
      match op with
      | .pure pop _ => checkPureTypedOps (pop.sig.2 :: tenv) rest
      | .isaRaw id args =>
          match arm64LegacyRawSig id with
          | some (inTys, retTys) =>
              if checkArgTys tenv args inTys then
                checkPureTypedOps (retTys.reverse ++ tenv) rest
              else none
          | none => none
      | _ => none

/-- Total executable evaluator for pure + legacy-crypto/mul op lists (`evalPureTypedOps` returns
    a plain `List Val` with zero `Option` wrapping). -/
@[expose] def evalPureTypedOps (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) : List Op → List Val → List Val
  | [], env => env
  | op :: rest, env =>
      match op with
      | .pure pop args =>
          evalPureTypedOps symAddr ab tls rest
            (evalCorePureOpCtor symAddr ab tls pop (envGetList env args) :: env)
      | .isaRaw id args =>
          evalPureTypedOps symAddr ab tls rest
            ((arm64LegacyRawEvalTotal id (envGetList env args)).reverse ++ env)
      | _ => env

/-- Concatenation law for total `evalPureTypedOps`. -/
theorem evalPureTypedOps_append (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (ops₁ ops₂ : List Op) (env : List Val)
    (hPure : checkPureOps ops₁ = true) :
    evalPureTypedOps symAddr ab tls (ops₁ ++ ops₂) env =
      evalPureTypedOps symAddr ab tls ops₂ (evalPureTypedOps symAddr ab tls ops₁ env) := by
  induction ops₁ generalizing env with
  | nil => rfl
  | cons op rest ih =>
      simp only [checkPureOps, List.all_cons, Bool.and_eq_true] at hPure
      cases op with
      | pure pop args =>
          simp only [List.cons_append, evalPureTypedOps, evalCorePureOpCtor_eq]
          exact ih _ hPure.2
      | isaRaw id args => exact ih _ hPure.2
      | _ => simp [checkPureOp] at hPure

private theorem envGet_ty_of_valsHaveTys {env : List Val} {tenv : List Ty} {v : VarId} {ty : Ty}
    (hTys : valsHaveTys env tenv) (hGet : tyEnvGet? tenv v = some ty) :
    (envGet env v).ty = ty := by
  unfold valsHaveTys at hTys
  unfold tyEnvGet? at hGet
  rw [← hTys, List.getElem?_map] at hGet
  cases hE : env[v]? with
  | none => simp [hE] at hGet
  | some val =>
      simp only [hE, Option.map_some, Option.some.injEq] at hGet
      simp only [envGet, List.getD_eq_getElem?_getD, hE, Option.getD_some, hGet]

private theorem envGetList_tys_of_checkArgTys {env : List Val} {tenv : List Ty}
    {args : List VarId} {inTys : List Ty}
    (hTys : valsHaveTys env tenv) (hChk : checkArgTys tenv args inTys = true) :
    (envGetList env args).map Val.ty = inTys := by
  unfold checkArgTys at hChk
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hChk
  rcases hChk with ⟨hLen, hAll⟩
  induction args generalizing inTys with
  | nil =>
      cases inTys with
      | nil => rfl
      | cons _ _ => simp at hLen
  | cons v vs ih =>
      cases inTys with
      | nil => simp at hLen
      | cons ty tys =>
          simp only [List.length_cons, Nat.succ.injEq] at hLen
          simp only [envGetList, List.map_cons]
          have hHead := hAll (v, ty) (by simp)
          congr 1
          · exact envGet_ty_of_valsHaveTys hTys hHead
          · exact ih hLen (fun p hp => hAll p (by simp [hp]))

private theorem arm64LegacyRawEval_sound {r : RawId} {inTys retTys : List Ty} {ins : List Val}
    (hSig : arm64LegacyRawSig r = some (inTys, retTys))
    (hIn : ins.map Val.ty = inTys) :
    isDetArm64Raw r = true ∧
    arm64RawDetEval r ins = some (arm64LegacyRawEvalTotal r ins) ∧
    (arm64LegacyRawEvalTotal r ins).map Val.ty = retTys := by
  unfold arm64LegacyRawSig at hSig
  cases hId : Arm64RawId.ofRawId? r with
  | none => simp [hId] at hSig
  | some id =>
      have hrNe : r ≠ 0x118 := by
        intro hEq; subst hEq; simp [Arm64RawId.ofRawId?] at hId
      have hDet : isDetArm64Raw r = true := by
        unfold isDetArm64Raw arm64RawTable
        rw [hId]
        cases id <;> simp [hrNe]
      refine ⟨hDet, ?_⟩
      simp only [hId] at hSig
      cases id with
      | aese | aesd | pmull64 | fdivF64 =>
          injection hSig with hPair; injection hPair with hInEq hRetEq
          subst hInEq hRetEq
          match ins, hIn with
          | [.v128 a, .v128 b], _ =>
              simp [arm64RawDetEval, arm64LegacyRawEvalTotal, hId, Val.ty]
      | aesmc | aesimc | simdCnt16B | fsqrtF64 =>
          injection hSig with hPair; injection hPair with hInEq hRetEq
          subst hInEq hRetEq
          match ins, hIn with
          | [.v128 a], _ =>
              simp [arm64RawDetEval, arm64LegacyRawEvalTotal, hId, Val.ty]
      | sha256h | simdSqadd16B =>
          injection hSig with hPair; injection hPair with hInEq hRetEq
          subst hInEq hRetEq
          match ins, hIn with
          | [.v128 a, .v128 b, .v128 c], _ =>
              simp [arm64RawDetEval, arm64LegacyRawEvalTotal, hId, Val.ty]
      | smulh | umulh =>
          injection hSig with hPair; injection hPair with hInEq hRetEq
          subst hInEq hRetEq
          match ins, hIn with
          | [.int .w64 a, .int .w64 b], _ =>
              simp [arm64RawDetEval, arm64LegacyRawEvalTotal, hId, Val.ty]

/-- Totality theorem: any `checkPureTypedOps`-certified block evaluates via `evalPureOps` to the
    exact total `evalPureTypedOps` result and preserves static types. -/
theorem evalPureOps_eq_evalPureTypedOps (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) {ops : List Op} {tenv tenv' : List Ty} {env : List Val}
    (hChk : checkPureTypedOps tenv ops = some tenv')
    (hTys : valsHaveTys env tenv) :
    checkPureOps ops = true ∧
    evalPureOps symAddr ab tls ops env = some (evalPureTypedOps symAddr ab tls ops env) ∧
    valsHaveTys (evalPureTypedOps symAddr ab tls ops env) tenv' := by
  induction ops generalizing tenv env with
  | nil =>
      simp only [checkPureTypedOps, Option.some.injEq] at hChk
      subst hChk
      exact ⟨rfl, rfl, hTys⟩
  | cons op rest ih =>
      cases op with
      | pure pop args =>
          simp only [checkPureTypedOps] at hChk
          have hTys' : valsHaveTys (evalCorePureOp symAddr ab tls pop (envGetList env args) :: env)
              (pop.sig.2 :: tenv) := by
            unfold valsHaveTys at hTys ⊢
            rw [List.map_cons, evalCorePureOp_ty, hTys]
          obtain ⟨hPR, hEvR, hTR⟩ := ih hChk hTys'
          refine ⟨by simp only [checkPureOps, List.all_cons, checkPureOp, Bool.true_and]; exact hPR,
            ?_, by simpa only [evalPureTypedOps, evalCorePureOpCtor_eq] using hTR⟩
          simp only [evalPureOps, evalPureOp, evalPureTypedOps, evalCorePureOpCtor_eq]
          exact hEvR
      | isaRaw id args =>
          simp only [checkPureTypedOps] at hChk
          cases hSig : arm64LegacyRawSig id with
          | none => simp [hSig] at hChk
          | some pair =>
              rcases pair with ⟨inTys, retTys⟩
              simp only [hSig] at hChk
              split at hChk
              · rename_i hArgTys
                have hInTys := envGetList_tys_of_checkArgTys hTys hArgTys
                obtain ⟨hDet, hEv, hRetTys⟩ := arm64LegacyRawEval_sound hSig hInTys
                have hTys' : valsHaveTys
                    ((arm64LegacyRawEvalTotal id (envGetList env args)).reverse ++ env)
                    (retTys.reverse ++ tenv) := by
                  unfold valsHaveTys at hTys ⊢
                  rw [List.map_append, List.map_reverse, hRetTys, hTys]
                obtain ⟨hPR, hEvR, hTR⟩ := ih hChk hTys'
                refine ⟨by simp only [checkPureOps, List.all_cons, checkPureOp, hDet, Bool.true_and]; exact hPR,
                  ?_, hTR⟩
                simp only [evalPureOps, evalPureOp, evalPureTypedOps, hEv]
                exact hEvR
              · cases hChk
      | _ => simp [checkPureTypedOps] at hChk

/-- One-time TOTAL straight-line block functionalization metatheorem (zero `Option`, zero per-op
    proof terms): `checkPureTypedOps` is discharged once by `by decide`, lifting an entire
    straight-line block of arbitrary length directly to total `evalPureTypedOps`. -/
theorem wpOps_of_pureTypedOps {A : V4Arch SepProp} [hRaw : HasArm64Raw A]
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {ops : List Op} {tenv tenv' : List Ty} {env : List Val} {k : List Val → SepProp} {P : SepProp}
    (hChk : checkPureTypedOps tenv ops = some tenv')
    (hTys : valsHaveTys env tenv)
    (hK : P ⊢ k (evalPureTypedOps (A.symAddr envCtx) ab (A.tlsBase cfg) ops env)) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit ops env k := by
  obtain ⟨hPure, hEv, _⟩ :=
    evalPureOps_eq_evalPureTypedOps (A.symAddr envCtx) ab (A.tlsBase cfg) hChk hTys
  exact wpOps_of_evalPureOps hPure hEv hK

/-- One-time TOTAL `wpBlockTerm` pure-block entry theorem: lifts block entry + all ops in
    `blk.ops` directly to `wpTerm` on `evalPureTypedOps ... blk.ops args.reverse`. -/
theorem wpBlockTerm_of_pureTypedBlock {A : V4Arch SepProp} [hRaw : HasArm64Raw A]
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {blkId : BlockId} {blk : V4Block} {tenv' : List Ty} {args : List Val} {P : SepProp}
    (hBlk : fn.blocks[blkId]? = some blk)
    (hChk : checkPureTypedOps blk.params.reverse blk.ops = some tenv')
    (hTys : valsHaveTys args blk.params)
    (hTerm : P ⊢ wpTerm A .erased envCtx blkId
      (wpBlockTerm A .erased envCtx cfg fn ab post tailPost onExit)
      post tailPost blk.term
      (evalPureTypedOps (A.symAddr envCtx) ab (A.tlsBase cfg) blk.ops args.reverse)) :
    P ⊢ wpBlockTerm A .erased envCtx cfg fn ab post tailPost onExit blkId args := by
  have hRevTys : valsHaveTys args.reverse blk.params.reverse := by
    unfold valsHaveTys at hTys ⊢
    rw [List.map_reverse, hTys]
  have hL : A.logic.Entails P
      (wpBlockTerm A .erased envCtx cfg fn ab post tailPost onExit blkId args) := by
    refine wpBlockTerm_enter_erased_eq hBlk rfl ?_
    rw [hRaw.logic_eq]
    exact wpOps_of_pureTypedOps hChk hRevTys hTerm
  rw [hRaw.logic_eq] at hL; exact hL

/-- A `checkPureTypedOps`-certified prefix pushes `tenv'.length - tenv.length` new values onto `env`
    without modifying any existing entries in `env`. -/
theorem evalPureTypedOps_push_prefix (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) {ops : List Op} {tenv tenv' : List Ty} {env : List Val}
    (hChk : checkPureTypedOps tenv ops = some tenv') :
    tenv.length ≤ tenv'.length ∧
    ∃ newVals : List Val,
      newVals.length = tenv'.length - tenv.length ∧
      evalPureTypedOps symAddr ab tls ops env = newVals ++ env := by
  induction ops generalizing tenv env with
  | nil =>
      simp only [checkPureTypedOps, Option.some.injEq] at hChk
      subst hChk
      exact ⟨Nat.le_refl _, [], by simp, rfl⟩
  | cons op rest ih =>
      cases op with
      | pure pop args =>
          simp only [checkPureTypedOps] at hChk
          obtain ⟨hLe, newVals, hLen, hEq⟩ := ih hChk (env := evalCorePureOp symAddr ab tls pop (envGetList env args) :: env)
          simp only [List.length_cons] at hLe hLen
          refine ⟨by omega, newVals ++ [evalCorePureOp symAddr ab tls pop (envGetList env args)],
            by simp [hLen]; omega, ?_⟩
          simpa [evalPureTypedOps, List.append_assoc] using hEq
      | isaRaw id args =>
          simp only [checkPureTypedOps] at hChk
          cases hSig : arm64LegacyRawSig id with
          | none => simp [hSig] at hChk
          | some pair =>
              rcases pair with ⟨inTys, retTys⟩
              simp only [hSig] at hChk
              split at hChk
              · have hRetLen : (arm64LegacyRawEvalTotal id (envGetList env args)).length = retTys.length := by
                  cases hId : Arm64RawId.ofRawId? id with
                  | none => simp [arm64LegacyRawSig, hId] at hSig
                  | some rid =>
                      cases rid <;> simp only [arm64LegacyRawSig, hId, Option.some.injEq, Prod.mk.injEq] at hSig <;>
                        rcases hSig with ⟨_, rfl⟩ <;> simp [arm64LegacyRawEvalTotal, hId]
                obtain ⟨hLe, newVals, hLen, hEq⟩ := ih hChk
                  (env := (arm64LegacyRawEvalTotal id (envGetList env args)).reverse ++ env)
                simp only [List.length_append, List.length_reverse] at hLe hLen
                refine ⟨by omega, newVals ++ (arm64LegacyRawEvalTotal id (envGetList env args)).reverse,
                  by simp [hLen, hRetLen]; omega, ?_⟩
                simpa [evalPureTypedOps, List.append_assoc] using hEq
              · cases hChk
      | _ => simp [checkPureTypedOps] at hChk

/-- O(1) lookup of an older variable in `env` across any `checkPureTypedOps`-certified prefix `ops`,
    without unfolding or symbolically evaluating `ops`! -/
theorem evalPureTypedOps_envGet_old (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) {ops : List Op} {tenv tenv' : List Ty} {env : List Val}
    (hChk : checkPureTypedOps tenv ops = some tenv') (i : Nat) :
    envGet (evalPureTypedOps symAddr ab tls ops env) ((tenv'.length - tenv.length) + i) =
      envGet env i := by
  obtain ⟨_, newVals, hLen, hEq⟩ := evalPureTypedOps_push_prefix symAddr ab tls hChk (env := env)
  rw [hEq, envGet, envGet, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega)]
  simp [hLen]

/-- One-time `.traced` pure `.ditSafe` op-list functionalization requiring ZERO `ctUnboundedCtx`
    and ZERO `ditOwn`: non-div pure ops and `.ditSafe` raw islands emit zero trace events! -/
theorem wpTracedOps_of_ditSafePureTypedOps
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {callRec : TracedCallHandler SepProp arm64TracedArch.arch.DivW}
    {callInd : TracedCallIndEnv SepProp arm64TracedArch.arch.DivW}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {ops : List Op} {tenv tenv' : List Ty} {env : List Val} {tr : List _root_.Arm64.Effect}
    {k : List Val → List _root_.Arm64.Effect → SepProp} {P : SepProp}
    (hChk : checkPureTypedOps tenv ops = some tenv')
    (hDit : checkDitSafePureOps ops = true)
    (hTys : valsHaveTys env tenv)
    (hK : P ⊢ k (evalPureTypedOps (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg) ops env) tr) :
    P ⊢ wpTracedOps arm64TracedArch envCtx cfg callRec callInd ab onExit ops env tr k := by
  induction ops generalizing tenv env with
  | nil =>
      exact wpTracedOps_nil (T := arm64TracedArch) hK
  | cons op rest ih =>
      simp only [checkDitSafePureOps, List.all_cons, Bool.and_eq_true] at hDit
      rcases hDit with ⟨hOpDit, hRestDit⟩
      cases op with
      | pure pop args =>
          simp only [checkPureTypedOps] at hChk
          have hTys' : valsHaveTys
              (evalCorePureOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg) pop
                (envGetList env args) :: env) (pop.sig.2 :: tenv) := by
            unfold valsHaveTys at hTys ⊢; rw [List.map_cons, evalCorePureOp_ty, hTys]
          have hNonDiv : pop.isDiv = false := by
            cases pop with
            | bin bop w =>
                simp only [checkDitSafePureOp, Bool.not_eq_true'] at hOpDit
                simpa [CorePureOp.isDiv] using hOpDit
            | _ => rfl
          exact arm64WpTracedOps_pure_nonDiv hNonDiv
            (ih hChk hRestDit hTys' (by simpa only [evalPureTypedOps, evalCorePureOpCtor_eq] using hK))
      | isaRaw id args =>
          simp only [checkPureTypedOps] at hChk
          simp only [checkDitSafePureOp] at hOpDit
          obtain ⟨retTysD, hTabD, _⟩ := arm64RawTable_of_isDitSafeDetArm64Raw hOpDit
          cases hSig : arm64LegacyRawSig id with
          | none => simp [hSig] at hChk
          | some pair =>
              rcases pair with ⟨inTys, retTys⟩
              simp only [hSig] at hChk
              split at hChk
              · rename_i hArgTys
                have hInTys := envGetList_tys_of_checkArgTys hTys hArgTys
                obtain ⟨_, hEv, hRetTys⟩ := arm64LegacyRawEval_sound hSig hInTys
                have hTys' : valsHaveTys
                    ((arm64LegacyRawEvalTotal id (envGetList env args)).reverse ++ env)
                    (retTys.reverse ++ tenv) := by
                  unfold valsHaveTys at hTys ⊢
                  rw [List.map_append, List.map_reverse, hRetTys, hTys]
                refine wpTracedOps_isaRaw_ditSafe (T := arm64TracedArch) (id := id)
                  (by change arm64V4Arch.rawTable id = _; rw [arm64V4Arch_rawTable]; exact hTabD)
                  rfl fun outs' hRel _ => ?_
                have hEq := arm64RawDetEval_det hEv cfg outs' (by simpa [arm64V4Arch_rawRel] using hRel)
                subst hEq
                exact ih hChk hRestDit hTys' hK
              · cases hChk
      | _ => simp [checkPureTypedOps] at hChk

/-! ## 2. Memory + Pure + SIMD Block Functionalization (`FuncMem`) -/

/-- Decidable check that `op` is supported by the memory + pure + SIMD functionalizer. -/
@[expose] def checkFuncOp : Op → Bool
  | .pure _ _ => true
  | .load _ _ => true
  | .store _ _ _ => true
  | .assert _ => true
  | .isaRaw id _ => isDetArm64Raw id
  | _ => false

/-- Decidable check that every op in `ops` is functionalizable over `FuncMem`. -/
@[expose] def checkFuncOps (ops : List Op) : Bool :=
  ops.all checkFuncOp

/-- Decidable check that `op` is supported by the `.traced` CT memory + pure + SIMD functionalizer
    (forbids `div` and `.varTime` `isaRaw`). -/
@[expose] def checkCtFuncOp : Op → Bool
  | .pure (.bin bop _) _ => !bop.isDiv
  | .pure _ _ => true
  | .load _ _ => true
  | .store _ _ _ => true
  | .assert _ => true
  | .isaRaw id _ => isTracedDetArm64Raw id
  | _ => false

/-- Decidable check that every op in `ops` is CT-functionalizable over `FuncMem`. -/
@[expose] def checkCtFuncOps (ops : List Op) : Bool :=
  ops.all checkCtFuncOp

/-- Pure executable single-op evaluator over `(env : List Val, mem : FuncMem)` using a static
    `slotHint : Option Nat` for `Op.load` / `Op.store`. -/
@[expose] def evalFuncOp (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (op : Op) (slotHint : Option Nat) (env : List Val) (mem : FuncMem) :
    Option (List Val × FuncMem) :=
  match op with
  | .pure pop args =>
      some (evalCorePureOp symAddr ab tls pop (envGetList env args) :: env, mem)
  | .assert cond =>
      if (envGet env cond).asBool then some (env, mem) else none
  | .load w addrVar =>
      match slotHint with
      | some slot =>
          match mem.readAt slot (envGet env addrVar).as64 w with
          | some v => some (v :: env, mem)
          | none => none
      | none => none
  | .store w addrVar valVar =>
      match slotHint with
      | some slot =>
          match mem.writeAt slot (envGet env addrVar).as64 w (envGet env valVar) with
          | some mem' => some (env, mem')
          | none => none
      | none => none
  | .isaRaw id args =>
      match arm64RawDetEval id (envGetList env args) with
      | some outs => some (outs.reverse ++ env, mem)
      | none => none
  | _ => none

/-- Pure executable evaluator for a list of memory + pure + SIMD operations. -/
@[expose] def evalFuncOps (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64) :
    List Op → List (Option Nat) → List Val → FuncMem → Option (List Val × FuncMem)
  | [], _, env, mem => some (env, mem)
  | op :: rest, slots, env, mem =>
      match evalFuncOp symAddr ab tls op (slots.head?.join) env mem with
      | some (env', mem') => evalFuncOps symAddr ab tls rest slots.tail env' mem'
      | none => none

/-- Concatenation law for `evalFuncOps`. -/
theorem evalFuncOps_append (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (ops₁ ops₂ : List Op) (slots₁ slots₂ : List (Option Nat))
    (hLen : slots₁.length = ops₁.length) (env : List Val) (mem : FuncMem) :
    evalFuncOps symAddr ab tls (ops₁ ++ ops₂) (slots₁ ++ slots₂) env mem =
      (evalFuncOps symAddr ab tls ops₁ slots₁ env mem).bind
        (fun p => evalFuncOps symAddr ab tls ops₂ slots₂ p.1 p.2) := by
  induction ops₁ generalizing slots₁ env mem with
  | nil =>
      cases slots₁ with
      | nil => rfl
      | cons _ _ => simp at hLen
  | cons op rest ih =>
      cases slots₁ with
      | nil => simp at hLen
      | cons h hs =>
          simp only [List.length_cons, Nat.succ.injEq] at hLen
          simp only [List.cons_append, evalFuncOps, List.head?_cons, Option.join_some, List.tail_cons]
          cases evalFuncOp symAddr ab tls op h env mem with
          | none => rfl
          | some p => exact ih hs hLen p.1 p.2

/-- Pure outcome of executing a basic-block terminator. -/
inductive BlockOutcome where
  | jump (target : BlockId) (args : List Val)
  | ret (vals : List Val)
  deriving DecidableEq, Repr

/-- Decidable check that a `Term` is functionalizable (`.br`, `.condBr`, `.switch`, or `.ret`). -/
@[expose] def checkFuncTerm : Term → Bool
  | .br _ _ => true
  | .condBr _ _ _ _ _ => true
  | .switch _ _ _ => true
  | .ret _ => true
  | _ => false

/-- Decidable check that a `V4Block` is functionalizable over `FuncMem`. -/
@[expose] def checkFuncBlock (blk : V4Block) : Bool :=
  checkFuncOps blk.ops && checkFuncTerm blk.term

/-- Pure executable evaluator for a block terminator. -/
@[expose] def evalFuncTerm (t : Term) (env : List Val) : Option BlockOutcome :=
  match t with
  | .br tgt args => some (.jump tgt (envGetList env args))
  | .condBr cond tBlk tArgs eBlk eArgs =>
      if (envGet env cond).asBool then
        some (.jump tBlk (envGetList env tArgs))
      else
        some (.jump eBlk (envGetList env eArgs))
  | .switch scrut arms defTgt =>
      let idx := (envGet env scrut).asNat
      match arms[idx]? with
      | some (tgt, args) => some (.jump tgt (envGetList env args))
      | none =>
          match defTgt with
          | some (tgt, args) => some (.jump tgt (envGetList env args))
          | none => none
  | .ret vals => some (.ret (envGetList env vals))
  | _ => none

/-- Pure executable evaluator for one basic block `blkId` of `fn` over `FuncMem`. -/
@[expose] def evalFuncBlock (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (fn : V4Fn) (blkId : BlockId) (slots : List (Option Nat))
    (args : List Val) (mem : FuncMem) : Option (BlockOutcome × FuncMem) :=
  match fn.blocks[blkId]? with
  | none => none
  | some blk =>
      match evalFuncOps symAddr ab tls blk.ops slots args.reverse mem with
      | none => none
      | some (env', mem') =>
          match evalFuncTerm blk.term env' with
          | some out => some (out, mem')
          | none => none

/-- One-time `.erased` memory + pure + SIMD op-list functionalization metatheorem. -/
theorem wpOps_of_evalFuncOps {A : V4Arch SepProp} [hRaw : HasArm64Raw A]
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {ops : List Op} {slots : List (Option Nat)} {env env' : List Val}
    {mem mem' : FuncMem} {k : List Val → SepProp} {F : SepProp}
    (hCheck : checkFuncOps ops = true)
    (hEval : evalFuncOps (A.symAddr envCtx) ab (A.tlsBase cfg) ops slots env mem = some (env', mem'))
    (hK : (interpFuncMem arm64V4Arch.logic mem' ∗ F) ⊢ k env') :
    (interpFuncMem arm64V4Arch.logic mem ∗ F) ⊢ wpOps A .erased envCtx cfg ab onExit ops env k := by
  induction ops generalizing slots env mem with
  | nil =>
      simp only [evalFuncOps, Option.some.injEq, Prod.mk.injEq] at hEval
      rcases hEval with ⟨rfl, rfl⟩
      exact hK
  | cons op rest ih =>
      simp only [checkFuncOps, List.all_cons, Bool.and_eq_true] at hCheck
      rcases hCheck with ⟨hOp, hRest⟩
      simp only [evalFuncOps] at hEval
      cases hStep : evalFuncOp (A.symAddr envCtx) ab (A.tlsBase cfg) op slots.head?.join env mem with
      | none => simp [hStep] at hEval
      | some pair =>
          rcases pair with ⟨env1, mem1⟩
          simp only [hStep] at hEval
          dsimp only [wpOps]
          cases op with
          | pure pop args =>
              simp only [evalFuncOp, Option.some.injEq, Prod.mk.injEq] at hStep
              rcases hStep with ⟨rfl, rfl⟩
              exact wpOp_pure_erased (ih hRest hEval)
          | assert cond =>
              simp only [evalFuncOp] at hStep
              split at hStep
              · rename_i hCond
                simp only [Option.some.injEq, Prod.mk.injEq] at hStep
                rcases hStep with ⟨rfl, rfl⟩
                have hL : A.logic.Entails (interpFuncMem arm64V4Arch.logic mem ∗ F)
                    (wpOp A .erased envCtx cfg ab onExit (.assert cond) env
                      (fun env' => wpOps A .erased envCtx cfg ab onExit rest env' k)) := by
                  dsimp only [wpOp]
                  exact A.logic.pure_sepConj_intro_left hCond (by rw [hRaw.logic_eq]; exact ih hRest hEval)
                rw [hRaw.logic_eq] at hL; exact hL
              · cases hStep
          | load w addrVar =>
              simp only [evalFuncOp] at hStep
              cases hS : slots.head?.join with
              | none => simp only [hS] at hStep; cases hStep
              | some slot =>
                  simp only [hS] at hStep
                  cases hRd : mem.readAt slot (envGet env addrVar).as64 w with
                  | none => simp only [hRd] at hStep; cases hStep
                  | some v =>
                      simp only [hRd, Option.some.injEq, Prod.mk.injEq] at hStep
                      rcases hStep with ⟨rfl, rfl⟩
                      have hL : A.logic.Entails (A.logic.sepConj (interpFuncMem A.logic mem) F)
                          (wpOp A .erased envCtx cfg ab onExit (.load w addrVar) env
                            (fun env' => wpOps A .erased envCtx cfg ab onExit rest env' k)) :=
                        FuncMem.readAt_wpOp_erased A envCtx cfg ab onExit (F := F) hRd
                          (by rw [hRaw.logic_eq]; exact ih hRest hEval)
                      rw [hRaw.logic_eq] at hL; exact hL
          | store w addrVar valVar =>
              simp only [evalFuncOp] at hStep
              cases hS : slots.head?.join with
              | none => simp only [hS] at hStep; cases hStep
              | some slot =>
                  simp only [hS] at hStep
                  cases hWr : mem.writeAt slot (envGet env addrVar).as64 w (envGet env valVar) with
                  | none => simp only [hWr] at hStep; cases hStep
                  | some m1 =>
                      simp only [hWr, Option.some.injEq, Prod.mk.injEq] at hStep
                      rcases hStep with ⟨rfl, rfl⟩
                      have hL : A.logic.Entails (A.logic.sepConj (interpFuncMem A.logic mem) F)
                          (wpOp A .erased envCtx cfg ab onExit (.store w addrVar valVar) env
                            (fun env' => wpOps A .erased envCtx cfg ab onExit rest env' k)) :=
                        FuncMem.writeAt_wpOp_erased A envCtx cfg ab onExit (F := F) hWr
                          (by rw [hRaw.logic_eq]; exact ih hRest hEval)
                      rw [hRaw.logic_eq] at hL; exact hL
          | isaRaw id args =>
              simp only [checkFuncOp] at hOp
              simp only [evalFuncOp] at hStep
              cases hEv : arm64RawDetEval id (envGetList env args) with
              | none => simp [hEv] at hStep
              | some outs =>
                  simp only [hEv, Option.some.injEq, Prod.mk.injEq] at hStep
                  rcases hStep with ⟨rfl, rfl⟩
                  exact wpOp_isaRaw_arm64DetEval hOp hEv (ih hRest hEval)
          | _ => simp [checkFuncOp] at hOp

/-- One-time `.erased` terminator soundness for `evalFuncTerm`. -/
theorem wpTerm_of_evalFuncTerm {A : V4Arch SepProp} [hRaw : HasArm64Raw A]
    {envCtx : A.EnvCtx} {blkId : BlockId}
    {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    {t : Term} {env : List Val} {out : BlockOutcome} {P : SepProp}
    (hEval : evalFuncTerm t env = some out)
    (hK : match out with
          | .jump tgt nextArgs => P ⊢ jump tgt nextArgs
          | .ret retVals => P ⊢ post retVals) :
    P ⊢ wpTerm A .erased envCtx blkId jump post tailPost t env := by
  have hL : A.logic.Entails P (wpTerm A .erased envCtx blkId jump post tailPost t env) := by
    cases t with
    | br tgt args =>
        simp only [evalFuncTerm, Option.some.injEq] at hEval
        subst hEval; rw [hRaw.logic_eq]; exact hK
    | condBr cond tBlk tArgs eBlk eArgs =>
        simp only [evalFuncTerm] at hEval
        dsimp only [wpTerm]
        rw [A.emitLeak_erased, A.logic.emp_sepConj]
        cases hCond : (envGet env cond).asBool with
        | true =>
            simp only [hCond, ↓reduceIte, Option.some.injEq] at hEval; subst hEval
            rw [hRaw.logic_eq]; exact hK
        | false =>
            simp only [hCond, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hEval; subst hEval
            rw [hRaw.logic_eq]; exact hK
    | switch scrut arms defTgt =>
        simp only [evalFuncTerm] at hEval
        dsimp only [wpTerm]
        cases hArm : arms[(envGet env scrut).asNat]? with
        | some arm =>
            simp only [hArm, Option.some.injEq] at hEval; subst hEval
            dsimp only []
            rw [A.emitLeak_erased, A.logic.emp_sepConj, hRaw.logic_eq]; exact hK
        | none =>
            simp only [hArm] at hEval
            cases hDef : defTgt with
            | none => simp [hDef] at hEval
            | some d =>
                simp only [hDef, Option.some.injEq] at hEval; subst hEval
                dsimp only []
                rw [A.emitLeak_erased, A.logic.emp_sepConj, hRaw.logic_eq]; exact hK
    | ret vals =>
        simp only [evalFuncTerm, Option.some.injEq] at hEval
        subst hEval; rw [hRaw.logic_eq]; exact hK
    | _ => simp [evalFuncTerm] at hEval
  rw [hRaw.logic_eq] at hL; exact hL

/-- One-time `.erased` Certified Block Functionalization Metatheorem:
    lifts an entire basic block (loads, stores, pure ops, SIMD/crypto `isaRaw`, and terminator)
    directly to `evalFuncBlock` with zero separation-logic stepping inside the block. -/
theorem wpBlockTerm_of_evalFuncBlock {A : V4Arch SepProp} [hRaw : HasArm64Raw A]
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {blkId : BlockId} {slots : List (Option Nat)} {args : List Val}
    {mem mem' : FuncMem} {out : BlockOutcome} {F : SepProp}
    (hCheck : (fn.blocks[blkId]?.map checkFuncBlock).getD false = true)
    (hEval : evalFuncBlock (A.symAddr envCtx) ab (A.tlsBase cfg) fn blkId slots args mem = some (out, mem'))
    (hK : match out with
          | .jump tgt nextArgs =>
              (interpFuncMem arm64V4Arch.logic mem' ∗ F) ⊢
                wpBlockTerm A .erased envCtx cfg fn ab post tailPost onExit tgt nextArgs
          | .ret retVals =>
              (interpFuncMem arm64V4Arch.logic mem' ∗ F) ⊢ post retVals) :
    (interpFuncMem arm64V4Arch.logic mem ∗ F) ⊢
      wpBlockTerm A .erased envCtx cfg fn ab post tailPost onExit blkId args := by
  unfold evalFuncBlock at hEval
  cases hBlk : fn.blocks[blkId]? with
  | none => simp [hBlk] at hEval
  | some blk =>
      simp only [hBlk, Option.map_some, Option.getD_some, checkFuncBlock, Bool.and_eq_true] at hCheck
      simp only [hBlk] at hEval
      cases hOps : evalFuncOps (A.symAddr envCtx) ab (A.tlsBase cfg) blk.ops slots args.reverse mem with
      | none => simp [hOps] at hEval
      | some pair =>
          rcases pair with ⟨env', mem1⟩
          simp only [hOps] at hEval
          cases hTerm : evalFuncTerm blk.term env' with
          | none => simp [hTerm] at hEval
          | some out1 =>
              simp only [hTerm, Option.some.injEq, Prod.mk.injEq] at hEval
              rcases hEval with ⟨rfl, rfl⟩
              have hL : A.logic.Entails (interpFuncMem arm64V4Arch.logic mem ∗ F)
                  (wpBlockTerm A .erased envCtx cfg fn ab post tailPost onExit blkId args) := by
                refine wpBlockTerm_enter_erased_eq hBlk rfl ?_
                rw [hRaw.logic_eq]
                refine wpOps_of_evalFuncOps hCheck.1 hOps ?_
                cases out1 <;> exact wpTerm_of_evalFuncTerm hTerm hK
              rw [hRaw.logic_eq] at hL; exact hL

/-- One-time single-block straight-line function functionalization directly into `wpFnTerm`. -/
theorem wpFnTerm_of_evalFuncBlock {A : V4Arch SepProp} [hRaw : HasArm64Raw A]
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {slots : List (Option Nat)} {args retVals : List Val}
    {mem mem' : FuncMem} {F : SepProp}
    (hCheck : (fn.blocks[fn.entry]?.map checkFuncBlock).getD false = true)
    (hEval : evalFuncBlock (A.symAddr envCtx) ab (A.tlsBase cfg) fn fn.entry slots args mem =
      some (.ret retVals, mem'))
    (hK : (interpFuncMem arm64V4Arch.logic mem' ∗ F) ⊢ post retVals) :
    (interpFuncMem arm64V4Arch.logic mem ∗ F) ⊢
      wpFnTerm A .erased envCtx cfg fn ab post tailPost onExit args :=
  wpBlockTerm_of_evalFuncBlock hCheck hEval hK

/-! ## 3. `.traced` Constant-Time Block Functionalization (`arm64TracedArch`) -/

/-- Pure executable traced single-op evaluator over `(env, mem, tr)` returning the updated state
    and exact concrete `List Arm64.Effect` trace. -/
@[expose] def evalCtFuncOp (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (op : Op) (slotHint : Option Nat) (env : List Val) (mem : FuncMem)
    (tr : List _root_.Arm64.Effect) : Option (List Val × FuncMem × List _root_.Arm64.Effect) :=
  match op with
  | .pure (.bin bop w) args =>
      if bop.isDiv then none
      else some (evalCorePureOp symAddr ab tls (.bin bop w) (envGetList env args) :: env, mem, tr)
  | .pure pop args =>
      some (evalCorePureOp symAddr ab tls pop (envGetList env args) :: env, mem, tr)
  | .assert cond =>
      if (envGet env cond).asBool then some (env, mem, tr) else none
  | .load w addrVar =>
      match slotHint with
      | some slot =>
          let a := (envGet env addrVar).as64
          match mem.readAt slot a w with
          | some v => some (v :: env, mem, tr ++ [.memRead a w.bytes])
          | none => none
      | none => none
  | .store w addrVar valVar =>
      match slotHint with
      | some slot =>
          let a := (envGet env addrVar).as64
          match mem.writeAt slot a w (envGet env valVar) with
          | some mem' => some (env, mem', tr ++ [.memWrite a w.bytes])
          | none => none
      | none => none
  | .isaRaw id args =>
      let ins := envGetList env args
      match arm64RawTable id, arm64RawDetEval id ins with
      | some (.pureDet, .ditSafe, _), some outs =>
          if id != 0x118 then some (outs.reverse ++ env, mem, tr) else none
      | some (.pureDet, .leakInputs, _), some outs =>
          if id != 0x118 then
            some (outs.reverse ++ env, mem, tr ++ [.nonDit (arm64RawSimdLeakWords id ins)])
          else none
      | _, _ => none
  | _ => none

/-- Pure executable traced evaluator for a list of CT-safe memory + pure + SIMD operations. -/
@[expose] def evalCtFuncOps (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64) :
    List Op → List (Option Nat) → List Val → FuncMem → List _root_.Arm64.Effect →
    Option (List Val × FuncMem × List _root_.Arm64.Effect)
  | [], _, env, mem, tr => some (env, mem, tr)
  | op :: rest, slots, env, mem, tr =>
      match evalCtFuncOp symAddr ab tls op (slots.head?.join) env mem tr with
      | some (env', mem', tr') => evalCtFuncOps symAddr ab tls rest slots.tail env' mem' tr'
      | none => none

/-- Pure executable traced terminator evaluator appending `.branch` / `.switchArm` effects. -/
@[expose] def evalCtFuncTerm (blkId : BlockId) (t : Term) (env : List Val)
    (tr : List _root_.Arm64.Effect) : Option (BlockOutcome × List _root_.Arm64.Effect) :=
  match t with
  | .br tgt args => some (.jump tgt (envGetList env args), tr)
  | .condBr cond tBlk tArgs eBlk eArgs =>
      let taken := (envGet env cond).asBool
      let tr' := tr ++ [.pc (BitVec.ofNat 64 blkId), .pc (if taken then 1#64 else 0#64)]
      if taken then some (.jump tBlk (envGetList env tArgs), tr')
      else some (.jump eBlk (envGetList env eArgs), tr')
  | .switch scrut arms defTgt =>
      let idx := (envGet env scrut).asNat
      let tr' := tr ++ [.pc (BitVec.ofNat 64 blkId), .pc (BitVec.ofNat 64 idx)]
      match arms[idx]? with
      | some (tgt, args) => some (.jump tgt (envGetList env args), tr')
      | none =>
          match defTgt with
          | some (tgt, args) => some (.jump tgt (envGetList env args), tr')
          | none => none
  | .ret vals => some (.ret (envGetList env vals), tr)
  | _ => none

/-- Pure executable traced block evaluator returning `(outcome, mem', tr')` (including the
    leading `.blockEntry blkId` hardware PC event). -/
@[expose] def evalCtFuncBlock (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (fn : V4Fn) (blkId : BlockId) (slots : List (Option Nat))
    (args : List Val) (mem : FuncMem) (tr : List _root_.Arm64.Effect) :
    Option (BlockOutcome × FuncMem × List _root_.Arm64.Effect) :=
  match fn.blocks[blkId]? with
  | none => none
  | some blk =>
      let tr0 := tr ++ [.pc (BitVec.ofNat 64 blkId)]
      match evalCtFuncOps symAddr ab tls blk.ops slots args.reverse mem tr0 with
      | none => none
      | some (env', mem', tr1) =>
          match evalCtFuncTerm blkId blk.term env' tr1 with
          | some (out, tr2) => some (out, mem', tr2)
          | none => none

/-- Decidable check that a `V4Block` is CT-functionalizable over `FuncMem`. -/
@[expose] def checkCtFuncBlock (blk : V4Block) : Bool :=
  checkCtFuncOps blk.ops && checkFuncTerm blk.term

private theorem arm64Traced_effStep_unbounded {ev : LeakEvent} {effs : List _root_.Arm64.Effect}
    {tr : List _root_.Arm64.Effect} {K : List _root_.Arm64.Effect → SepProp} {P : SepProp}
    (hEv : arm64V5LeakToEffects? ev = some effs)
    (hNotVar : ∀ id, ev ≠ .rawVarTime id)
    (hK : (ctUnboundedCtx ∗ ditOwn .discarded true ∗ P) ⊢ K (tr ++ effs)) :
    (ctUnboundedCtx ∗ ditOwn .discarded true ∗ P) ⊢ effStep arm64TracedArch ev tr K := by
  unfold effStep
  have hLeak : arm64TracedArch.leakToEffects? ev = some effs := hEv
  rw [hLeak]
  have hMint := arm64EmitLeak_traced_unbounded_mint ev (by
    cases ev <;> first | rfl | exact absurd rfl (hNotVar _))
  change (ctUnboundedCtx ∗ ditOwn .discarded true ∗ P) ⊢
    (arm64V4Arch.emitLeak .traced ev ∗ K (tr ++ effs))
  refine Entails.trans (Entails.trans (by sep_perm)
    (sepConj_mono hMint (Entails.refl P))) ?_
  refine Entails.trans (by sep_perm :
    (((ctUnboundedCtx ∗ ditOwn .discarded true) ∗ arm64V4Arch.emitLeak .traced ev) ∗ P) ⊢
    (arm64V4Arch.emitLeak .traced ev ∗ (ctUnboundedCtx ∗ ditOwn .discarded true ∗ P))) ?_
  exact sepConj_mono_right _ hK

/-- One-time `.traced` CT op-list functionalization metatheorem under `ctUnboundedCtx ∗ ditOwn`:
    simultaneously computes the final SSA env, final `FuncMem`, AND exact concrete trace `tr'`. -/
theorem wpTracedOps_of_evalCtFuncOps
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {callRec : TracedCallHandler SepProp arm64TracedArch.arch.DivW}
    {callInd : TracedCallIndEnv SepProp arm64TracedArch.arch.DivW}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {ops : List Op} {slots : List (Option Nat)} {env env' : List Val}
    {mem mem' : FuncMem} {tr tr' : List _root_.Arm64.Effect}
    {k : List Val → List _root_.Arm64.Effect → SepProp} {F : SepProp}
    (hCheck : checkCtFuncOps ops = true)
    (hEval : evalCtFuncOps (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
      ops slots env mem tr = some (env', mem', tr'))
    (hK : (interpFuncMem arm64V4Arch.logic mem' ∗ ctUnboundedCtx ∗ ditOwn .discarded true ∗ F) ⊢
      k env' tr') :
    (interpFuncMem arm64V4Arch.logic mem ∗ ctUnboundedCtx ∗ ditOwn .discarded true ∗ F) ⊢
      wpTracedOps arm64TracedArch envCtx cfg callRec callInd ab onExit ops env tr k := by
  induction ops generalizing slots env mem tr with
  | nil =>
      simp only [evalCtFuncOps, Option.some.injEq, Prod.mk.injEq] at hEval
      rcases hEval with ⟨rfl, rfl, rfl⟩
      exact hK
  | cons op rest ih =>
      simp only [checkCtFuncOps, List.all_cons, Bool.and_eq_true] at hCheck
      rcases hCheck with ⟨hOp, hRest⟩
      simp only [evalCtFuncOps] at hEval
      cases hStep : evalCtFuncOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
          op slots.head?.join env mem tr with
      | none => simp [hStep] at hEval
      | some triple =>
          rcases triple with ⟨env1, mem1, tr1⟩
          simp only [hStep] at hEval
          dsimp only [wpTracedOps]
          cases op with
          | pure pop args =>
              cases pop with
              | bin bop w =>
                  simp only [checkCtFuncOp, Bool.not_eq_true'] at hOp
                  simp only [evalCtFuncOp, hOp, Bool.false_eq_true, ↓reduceIte,
                    Option.some.injEq, Prod.mk.injEq] at hStep
                  rcases hStep with ⟨rfl, rfl, rfl⟩
                  dsimp only [wpTracedOp]
                  simp only [hOp, Bool.false_eq_true, ↓reduceIte]
                  exact ih hRest hEval
              | _ =>
                  simp only [evalCtFuncOp, Option.some.injEq, Prod.mk.injEq] at hStep
                  rcases hStep with ⟨rfl, rfl, rfl⟩
                  dsimp only [wpTracedOp]
                  exact ih hRest hEval
          | assert cond =>
              simp only [evalCtFuncOp] at hStep
              split at hStep
              · rename_i hCond
                simp only [Option.some.injEq, Prod.mk.injEq] at hStep
                rcases hStep with ⟨rfl, rfl, rfl⟩
                exact arm64WpTracedOps_assert hCond (ih hRest hEval)
              · cases hStep
          | load w addrVar =>
              simp only [evalCtFuncOp] at hStep
              cases hS : slots.head?.join with
              | none => simp only [hS] at hStep; cases hStep
              | some slot =>
                  simp only [hS] at hStep
                  cases hRd : mem.readAt slot (envGet env addrVar).as64 w with
                  | none => simp only [hRd] at hStep; cases hStep
                  | some v =>
                      simp only [hRd, Option.some.injEq, Prod.mk.injEq] at hStep
                      rcases hStep with ⟨rfl, rfl, rfl⟩
                      exact FuncMem.readAt_wpTracedOp_unbounded hRd (ih hRest hEval)
          | store w addrVar valVar =>
              simp only [evalCtFuncOp] at hStep
              cases hS : slots.head?.join with
              | none => simp only [hS] at hStep; cases hStep
              | some slot =>
                  simp only [hS] at hStep
                  cases hWr : mem.writeAt slot (envGet env addrVar).as64 w (envGet env valVar) with
                  | none => simp only [hWr] at hStep; cases hStep
                  | some m1 =>
                      simp only [hWr, Option.some.injEq, Prod.mk.injEq] at hStep
                      rcases hStep with ⟨rfl, rfl, rfl⟩
                      exact FuncMem.writeAt_wpTracedOp_unbounded hWr (ih hRest hEval)
          | isaRaw id args =>
              simp only [evalCtFuncOp] at hStep
              cases hTab : arm64RawTable id with
              | none => simp [hTab] at hStep
              | some t3 =>
                  rcases t3 with ⟨eff, timing, retTys⟩
                  cases eff with
                  | pureUndef => simp [hTab] at hStep
                  | pureDet =>
                      cases hEv : arm64RawDetEval id (envGetList env args) with
                      | none => simp [hTab, hEv] at hStep
                      | some outs =>
                          cases timing with
                          | ditSafe =>
                              simp only [hTab, hEv, bne_iff_ne, ne_eq] at hStep
                              split at hStep
                              · simp only [Option.some.injEq, Prod.mk.injEq] at hStep
                                rcases hStep with ⟨rfl, rfl, rfl⟩
                                refine wpTracedOps_isaRaw_ditSafe (T := arm64TracedArch) (id := id)
                                  (by change arm64V4Arch.rawTable id = _; rw [arm64V4Arch_rawTable]; exact hTab)
                                  rfl fun outs' hRel _ => ?_
                                have hEq := arm64RawDetEval_det hEv cfg outs' (by simpa [arm64V4Arch_rawRel] using hRel)
                                subst hEq; exact ih hRest hEval
                              · cases hStep
                          | leakInputs =>
                              simp only [hTab, hEv, bne_iff_ne, ne_eq] at hStep
                              split at hStep
                              · simp only [Option.some.injEq, Prod.mk.injEq] at hStep
                                rcases hStep with ⟨rfl, rfl, rfl⟩
                                refine wpTracedOps_isaRaw_leakInputs (T := arm64TracedArch) (id := id)
                                  (by change arm64V4Arch.rawTable id = _; rw [arm64V4Arch_rawTable]; exact hTab)
                                  rfl rfl
                                  (Rest := interpFuncMem arm64V4Arch.logic mem ∗ ctUnboundedCtx ∗
                                    ditOwn .discarded true ∗ F) ?_ fun outs' hRel _ => ?_
                                · have hMint := arm64EmitLeak_traced_unbounded_mint
                                    (.rawInputs id (envGetList env args)) rfl
                                  change (interpFuncMem arm64V4Arch.logic mem ∗ ctUnboundedCtx ∗
                                      ditOwn .discarded true ∗ F) ⊢
                                    (arm64V4Arch.emitLeak .traced (.rawInputs id (envGetList env args)) ∗
                                      interpFuncMem arm64V4Arch.logic mem ∗ ctUnboundedCtx ∗
                                      ditOwn .discarded true ∗ F)
                                  refine Entails.trans (Entails.trans (by sep_perm)
                                    (sepConj_mono hMint (Entails.refl (interpFuncMem arm64V4Arch.logic mem ∗ F)))) ?_
                                  sep_perm
                                · have hEq := arm64RawDetEval_det hEv cfg outs' (by simpa [arm64V4Arch_rawRel] using hRel)
                                  subst hEq; exact ih hRest hEval
                              · cases hStep
                          | varTime => simp [hTab, hEv] at hStep
          | _ => simp [checkCtFuncOp] at hOp

/-- One-time `.traced` terminator soundness for `evalCtFuncTerm`. -/
theorem wpTracedTerm_of_evalCtFuncTerm
    {envCtx : Arm64EnvCtx} {blkId : BlockId}
    {callRec : TracedCallHandler SepProp arm64TracedArch.arch.DivW}
    {callInd : TracedCallIndEnv SepProp arm64TracedArch.arch.DivW}
    {jump : BlockId → List Val → List _root_.Arm64.Effect → SepProp}
    {post tailPost : List Val → List _root_.Arm64.Effect → SepProp}
    {t : Term} {env : List Val} {tr tr' : List _root_.Arm64.Effect} {out : BlockOutcome} {P : SepProp}
    (hEval : evalCtFuncTerm blkId t env tr = some (out, tr'))
    (hK : match out with
          | .jump tgt nextArgs => (ctUnboundedCtx ∗ ditOwn .discarded true ∗ P) ⊢ jump tgt nextArgs tr'
          | .ret retVals => (ctUnboundedCtx ∗ ditOwn .discarded true ∗ P) ⊢ post retVals tr') :
    (ctUnboundedCtx ∗ ditOwn .discarded true ∗ P) ⊢
      wpTracedTerm arm64TracedArch envCtx callRec callInd blkId jump post tailPost t env tr := by
  cases t with
  | br tgt args =>
      simp only [evalCtFuncTerm, Option.some.injEq, Prod.mk.injEq] at hEval
      rcases hEval with ⟨rfl, rfl⟩; exact hK
  | condBr cond tBlk tArgs eBlk eArgs =>
      simp only [evalCtFuncTerm] at hEval
      dsimp only [wpTracedTerm]
      refine arm64Traced_effStep_unbounded (ev := .branch blkId (envGet env cond).asBool) rfl
        (fun _ h => nomatch h) ?_
      cases hCond : (envGet env cond).asBool with
      | true =>
          simp only [hCond, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hEval
          rcases hEval with ⟨rfl, rfl⟩
          exact hK
      | false =>
          simp only [hCond, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hEval
          rcases hEval with ⟨rfl, rfl⟩
          exact hK
  | switch scrut arms defTgt =>
      simp only [evalCtFuncTerm] at hEval
      dsimp only [wpTracedTerm]
      cases hArm : arms[(envGet env scrut).asNat]? with
      | some arm =>
          simp only [hArm, Option.some.injEq, Prod.mk.injEq] at hEval
          rcases hEval with ⟨rfl, rfl⟩
          exact arm64Traced_effStep_unbounded (ev := .switchArm blkId (envGet env scrut).asNat) rfl
            (fun _ h => nomatch h) hK
      | none =>
          simp only [hArm] at hEval
          cases hDef : defTgt with
          | none => simp [hDef] at hEval
          | some d =>
              simp only [hDef, Option.some.injEq, Prod.mk.injEq] at hEval
              rcases hEval with ⟨rfl, rfl⟩
              exact arm64Traced_effStep_unbounded (ev := .switchArm blkId (envGet env scrut).asNat) rfl
                (fun _ h => nomatch h) hK
  | ret vals =>
      simp only [evalCtFuncTerm, Option.some.injEq, Prod.mk.injEq] at hEval
      rcases hEval with ⟨rfl, rfl⟩; exact hK
  | _ => simp [evalCtFuncTerm] at hEval

/-- One-time `.traced` terminator soundness requiring ONLY `ditOwn .discarded true ∗ P`
    (zero `ctUnboundedCtx`!). Supports `.ret`, `.br`, and `.condBr`. -/
theorem wpTracedTerm_of_evalCtFuncTerm_dit
    {envCtx : Arm64EnvCtx} {blkId : BlockId}
    {callRec : TracedCallHandler SepProp arm64TracedArch.arch.DivW}
    {callInd : TracedCallIndEnv SepProp arm64TracedArch.arch.DivW}
    {jump : BlockId → List Val → List _root_.Arm64.Effect → SepProp}
    {post tailPost : List Val → List _root_.Arm64.Effect → SepProp}
    {t : Term} {env : List Val} {tr tr' : List _root_.Arm64.Effect} {out : BlockOutcome} {P : SepProp}
    (hNoSwitch : match t with | .switch _ _ _ => False | _ => True := by trivial)
    (hEval : evalCtFuncTerm blkId t env tr = some (out, tr'))
    (hK : match out with
          | .jump tgt nextArgs => (ditOwn .discarded true ∗ P) ⊢ jump tgt nextArgs tr'
          | .ret retVals => (ditOwn .discarded true ∗ P) ⊢ post retVals tr') :
    (ditOwn .discarded true ∗ P) ⊢
      wpTracedTerm arm64TracedArch envCtx callRec callInd blkId jump post tailPost t env tr := by
  cases t with
  | ret vars =>
      simp only [evalCtFuncTerm, Option.some.injEq, Prod.mk.injEq] at hEval
      rcases hEval with ⟨rfl, rfl⟩
      exact arm64WpTracedTerm_ret hK
  | br tgt args =>
      simp only [evalCtFuncTerm, Option.some.injEq, Prod.mk.injEq] at hEval
      rcases hEval with ⟨rfl, rfl⟩
      exact arm64WpTracedTerm_br hK
  | condBr cond tBlk tArgs eBlk eArgs =>
      simp only [evalCtFuncTerm] at hEval
      cases hC : (envGet env cond).asBool with
      | true =>
          simp only [hC, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hEval
          rcases hEval with ⟨rfl, rfl⟩
          refine Entails.trans (by sep_perm)
            (arm64WpTracedTerm_condBr_dit (Pre := P) (taken := true) hC ?_)
          exact Entails.trans (by sep_perm) hK
      | false =>
          simp only [hC, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hEval
          rcases hEval with ⟨rfl, rfl⟩
          refine Entails.trans (by sep_perm)
            (arm64WpTracedTerm_condBr_dit (Pre := P) (taken := false) hC ?_)
          exact Entails.trans (by sep_perm) hK
  | switch _ _ _ => exact False.elim hNoSwitch
  | _ => simp [evalCtFuncTerm] at hEval

/-- One-time `.traced` pure `.ditSafe` block entry theorem requiring ONLY `ditOwn .discarded true ∗ P`
    (zero `ctUnboundedCtx`!). -/
theorem wpTracedBlock_of_ditSafePureTypedBlock
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {callRec : TracedCallHandler SepProp arm64TracedArch.arch.DivW}
    {callInd : TracedCallIndEnv SepProp arm64TracedArch.arch.DivW}
    {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → List _root_.Arm64.Effect → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {blkId : BlockId} {blk : V4Block} {tenv' : List Ty} {args : List Val}
    {tr : List _root_.Arm64.Effect} {P : SepProp}
    (hCallMono : TracedCallHandlerMono arm64V4Arch.logic callRec)
    (hBlk : fn.blocks[blkId]? = some blk)
    (hChk : checkPureTypedOps blk.params.reverse blk.ops = some tenv')
    (hDit : checkDitSafePureOps blk.ops = true)
    (hTys : valsHaveTys args blk.params)
    (hTerm : (ditOwn .discarded true ∗ P) ⊢
      wpTracedTerm arm64TracedArch envCtx callRec callInd blkId
        (wpTracedBlock arm64TracedArch envCtx cfg callRec callInd fn ab post tailPost onExit)
        post tailPost blk.term
        (evalPureTypedOps (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
          blk.ops args.reverse)
        (tr ++ [.pc (BitVec.ofNat 64 blkId)])) :
    (ditOwn .discarded true ∗ P) ⊢
      wpTracedBlock arm64TracedArch envCtx cfg callRec callInd fn ab post tailPost onExit
        blkId args tr := by
  have hRevTys : valsHaveTys args.reverse blk.params.reverse := by
    unfold valsHaveTys at hTys ⊢; rw [List.map_reverse, hTys]
  refine Entails.trans (by sep_perm)
    (arm64WpTracedBlock_enter_dit (P := P) hCallMono hBlk ?_)
  exact Entails.trans (by sep_perm) (wpTracedOps_of_ditSafePureTypedOps hChk hDit hRevTys hTerm)

/-- One-time `.traced` Certified Constant-Time Block Functionalization Metatheorem:
    lifts a complete CT-safe basic block directly to `evalCtFuncBlock`, yielding both the pure
    output state and the exact concrete hardware effect trace `tr'`. -/
theorem wpTracedBlock_of_evalCtFuncBlock
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {callRec : TracedCallHandler SepProp arm64TracedArch.arch.DivW}
    {callInd : TracedCallIndEnv SepProp arm64TracedArch.arch.DivW}
    {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → List _root_.Arm64.Effect → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {blkId : BlockId} {slots : List (Option Nat)} {args : List Val}
    {mem mem' : FuncMem} {tr tr' : List _root_.Arm64.Effect} {out : BlockOutcome} {F : SepProp}
    (hCallMono : TracedCallHandlerMono arm64V4Arch.logic callRec)
    (hCheck : (fn.blocks[blkId]?.map checkCtFuncBlock).getD false = true)
    (hEval : evalCtFuncBlock (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
      fn blkId slots args mem tr = some (out, mem', tr'))
    (hK : match out with
          | .jump tgt nextArgs =>
              (interpFuncMem arm64V4Arch.logic mem' ∗ ctUnboundedCtx ∗ ditOwn .discarded true ∗ F) ⊢
                wpTracedBlock arm64TracedArch envCtx cfg callRec callInd fn ab post tailPost onExit
                  tgt nextArgs tr'
          | .ret retVals =>
              (interpFuncMem arm64V4Arch.logic mem' ∗ ctUnboundedCtx ∗ ditOwn .discarded true ∗ F) ⊢
                post retVals tr') :
    (interpFuncMem arm64V4Arch.logic mem ∗ ctUnboundedCtx ∗ ditOwn .discarded true ∗ F) ⊢
      wpTracedBlock arm64TracedArch envCtx cfg callRec callInd fn ab post tailPost onExit
        blkId args tr := by
  unfold evalCtFuncBlock at hEval
  cases hBlk : fn.blocks[blkId]? with
  | none => simp [hBlk] at hEval
  | some blk =>
      simp only [hBlk, Option.map_some, Option.getD_some, checkCtFuncBlock, Bool.and_eq_true] at hCheck
      simp only [hBlk] at hEval
      cases hOps : evalCtFuncOps (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
          blk.ops slots args.reverse mem (tr ++ [.pc (BitVec.ofNat 64 blkId)]) with
      | none => simp [hOps] at hEval
      | some triple =>
          rcases triple with ⟨env', mem1, tr1⟩
          simp only [hOps] at hEval
          cases hTerm : evalCtFuncTerm blkId blk.term env' tr1 with
          | none => simp [hTerm] at hEval
          | some pair =>
              rcases pair with ⟨out1, tr2⟩
              simp only [hTerm, Option.some.injEq, Prod.mk.injEq] at hEval
              rcases hEval with ⟨rfl, rfl, rfl⟩
              have hMint := arm64EmitLeak_traced_unbounded_mint (.blockEntry blkId) rfl
              refine wpTracedBlock_enter (T := arm64TracedArch) hCallMono hBlk rfl rfl
                (Rest := interpFuncMem arm64V4Arch.logic mem ∗ ctUnboundedCtx ∗ ditOwn .discarded true ∗ F) ?_ ?_
              · change (interpFuncMem arm64V4Arch.logic mem ∗ ctUnboundedCtx ∗ ditOwn .discarded true ∗ F) ⊢
                  (arm64V4Arch.emitLeak .traced (.blockEntry blkId) ∗
                    interpFuncMem arm64V4Arch.logic mem ∗ ctUnboundedCtx ∗ ditOwn .discarded true ∗ F)
                refine Entails.trans (Entails.trans (by sep_perm)
                  (sepConj_mono hMint (Entails.refl (interpFuncMem arm64V4Arch.logic mem ∗ F)))) ?_
                sep_perm
              · refine wpTracedOps_of_evalCtFuncOps hCheck.1 hOps ?_
                refine Entails.trans (by sep_perm :
                  (interpFuncMem arm64V4Arch.logic mem1 ∗ ctUnboundedCtx ∗ ditOwn .discarded true ∗ F) ⊢
                  (ctUnboundedCtx ∗ ditOwn .discarded true ∗ (interpFuncMem arm64V4Arch.logic mem1 ∗ F))) ?_
                refine wpTracedTerm_of_evalCtFuncTerm (P := interpFuncMem arm64V4Arch.logic mem1 ∗ F) hTerm ?_
                cases out1 <;> exact Entails.trans (by sep_perm) hK

/-- One-time single-block straight-line CT function functionalization directly into `wpTracedFn`. -/
theorem wpTracedFn_of_evalCtFuncBlock
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {callRec : TracedCallHandler SepProp arm64TracedArch.arch.DivW}
    {callInd : TracedCallIndEnv SepProp arm64TracedArch.arch.DivW}
    {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → List _root_.Arm64.Effect → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {slots : List (Option Nat)} {args retVals : List Val}
    {mem mem' : FuncMem} {tr tr' : List _root_.Arm64.Effect} {F : SepProp}
    (hCallMono : TracedCallHandlerMono arm64V4Arch.logic callRec)
    (hCheck : (fn.blocks[fn.entry]?.map checkCtFuncBlock).getD false = true)
    (hEval : evalCtFuncBlock (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
      fn fn.entry slots args mem tr = some (.ret retVals, mem', tr'))
    (hK : (interpFuncMem arm64V4Arch.logic mem' ∗ ctUnboundedCtx ∗ ditOwn .discarded true ∗ F) ⊢
      post retVals tr') :
    (interpFuncMem arm64V4Arch.logic mem ∗ ctUnboundedCtx ∗ ditOwn .discarded true ∗ F) ⊢
      wpTracedFn arm64TracedArch envCtx cfg callRec callInd fn ab post tailPost onExit args tr :=
  wpTracedBlock_of_evalCtFuncBlock hCallMono hCheck hEval hK

end

end ProofLib.Arm64.V5
