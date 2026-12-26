/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrHandleInitEval -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow -- proof-setup: allow-public-import
import VCVio.OracleComp.SimSemantics.SimulateQ

/-!
# SH-CR `FunVM` Session & Registration Query Handlers (`62..65`) Evaluation & Coupling

Provides pure `OracleComp` specs (`handle*Spec`), `EvalOk` + `FCost` + invariant preservation
theorems (`eval_handle*Fn`), and `simulateQ (primBaseImpl P)` `EvalDistEq` coupling against
`pqxdhKeyIndShCrActivePrimImpl1Key true S` (`evalDistEq_handle*Spec`) for the 4 session and
registration SH-CR handlers (`62..65`):
1. `handleTestSessFn` (fn 62) — session test query (using `isKeyIndSessionTestable_stripProv`).
2. `handleRevealSessFn` (fn 63) — session key reveal query.
3. `handleRegisterKeyFn` (fn 64) — adversary key registration.
4. `handleRevealSpkSkFn` (fn 65) — SPK secret key reveal (`spkEntryToFVal` ignores `b.revealed`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrSessHandlersEval

open OracleComp OracleSpec
open _root_.SignalPqxdh (Setup Bytes DRKey SessionId KeyIndInitiatorEntry KeyIndResponse
  PrimQuery primSpec Primitives PrimBaseSpec primBaseImpl isKeyIndSessionTestable)
open _root_.SignalPqxdh.Security (pqxdhKeyIndImplPrim)
open _root_.SignalPqxdh.Security.RoKem (ShCrState KeyIndShCrState liftShCrBasePrim
  pqxdhKeyIndShCrPrimImpl)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow
  (pqxdhKeyIndShCrActivePrimImpl1Key)
open Computational.Proofs.WordRAMVM.FunVM.Syntax
  (FVal FVar FStmt FFunc FProg FEnv FCost OracleHandler evalFStmt mkCalleeEnv)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto
  (HandlesPrimOracle CryptoInstalled primQueryOp optToFVal drKeyToFVal seqList)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg
  (cryptoBaseId idRevList idSidEq idFindSpkByKey idFindSessBySid idMapMarkSess
   revListFn sidEqFn findSpkByKeyFn findSessBySidFn mapMarkSessFn mkRespNone
   handleTestSessFn handleRevealSessFn handleRegisterKeyFn handleRevealSpkSkFn
   sessionIdToFVal keyIndRespToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase
  (EvalOk evalPureBlock evalPurePrefix PrimCostBounded ShcrVMState ShcrVMInv
   spkEntryToFVal initSessToFVal respSessToFVal shcrVMStateToFVal
   shortAns_x25519Base_len shortAns_pow8_len nat_lin_mono
   le_maxB_of_le_pow14 le_maxB_of_eq_32
   nat_add_k_l nat_add_k_r nat_add_le_k_l nat_add_le_k_r nat_lin1_add)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPureHelpers
  (EvalOk.call_pure eval_findSpkByKeyFn eval_findInitSessFn eval_findRespSessFn
   eval_mapMarkInitSessFn eval_mapMarkRespSessFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers
  (fcost_add_steps fcost_add_bulk fcost_add_q fcost_add_heap EmitShort
   primUnitStep primUnitBulk primUnitHeap
   simulateQ_primQueryOp_x25519Base simulateQ_primQueryOp_pow8
   simulateQ_primQ_x25519Base simulateQ_primQ_pow8)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPartnerRoHelpers (ShcrVMStructInv)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrInitEval
  (stripProv stripProvHst isKeyIndSessionTestable_stripProv eval_call_x25519Base eval_call_pow8)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrHandleInitEval (PausedFresh)

/-! ## 0. Shared Private Helper Lemmas -/

private theorem liftShCrBasePrim_run {S : Setup} {Base α : Type}
    (m : StateT Base (OracleComp PrimBaseSpec) α) (hst : ShCrState S Base) :
    (liftShCrBasePrim m).run hst =
      (m.run hst.base >>= fun p => pure (p.1, { hst with base := p.2 })) := rfl

private theorem stateT_run_get {σ : Type} {m : Type → Type} [Monad m] (s : σ) :
    (StateT.get : StateT σ m σ).run s = pure (s, s) := rfl

private theorem stateT_run_set {σ : Type} {m : Type → Type} [Monad m] (s' s : σ) :
    (StateT.set s' : StateT σ m PUnit).run s = pure (PUnit.unit, s') := rfl

private theorem stateT_run_pure {σ α : Type} {m : Type → Type} [Monad m] (a : α) (s : σ) :
    (pure a : StateT σ m α).run s = pure (a, s) := rfl

private theorem stateT_run_lift {σ α : Type} {m : Type → Type} [Monad m] (x : m α) (s : σ) :
    (StateT.lift x : StateT σ m α).run s = (x >>= fun a => pure (a, s)) := rfl

private theorem stripProv_mark_comm {S : Setup} (sid : SessionId S) (isTest : Bool)
    (s : KeyIndInitiatorEntry S) :
    stripProv (if s.sid == sid then
        (if isTest then { s with tested := true } else { s with revealed := true }) else s) =
      (if (stripProv s).sid == sid then
        (if isTest then { stripProv s with tested := true } else { stripProv s with revealed := true })
       else stripProv s) := by
  change stripProv (if s.sid == sid then _ else _) = if s.sid == sid then _ else _
  cases (s.sid == sid) <;> cases isTest <;> rfl

private theorem EvalOk.seq_step {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {fuel : Nat} {s1 s2 : FStmt} {env : FEnv} {α β : Type}
    {comp1 : OracleComp (unifSpec + W) α} {post1 : α → FEnv → FCost → Prop}
    {comp2 : α → OracleComp (unifSpec + W) β} {post : β → FEnv → FCost → Prop}
    (h1 : EvalOk oracleSem p fuel s1 env comp1 post1)
    (h2 : ∀ a e1 c1, post1 a e1 c1 →
      EvalOk oracleSem p fuel s2 e1 (comp2 a) (fun b e2 c2 => post b e2 (c1 + c2))) :
    EvalOk oracleSem p fuel (.seq s1 s2) env (comp1 >>= comp2) post :=
  (h1.seq h2).conseq rfl (fun _ _ _ ⟨_, _, _, _, _, hp, hce⟩ => hce ▸ hp)

private theorem EvalOk.seq_call_pure {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {fuel dst fnId : Nat} {args : List FVar} {sRest : FStmt}
    {env e0 : FEnv} {c0 : FCost} {fn : FFunc}
    {α : Type} {comp : OracleComp (unifSpec + W) α} {post : α → FEnv → FCost → Prop}
    (hfn : p[fnId]? = some fn) (harity : args.length = fn.arity)
    (hB : evalFStmt oracleSem p fuel fn.body (mkCalleeEnv (args.map env)) = pure (some (e0, c0)))
    (hRest : EvalOk oracleSem p (fuel + 1) sRest (Function.update env dst (e0 0)) comp
      (fun a e c => post a e ({ steps := args.length + 2 } + c0 + c))) :
    EvalOk oracleSem p (fuel + 1) (.seq (.call dst fnId args) sRest) env comp post := by
  have h1 : EvalOk oracleSem p (fuel + 1) (.call dst fnId args) env (pure ())
      (fun _ e c => e = Function.update env dst (e0 0) ∧ c = { steps := args.length + 2 } + c0) :=
    EvalOk.call_pure hfn harity hB ⟨rfl, rfl⟩
  exact (h1.seq (fun _ _ _ ⟨he, _⟩ => he ▸ hRest)).conseq (pure_bind () _)
    (fun a e c ⟨_, _, _, c2, ⟨_, hc1⟩, hp, hce⟩ => by rw [hce, hc1]; exact hp)

private theorem evalPureBlock_mkRespNone (env : FEnv) (t1 t2 : FVar)
    (h01 : t1 ≠ 0) (h02 : t2 ≠ 0) (_h12 : t1 ≠ t2) (v0 : FVal) (hv0 : env 0 = v0) :
    ∃ env' c, evalPureBlock (mkRespNone 0 0 t1 t2) env = some (env', c) ∧
      env' 0 = .tuple [v0, keyIndRespToFVal .noneResp] ∧
      c.steps ≤ 10 ∧ c.bulk = 0 ∧ c.q = 0 ∧ c.heap ≤ 16 := by
  refine ⟨?env', ?c, ?hEv, ?_, ?_, ?_, ?_, ?_⟩
  case hEv =>
    simp [mkRespNone, seqList, evalPureBlock, FunVM.Syntax.evalPureAtom, Function.update,
      h01.symm, h02.symm, hv0]
    constructor <;> rfl
  · simp [Function.update, keyIndRespToFVal]
  · simp [fcost_add_steps]
  · simp [fcost_add_bulk]
  · simp [fcost_add_q]
  · simp [fcost_add_heap]

private theorem evalPureBlock_testGuard_seq (env : FEnv) (fs : List FVal)
    (b1 b2 b3 : Bool) (sRest : FStmt) (h3 : env 3 = .tagged 1 (.tuple fs))
    (hf8 : fs[8]? = some (.bool b1)) (hf11 : fs[11]? = some (.bool b2))
    (hf12 : fs[12]? = some (.bool b3)) :
    ∃ env' c,
      evalPurePrefix 8
        (FStmt.seq (.getPay 3 3) (FStmt.seq (.getField 7 3 8) (FStmt.seq (.getField 8 3 11)
          (FStmt.seq (.boolNot 8 8) (FStmt.seq (.ifTrue 7 (.mov 7 8) .skip)
          (FStmt.seq (.getField 8 3 12) (FStmt.seq (.boolNot 8 8)
          (FStmt.seq (.ifTrue 7 (.mov 7 8) .skip) sRest)))))))) env {} =
        some (sRest, env', c) ∧
      env' 3 = .tuple fs ∧
      env' 7 = .bool (b1 && !b2 && !b3) ∧
      (∀ v, v ≠ 3 → v ≠ 7 → v ≠ 8 → env' v = env v) ∧
      c.steps ≤ 20 ∧ c.bulk = 0 ∧ c.q = 0 ∧ c.heap ≤ 20 := by
  cases b1 <;> cases b2 <;> cases b3 <;>
  · simp [evalPurePrefix, evalPureBlock, FunVM.Syntax.evalPureAtom,
      h3, hf8, hf11, hf12, Function.update,
      fcost_add_steps, fcost_add_bulk, fcost_add_q, fcost_add_heap]
    intro v hv3 hv7 hv8; simp [hv3, hv7, hv8]

private theorem EvalOk.peel_testGuard {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {fuel : Nat} {env : FEnv} {fs : List FVal} {b1 b2 b3 : Bool} {sRest : FStmt}
    {α : Type} {comp : OracleComp (unifSpec + W) α} {post : α → FEnv → FCost → Prop}
    (h3 : env 3 = .tagged 1 (.tuple fs))
    (hf8 : fs[8]? = some (.bool b1)) (hf11 : fs[11]? = some (.bool b2))
    (hf12 : fs[12]? = some (.bool b3))
    (hRest : ∀ env' c, env' 3 = .tuple fs → env' 7 = .bool (b1 && !b2 && !b3) →
      (∀ v, v ≠ 3 → v ≠ 7 → v ≠ 8 → env' v = env v) →
      c.steps ≤ 20 → c.bulk = 0 → c.q = 0 → c.heap ≤ 20 →
      EvalOk oracleSem p fuel sRest env' comp (fun a e c2 => post a e (c + c2))) :
    EvalOk oracleSem p fuel
      (FStmt.seq (.getPay 3 3) (FStmt.seq (.getField 7 3 8) (FStmt.seq (.getField 8 3 11)
        (FStmt.seq (.boolNot 8 8) (FStmt.seq (.ifTrue 7 (.mov 7 8) .skip)
        (FStmt.seq (.getField 8 3 12) (FStmt.seq (.boolNot 8 8)
        (FStmt.seq (.ifTrue 7 (.mov 7 8) .skip) sRest)))))))) env comp post := by
  obtain ⟨env', c, hPre, h3', h7', hLow, hSt, hBk, hQ, hHp⟩ :=
    evalPureBlock_testGuard_seq env fs b1 b2 b3 sRest h3 hf8 hf11 hf12
  exact EvalOk.peel_prefix hPre (hRest env' c h3' h7' hLow hSt hBk hQ hHp)

private theorem EvalOk.of_pickDrKey {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {fuel : Nat} {S : Setup} (vs : ShcrVMState S) (fld : Nat)
    (newListVal : FVal) {fs : List FVal} (kReal kRand : DRKey)
    {env : FEnv} (h0 : env 0 = shcrVMStateToFVal vs) (h2 : env 2 = newListVal)
    (h3 : env 3 = .tuple fs) (hf9 : fs[9]? = some (drKeyToFVal kReal))
    (hf10 : fs[10]? = some (drKeyToFVal kRand)) (hFld : fld = 4 ∨ fld = 5)
    {α : Type} {a : α} {post : α → FEnv → FCost → Prop}
    (hp : ∀ env' c,
      env' 0 = .tuple [
        .tuple ((match shcrVMStateToFVal vs with | .tuple xs => xs | _ => []).set fld newListVal),
        keyIndRespToFVal (.drKeyResp (if vs.hst.base.secb then kReal else kRand))] →
      c.steps ≤ 15 → c.bulk ≤ 20 → c.q = 0 → c.heap ≤ 35 →
      post a env' c) :
    EvalOk oracleSem p fuel
      (seqList [.setField 0 0 fld 2, .getField 10 0 0,
        .ifTrue 10 (.getField 11 3 9) (.getField 11 3 10),
        .mkTag 11 8 11, .mkTuple 0 [0, 11]]) env (pure a) post := by
  have hBlk : ∃ env' c,
      evalPureBlock
        (seqList [.setField 0 0 fld 2, .getField 10 0 0,
          .ifTrue 10 (.getField 11 3 9) (.getField 11 3 10),
          .mkTag 11 8 11, .mkTuple 0 [0, 11]]) env = some (env', c) ∧
      env' 0 = .tuple [
        .tuple ((match shcrVMStateToFVal vs with | .tuple xs => xs | _ => []).set fld newListVal),
        keyIndRespToFVal (.drKeyResp (if vs.hst.base.secb then kReal else kRand))] ∧
      c.steps ≤ 15 ∧ c.bulk ≤ 20 ∧ c.q = 0 ∧ c.heap ≤ 35 := by
    rcases hFld with rfl | rfl <;> cases hSec : vs.hst.base.secb <;>
      simp [seqList, evalPureBlock, FunVM.Syntax.evalPureAtom, Function.update,
        h0, h2, h3, shcrVMStateToFVal, keyIndRespToFVal, hSec, hf9, hf10,
        fcost_add_steps, fcost_add_bulk, fcost_add_q, fcost_add_heap]
  obtain ⟨env', c, hEv, hRet, hSt, hBk, hQ, hHp⟩ := hBlk
  exact EvalOk.of_evalPureBlock hEv (hp env' c hRet hSt hBk hQ hHp)

/-! ## 1. `handleTestSessFn` (fn 62) -/

/-- Pure `OracleComp` specification for `handleTestSessFn` (fn 62). -/
@[expose] def handleTestSessSpec {ι : Type} {W : OracleSpec ι} {S : Setup}
    (vs : ShcrVMState S) (sid : SessionId S) :
    OracleComp (unifSpec + W) (KeyIndResponse × KeyIndShCrState S) :=
  match vs.hst.base.sessions.find? (fun e => e.sid == sid) with
  | some e =>
    if e.fresh && !e.tested && !e.revealed then
      let sessions' := vs.hst.base.sessions.map fun s =>
        if s.sid == sid then { s with tested := true } else s
      pure (.drKeyResp (if vs.hst.base.secb then e.drKeyReal else e.drKeyRand),
        { vs.hst with base := { vs.hst.base with sessions := sessions' } })
    else
      pure (.noneResp, vs.hst)
  | none =>
    match vs.hst.base.respSessions.find? (fun r => r.sid == sid) with
    | some r =>
      if r.senderHonest && !r.tested && !r.revealed then
        let resp' := vs.hst.base.respSessions.map fun x =>
          if x.sid == sid then { x with tested := true } else x
        pure (.drKeyResp (if vs.hst.base.secb then r.drKeyReal else r.drKeyRand),
          { vs.hst with base := { vs.hst.base with respSessions := resp' } })
      else
        pure (.noneResp, vs.hst)
    | none => pure (.noneResp, vs.hst)

theorem eval_handleTestSessFn {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} (hSid : p[idSidEq]? = some sidEqFn) (hRev : p[idRevList]? = some revListFn)
    (hFS : p[idFindSessBySid]? = some findSessBySidFn)
    (hMMS : p[idMapMarkSess]? = some mapMarkSessFn)
    {S : Setup} {mOn mOff fuel : Nat} (hFuel : mOn + 2 ≤ fuel)
    (vs : ShcrVMState S) (hSt : ShcrVMStructInv S mOn mOff vs) (sid : SessionId S) :
    EvalOk oracleSem p fuel handleTestSessFn.body
      (mkCalleeEnv [shcrVMStateToFVal vs, sessionIdToFVal sid])
      (handleTestSessSpec (W := W) vs sid)
      (fun res e' c =>
        let vs' : ShcrVMState S := { vs with hst := res.2 }
        e' 0 = .tuple [shcrVMStateToFVal vs', keyIndRespToFVal res.1] ∧
        ShcrVMStructInv S (mOn + 1) mOff vs' ∧
        (PausedFresh vs → PausedFresh vs') ∧
        vs'.hst.base.usedRecvOPK = vs.hst.base.usedRecvOPK ∧
        vs'.hst.base.usedRecvNoOPK = vs.hst.base.usedRecvNoOPK ∧
        c.q = 0 ∧
        (∀ {maxB : Nat}, ShcrVMInv S mOn mOff maxB vs →
          ShcrVMInv S (mOn + 1) mOff maxB vs' ∧
          c.steps ≤ 140 * mOn + 120 ∧
          c.bulk ≤ 13 * mOn + 64 ∧
          c.heap ≤ 130 * mOn + 120)) := by
  cases fuel with
  | zero => exact absurd hFuel (Nat.not_succ_le_zero _)
  | succ f =>
    have hf : mOn + 1 ≤ f := Nat.le_of_succ_le_succ hFuel
    have hfSess : vs.hst.base.sessions.length + 1 ≤ f := Nat.le_trans (Nat.succ_le_succ hSt.sessLen) hf
    have hfResp : vs.hst.base.respSessions.length + 1 ≤ f := Nat.le_trans (Nat.succ_le_succ hSt.respLen) hf
    obtain ⟨eFI, cFI, hEvalFI, hRetFI, hStFI, hBkFI, hQFI, hHpFI⟩ :=
      eval_findInitSessFn (oracleSem := oracleSem) hSid vs.hst.base.sessions sid hfSess
    dsimp only [handleTestSessFn, seqList]
    refine EvalOk.peel_prefix (n := 1) rfl ?_
    refine EvalOk.seq_call_pure hFS rfl (by simpa [mkCalleeEnv, Function.update] using hEvalFI) ?_
    rw [hRetFI]
    cases hFindI : vs.hst.base.sessions.find? (fun e => e.sid == sid) with
    | some e =>
      dsimp only [handleTestSessSpec]; rw [hFindI]
      refine EvalOk.peel_prefix (n := 3) rfl ?_
      refine EvalOk.ifTrue_true (by simp [Function.update, Syntax.FBinOp.eval]) ?_
      refine EvalOk.peel_testGuard (b1 := e.fresh) (b2 := e.tested) (b3 := e.revealed)
        (by simp [Function.update, optToFVal, initSessToFVal]; rfl) rfl rfl rfl
        (fun eG cG hG3 hG7 hGLow hStG hBkG hQG hHpG => ?_)
      have hG0 : eG 0 = shcrVMStateToFVal vs := by
        rw [hGLow 0 (by decide) (by decide) (by decide)]; simp [Function.update, mkCalleeEnv]
      have hG1 : eG 1 = sessionIdToFVal sid := by
        rw [hGLow 1 (by decide) (by decide) (by decide)]; simp [Function.update, mkCalleeEnv]
      have hG2 : eG 2 = .list (vs.hst.base.sessions.map initSessToFVal) := by
        rw [hGLow 2 (by decide) (by decide) (by decide)]; simp [Function.update]
      cases hOk : (e.fresh && !e.tested && !e.revealed) with
      | false =>
        simp only [hOk, Bool.false_eq_true, ↓reduceIte]
        refine EvalOk.ifTrue_false (by rw [hG7, hOk]) ?_
        obtain ⟨envN, cN, hBlkN, hRetN, hStN, hBkN, hQN, hHpN⟩ :=
          evalPureBlock_mkRespNone eG 12 13 (by decide) (by decide) (by decide)
            (shcrVMStateToFVal vs) hG0
        refine EvalOk.of_evalPureBlock hBlkN ?_
        refine ⟨hRetN, hSt.mono (Nat.le_succ _) (le_refl _), id, rfl, rfl,
          by simp only [fcost_add_q, hQFI, hQG, hQN, Nat.zero_add], fun hInv => ?_⟩
        simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, List.length_nil,
          hBkFI, hBkG, hBkN, Nat.zero_add]
        exact ⟨hInv.mono (Nat.le_succ _) (le_refl _),
          nat_lin_mono (nat_add_k_l (nat_add_le_k_r (nat_add_k_l hStFI)
            (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add hStG (Nat.add_le_add_left hStN 1)) 1) _)))
            hSt.sessLen (rfl) (rfl),
          Nat.zero_le _,
          nat_lin_mono (nat_add_le_k_r hHpFI (Nat.add_le_add_left (Nat.add_le_add hHpG hHpN) _))
            hSt.sessLen (rfl) (rfl)⟩
      | true =>
        simp only [hOk, ↓reduceIte]
        refine EvalOk.ifTrue_true (by rw [hG7, hOk]) ?_
        obtain ⟨eMM, cMM, hEvalMM, hRetMM, hStMM, hBkMM, hQMM, hHpMM⟩ :=
          eval_mapMarkInitSessFn (oracleSem := oracleSem) hSid hRev vs.hst.base.sessions sid true hfSess
        refine EvalOk.peel_prefix (n := 1) rfl ?_
        refine EvalOk.seq_call_pure hMMS rfl
          (by simpa [mkCalleeEnv, Function.update, hG1, hG2] using hEvalMM) ?_
        rw [hRetMM]
        let sessions' := vs.hst.base.sessions.map fun s =>
          if s.sid == sid then { s with tested := true } else s
        have hRetMM' : (vs.hst.base.sessions.map fun s =>
            if s.sid == sid then if true = true then { s with tested := true }
              else { s with revealed := true } else s) = sessions' := rfl
        refine EvalOk.of_pickDrKey vs 4 (.list (sessions'.map initSessToFVal)) e.drKeyReal e.drKeyRand
          (by simp [Function.update, hG0]) (by simp [Function.update, sessions'])
          (by simp [Function.update, hG3]; rfl) rfl rfl (Or.inl rfl)
          (fun envK cK hRetK hStK hBkK hQK hHpK => ?_)
        let vs' : ShcrVMState S :=
          { vs with hst := { vs.hst with base := { vs.hst.base with sessions := sessions' } } }
        have hRet0 : envK 0 =
            .tuple [shcrVMStateToFVal vs',
              keyIndRespToFVal (.drKeyResp (if vs.hst.base.secb then e.drKeyReal else e.drKeyRand))] := by
          rw [hRetK]; simp [vs', shcrVMStateToFVal]
        have hSids : sessions'.map (·.sid) = vs.hst.base.sessions.map (·.sid) := by
          simp only [sessions', List.map_map]
          congr 1; funext s; dsimp only [Function.comp_apply]; split_ifs <;> rfl
        let hSt1 := hSt.mono (Nat.le_succ _) (le_refl _)
        have hSt' : ShcrVMStructInv S (mOn + 1) mOff vs' :=
          { hSt1 with
            sessKeys := ⟨by rw [hSids]; exact hSt.sessKeys.1, fun s hs => by
              rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩
              split_ifs <;> exact hSt.sessKeys.2 s0 hs0⟩
            sessLen := by simp only [vs', sessions', List.length_map]; exact Nat.le_trans hSt.sessLen (Nat.le_succ _) }
        have hPF : PausedFresh vs → PausedFresh vs' := by
          intro hpf pv hpv
          obtain ⟨hKind, hFr⟩ := hpf pv hpv
          refine ⟨hKind, fun s hs => ?_⟩
          rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩
          split_ifs <;> exact hFr s0 hs0
        refine ⟨hRet0, hSt', hPF, rfl, rfl,
          by simp only [fcost_add_q, hQFI, hQG, hQMM, hQK, Nat.zero_add], fun {maxB} hInv => ?_⟩
        let hInv1 := hInv.mono (Nat.le_succ _) (le_refl _)
        have hInv' : ShcrVMInv S (mOn + 1) mOff maxB vs' :=
          { hInv1 with
            sessKeys := hSt'.sessKeys
            sessLen := hSt'.sessLen
            sessBytes := fun s hs => by
              rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩
              split_ifs <;> exact hInv.sessBytes s0 hs0 }
        simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, List.length_nil,
          hBkFI, hBkG, Nat.zero_add]
        exact ⟨hInv',
          nat_lin_mono (nat_add_k_l (nat_lin1_add (nat_add_k_l hStFI)
            (nat_add_k_l (nat_add_k_l (nat_add_le_k_l hStG (nat_add_k_l (nat_add_k_l (nat_add_le_k_r (nat_add_k_l hStMM) hStK))))))))
            hSt.sessLen (rfl) (rfl),
          nat_lin_mono (nat_add_le_k_r (show cMM.bulk ≤ 13 * vs.hst.base.sessions.length + 0 from hBkMM) hBkK)
            hSt.sessLen (rfl) (rfl),
          nat_lin_mono (nat_lin1_add hHpFI (nat_add_k_l (nat_add_le_k_l hHpG (nat_add_k_l (nat_add_le_k_r hHpMM hHpK)))))
            hSt.sessLen (rfl) (rfl)⟩
    | none =>
      dsimp only [handleTestSessSpec]; rw [hFindI]
      refine EvalOk.peel_prefix (n := 3) rfl ?_
      refine EvalOk.ifTrue_false (by simp [Function.update, Syntax.FBinOp.eval]) ?_
      obtain ⟨eFR, cFR, hEvalFR, hRetFR, hStFR, hBkFR, hQFR, hHpFR⟩ :=
        eval_findRespSessFn (oracleSem := oracleSem) hSid vs.hst.base.respSessions sid hfResp
      refine EvalOk.peel_prefix (n := 1) rfl ?_
      refine EvalOk.seq_call_pure hFS rfl (by simpa [mkCalleeEnv, Function.update] using hEvalFR) ?_
      rw [hRetFR]
      cases hFindR : vs.hst.base.respSessions.find? (fun r => r.sid == sid) with
      | none =>
        refine EvalOk.peel_prefix (n := 2) rfl ?_
        refine EvalOk.ifTrue_false (by simp [Function.update, Syntax.FBinOp.eval]) ?_
        refine EvalOk.of_evalPureBlock rfl ?_
        refine ⟨by simp [Function.update, mkCalleeEnv, keyIndRespToFVal],
          hSt.mono (Nat.le_succ _) (le_refl _), id, rfl, rfl,
          by simp only [fcost_add_q, hQFI, hQFR, Nat.zero_add], fun hInv => ?_⟩
        simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, List.length_nil,
          hBkFI, hBkFR, Nat.zero_add]
        have hFI_s := nat_lin_mono (a' := 40) (b' := 10) hStFI hSt.sessLen (rfl) (rfl)
        have hFR_s := nat_lin_mono (a' := 40) (b' := 10) hStFR hSt.respLen (rfl) (rfl)
        have hFI_h := nat_lin_mono (a' := 32) (b' := 12) hHpFI hSt.sessLen (rfl) (rfl)
        have hFR_h := nat_lin_mono (a' := 32) (b' := 12) hHpFR hSt.respLen (rfl) (rfl)
        exact ⟨hInv.mono (Nat.le_succ _) (le_refl _),
          nat_lin_mono (nat_add_k_l (nat_lin1_add (nat_add_k_l hFI_s)
            (nat_add_k_l (nat_add_k_l (nat_add_k_l (nat_add_k_r (nat_add_k_l hFR_s))))))) (Nat.le_refl _) (rfl) (rfl),
          Nat.zero_le _,
          nat_lin_mono (nat_lin1_add hFI_h (nat_add_k_l (nat_add_k_r hFR_h))) (Nat.le_refl _) (rfl) (rfl)⟩
      | some r =>
        refine EvalOk.peel_prefix (n := 2) rfl ?_
        refine EvalOk.ifTrue_true (by simp [Function.update, Syntax.FBinOp.eval]) ?_
        refine EvalOk.peel_testGuard (b1 := r.senderHonest) (b2 := r.tested) (b3 := r.revealed)
          (by simp [Function.update, optToFVal, respSessToFVal]; rfl) rfl rfl rfl
          (fun eG cG hG3 hG7 hGLow hStG hBkG hQG hHpG => ?_)
        have hG0 : eG 0 = shcrVMStateToFVal vs := by
          rw [hGLow 0 (by decide) (by decide) (by decide)]; simp [Function.update, mkCalleeEnv]
        have hG1 : eG 1 = sessionIdToFVal sid := by
          rw [hGLow 1 (by decide) (by decide) (by decide)]; simp [Function.update, mkCalleeEnv]
        have hG2 : eG 2 = .list (vs.hst.base.respSessions.map respSessToFVal) := by
          rw [hGLow 2 (by decide) (by decide) (by decide)]; simp [Function.update]
        cases hOk : (r.senderHonest && !r.tested && !r.revealed) with
        | false =>
          simp only [hOk, Bool.false_eq_true, ↓reduceIte]
          refine EvalOk.ifTrue_false (by rw [hG7, hOk]) ?_
          obtain ⟨envN, cN, hBlkN, hRetN, hStN, hBkN, hQN, hHpN⟩ :=
            evalPureBlock_mkRespNone eG 12 13 (by decide) (by decide) (by decide)
              (shcrVMStateToFVal vs) hG0
          refine EvalOk.of_evalPureBlock hBlkN ?_
          refine ⟨hRetN, hSt.mono (Nat.le_succ _) (le_refl _), id, rfl, rfl,
            by simp only [fcost_add_q, hQFI, hQFR, hQG, hQN, Nat.zero_add], fun hInv => ?_⟩
          simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, List.length_nil,
            hBkFI, hBkFR, hBkG, hBkN, Nat.zero_add]
          have hFI_s := nat_lin_mono (a' := 40) (b' := 10) hStFI hSt.sessLen (rfl) (rfl)
          have hFR_s := nat_lin_mono (a' := 40) (b' := 10) hStFR hSt.respLen (rfl) (rfl)
          have hFI_h := nat_lin_mono (a' := 32) (b' := 12) hHpFI hSt.sessLen (rfl) (rfl)
          have hFR_h := nat_lin_mono (a' := 32) (b' := 12) hHpFR hSt.respLen (rfl) (rfl)
          exact ⟨hInv.mono (Nat.le_succ _) (le_refl _),
            nat_lin_mono (nat_add_k_l (nat_lin1_add (nat_add_k_l hFI_s) (nat_add_k_l (nat_add_k_l (nat_add_k_l
              (nat_add_le_k_r (nat_add_k_l hFR_s) (Nat.add_le_add_left (Nat.add_le_add_left
                (Nat.add_le_add hStG (Nat.add_le_add_left hStN 1)) 1) _)))))))
              (Nat.le_refl _) (rfl) (rfl),
            Nat.zero_le _,
            nat_lin_mono (nat_lin1_add hFI_h (nat_add_k_l (nat_add_le_k_r hFR_h
              (Nat.add_le_add_left (Nat.add_le_add hHpG hHpN) _))))
              (Nat.le_refl _) (rfl) (rfl)⟩
        | true =>
          simp only [hOk, ↓reduceIte]
          refine EvalOk.ifTrue_true (by rw [hG7, hOk]) ?_
          obtain ⟨eMM, cMM, hEvalMM, hRetMM, hStMM, hBkMM, hQMM, hHpMM⟩ :=
            eval_mapMarkRespSessFn (oracleSem := oracleSem) hSid hRev vs.hst.base.respSessions sid true hfResp
          refine EvalOk.peel_prefix (n := 1) rfl ?_
          refine EvalOk.seq_call_pure hMMS rfl
            (by simpa [mkCalleeEnv, Function.update, hG1, hG2] using hEvalMM) ?_
          rw [hRetMM]
          let resp' := vs.hst.base.respSessions.map fun x =>
            if x.sid == sid then { x with tested := true } else x
          have hRetMM' : (vs.hst.base.respSessions.map fun x =>
              if x.sid == sid then if true = true then { x with tested := true }
                else { x with revealed := true } else x) = resp' := rfl
          refine EvalOk.of_pickDrKey vs 5 (.list (resp'.map respSessToFVal)) r.drKeyReal r.drKeyRand
            (by simp [Function.update, hG0]) (by simp [Function.update, resp'])
            (by simp [Function.update, hG3]; rfl) rfl rfl (Or.inr rfl)
            (fun envK cK hRetK hStK hBkK hQK hHpK => ?_)
          let vs' : ShcrVMState S :=
            { vs with hst := { vs.hst with base := { vs.hst.base with respSessions := resp' } } }
          have hRet0 : envK 0 =
              .tuple [shcrVMStateToFVal vs',
                keyIndRespToFVal (.drKeyResp (if vs.hst.base.secb then r.drKeyReal else r.drKeyRand))] := by
            rw [hRetK]; simp [vs', shcrVMStateToFVal]
          have hSids : resp'.map (·.sid) = vs.hst.base.respSessions.map (·.sid) := by
            simp only [resp', List.map_map]
            congr 1; funext x; dsimp only [Function.comp_apply]; split_ifs <;> rfl
          let hSt1 := hSt.mono (Nat.le_succ _) (le_refl _)
          have hSt' : ShcrVMStructInv S (mOn + 1) mOff vs' :=
            { hSt1 with
              respKeys := ⟨by rw [hSids]; exact hSt.respKeys.1, fun x hx => by
                rcases List.mem_map.mp hx with ⟨x0, hx0, rfl⟩
                split_ifs <;> exact hSt.respKeys.2 x0 hx0⟩
              respLen := by simp only [vs', resp', List.length_map]; exact Nat.le_trans hSt.respLen (Nat.le_succ _) }
          refine ⟨hRet0, hSt', id, rfl, rfl,
            by simp only [fcost_add_q, hQFI, hQFR, hQG, hQMM, hQK, Nat.zero_add], fun {maxB} hInv => ?_⟩
          let hInv1 := hInv.mono (Nat.le_succ _) (le_refl _)
          have hInv' : ShcrVMInv S (mOn + 1) mOff maxB vs' :=
            { hInv1 with
              respKeys := hSt'.respKeys
              respLen := hSt'.respLen
              respBytes := fun x hx => by
                rcases List.mem_map.mp hx with ⟨x0, hx0, rfl⟩
                split_ifs <;> exact hInv.respBytes x0 hx0 }
          simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, List.length_nil,
            hBkFI, hBkFR, hBkG, Nat.zero_add]
          have hFI_s := nat_lin_mono (a' := 40) (b' := 10) hStFI hSt.sessLen (rfl) (rfl)
          have hFR_s := nat_lin_mono (a' := 40) (b' := 10) hStFR hSt.respLen (rfl) (rfl)
          have hMM_s := nat_lin_mono (a' := 54) (b' := 20) hStMM hSt.respLen (rfl) (rfl)
          have hFI_h := nat_lin_mono (a' := 32) (b' := 12) hHpFI hSt.sessLen (rfl) (rfl)
          have hFR_h := nat_lin_mono (a' := 32) (b' := 12) hHpFR hSt.respLen (rfl) (rfl)
          have hMM_h := nat_lin_mono (a' := 62) (b' := 16) hHpMM hSt.respLen (rfl) (rfl)
          exact ⟨hInv',
            nat_lin_mono (nat_add_k_l (nat_lin1_add (nat_add_k_l hFI_s) (nat_add_k_l (nat_add_k_l (nat_add_k_l
              (nat_lin1_add (nat_add_k_l hFR_s) (nat_add_k_l (nat_add_k_l (nat_add_le_k_l hStG
                (nat_add_k_l (nat_add_k_l (nat_add_le_k_r (nat_add_k_l hMM_s) hStK))))))))))))
              (Nat.le_refl _) (rfl) (rfl),
            nat_lin_mono (nat_add_le_k_r (show cMM.bulk ≤ 13 * vs.hst.base.respSessions.length + 0 from hBkMM) hBkK)
              hSt.respLen (rfl) (rfl),
            nat_lin_mono (nat_lin1_add hFI_h (nat_add_k_l (nat_lin1_add hFR_h
              (nat_add_k_l (nat_add_le_k_l hHpG (nat_add_k_l (nat_add_le_k_r hMM_h hHpK)))))))
              (Nat.le_refl _) (rfl) (rfl)⟩

theorem evalDistEq_handleTestSessSpec {S : Setup} (P : Primitives)
    (vs : ShcrVMState S) (hst : KeyIndShCrState S) (hEq : vs.hst = stripProvHst hst)
    (sid : SessionId S) :
    EvalDistEq
      (simulateQ (primBaseImpl P) (handleTestSessSpec (W := primSpec) vs sid))
      (Prod.map id stripProvHst <$>
        simulateQ (primBaseImpl P) ((pqxdhKeyIndShCrActivePrimImpl1Key true S (.testSession sid)).run hst)) := by
  have hFindI : vs.hst.base.sessions.find? (fun e => e.sid == sid) =
      (hst.base.sessions.find? (fun e => e.sid == sid)).map stripProv := by
    rw [hEq]; simp only [stripProvHst, List.find?_map]; congr 1
  have hRespEq : vs.hst.base.respSessions = hst.base.respSessions := by rw [hEq]; rfl
  have hSecbEq : vs.hst.base.secb = hst.base.secb := by rw [hEq]; rfl
  simp only [handleTestSessSpec, pqxdhKeyIndShCrActivePrimImpl1Key, pqxdhKeyIndShCrPrimImpl,
    liftShCrBasePrim_run, pqxdhKeyIndImplPrim, StateT.run_bind, stateT_run_get, get, getThe,
    MonadStateOf.get, set, MonadStateOf.set, pure_bind, hFindI, hRespEq, hSecbEq]
  cases hFI : hst.base.sessions.find? (fun e => e.sid == sid) with
  | some e =>
    have hTestVal : isKeyIndSessionTestable hst.base sid = (e.fresh && !e.tested && !e.revealed) := by
      simp [isKeyIndSessionTestable, hFI]
    rw [hTestVal]
    cases hOk : (e.fresh && !e.tested && !e.revealed) with
    | false => simp [stripProv, hOk, hEq]
    | true =>
      have hMapComm : (vs.hst.base.sessions.map fun s => if s.sid == sid then { s with tested := true } else s) =
          (hst.base.sessions.map fun s => if s.sid == sid then { s with tested := true } else s).map stripProv := by
        rw [hEq]; simp only [stripProvHst, List.map_map]
        congr 1; funext s; dsimp only [Function.comp_apply]
        simpa using (stripProv_mark_comm sid true s).symm
      rw [hMapComm]
      simp [StateT.run_map, stateT_run_set, 
        stripProv, hOk, hEq, stripProvHst]
  | none =>
    cases hFR : hst.base.respSessions.find? (fun r => r.sid == sid) with
    | none =>
      have hTestVal : isKeyIndSessionTestable hst.base sid = false := by
        simp [isKeyIndSessionTestable, hFI, hFR]
      simp [hTestVal, hEq]
    | some r =>
      have hTestVal : isKeyIndSessionTestable hst.base sid = (r.senderHonest && !r.tested && !r.revealed) := by
        simp [isKeyIndSessionTestable, hFI, hFR]
      rw [hTestVal]
      cases hOk : (r.senderHonest && !r.tested && !r.revealed) with
      | false => simp [hOk, hEq]
      | true =>
        simp [StateT.run_map, stateT_run_set, 
          hOk, hEq, stripProvHst]

/-! ## 2. `handleRevealSessFn` (fn 63) -/

/-- Pure `OracleComp` specification for `handleRevealSessFn` (fn 63). -/
@[expose] def handleRevealSessSpec {ι : Type} {W : OracleSpec ι} {S : Setup}
    (vs : ShcrVMState S) (sid : SessionId S) :
    OracleComp (unifSpec + W) (KeyIndResponse × KeyIndShCrState S) :=
  match vs.hst.base.sessions.find? (fun e => e.sid == sid) with
  | some e =>
    if e.tested then pure (.noneResp, vs.hst)
    else
      let sessions' := vs.hst.base.sessions.map fun s =>
        if s.sid == sid then { s with revealed := true } else s
      pure (.drKeyResp e.drKeyReal,
        { vs.hst with base := { vs.hst.base with sessions := sessions' } })
  | none =>
    match vs.hst.base.respSessions.find? (fun r => r.sid == sid) with
    | some r =>
      if r.tested then pure (.noneResp, vs.hst)
      else
        let resp' := vs.hst.base.respSessions.map fun x =>
          if x.sid == sid then { x with revealed := true } else x
        pure (.drKeyResp r.drKeyReal,
          { vs.hst with base := { vs.hst.base with respSessions := resp' } })
    | none => pure (.noneResp, vs.hst)

theorem eval_handleRevealSessFn {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} (hSid : p[idSidEq]? = some sidEqFn) (hRev : p[idRevList]? = some revListFn)
    (hFS : p[idFindSessBySid]? = some findSessBySidFn)
    (hMMS : p[idMapMarkSess]? = some mapMarkSessFn)
    {S : Setup} {mOn mOff fuel : Nat} (hFuel : mOn + 2 ≤ fuel)
    (vs : ShcrVMState S) (hSt : ShcrVMStructInv S mOn mOff vs) (sid : SessionId S) :
    EvalOk oracleSem p fuel handleRevealSessFn.body
      (mkCalleeEnv [shcrVMStateToFVal vs, sessionIdToFVal sid])
      (handleRevealSessSpec (W := W) vs sid)
      (fun res e' c =>
        let vs' : ShcrVMState S := { vs with hst := res.2 }
        e' 0 = .tuple [shcrVMStateToFVal vs', keyIndRespToFVal res.1] ∧
        ShcrVMStructInv S (mOn + 1) mOff vs' ∧
        (PausedFresh vs → PausedFresh vs') ∧
        vs'.hst.base.usedRecvOPK = vs.hst.base.usedRecvOPK ∧
        vs'.hst.base.usedRecvNoOPK = vs.hst.base.usedRecvNoOPK ∧
        c.q = 0 ∧
        (∀ {maxB : Nat}, ShcrVMInv S mOn mOff maxB vs →
          ShcrVMInv S (mOn + 1) mOff maxB vs' ∧
          c.steps ≤ 140 * mOn + 120 ∧
          c.bulk ≤ 13 * mOn + 64 ∧
          c.heap ≤ 130 * mOn + 120)) := by
  cases fuel with
  | zero => exact absurd hFuel (Nat.not_succ_le_zero _)
  | succ f =>
    have hf : mOn + 1 ≤ f := Nat.le_of_succ_le_succ hFuel
    have hfSess : vs.hst.base.sessions.length + 1 ≤ f := Nat.le_trans (Nat.succ_le_succ hSt.sessLen) hf
    have hfResp : vs.hst.base.respSessions.length + 1 ≤ f := Nat.le_trans (Nat.succ_le_succ hSt.respLen) hf
    obtain ⟨eFI, cFI, hEvalFI, hRetFI, hStFI, hBkFI, hQFI, hHpFI⟩ :=
      eval_findInitSessFn (oracleSem := oracleSem) hSid vs.hst.base.sessions sid hfSess
    dsimp only [handleRevealSessFn, seqList]
    refine EvalOk.peel_prefix (n := 1) rfl ?_
    refine EvalOk.seq_call_pure hFS rfl (by simpa [mkCalleeEnv, Function.update] using hEvalFI) ?_
    rw [hRetFI]
    cases hFindI : vs.hst.base.sessions.find? (fun e => e.sid == sid) with
    | some e =>
      dsimp only [handleRevealSessSpec]; rw [hFindI]
      refine EvalOk.peel_prefix (n := 3) rfl ?_
      refine EvalOk.ifTrue_true (by simp [Function.update, Syntax.FBinOp.eval]) ?_
      refine EvalOk.peel_prefix (n := 2) rfl ?_
      cases hT : e.tested with
      | true =>
        simp only [hT, ↓reduceIte]
        refine EvalOk.ifTrue_true (by simp [Function.update]) ?_
        refine EvalOk.of_evalPureBlock rfl ?_
        refine ⟨by simp [Function.update, mkCalleeEnv, keyIndRespToFVal],
          hSt.mono (Nat.le_succ _) (le_refl _), id, rfl, rfl,
          by simp only [fcost_add_q, hQFI, Nat.zero_add], fun hInv => ?_⟩
        simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, List.length_nil,
          hBkFI, Nat.zero_add]
        exact ⟨hInv.mono (Nat.le_succ _) (le_refl _),
          nat_lin_mono (nat_add_k_l (nat_add_k_r (nat_add_k_l hStFI))) hSt.sessLen (rfl) (rfl),
          Nat.zero_le _,
          nat_lin_mono (nat_add_k_r hHpFI) hSt.sessLen (rfl) (rfl)⟩
      | false =>
        simp only [hT, Bool.false_eq_true, ↓reduceIte]
        refine EvalOk.ifTrue_false (by simp [Function.update]) ?_
        obtain ⟨eMM, cMM, hEvalMM, hRetMM, hStMM, hBkMM, hQMM, hHpMM⟩ :=
          eval_mapMarkInitSessFn (oracleSem := oracleSem) hSid hRev vs.hst.base.sessions sid false hfSess
        refine EvalOk.peel_prefix (n := 1) rfl ?_
        refine EvalOk.seq_call_pure hMMS rfl (by simpa [mkCalleeEnv, Function.update] using hEvalMM) ?_
        rw [hRetMM]
        refine EvalOk.of_evalPureBlock rfl ?_
        let sessions' := vs.hst.base.sessions.map fun s =>
          if s.sid == sid then { s with revealed := true } else s
        let vs' : ShcrVMState S :=
          { vs with hst := { vs.hst with base := { vs.hst.base with sessions := sessions' } } }
        have hSids : sessions'.map (·.sid) = vs.hst.base.sessions.map (·.sid) := by
          simp only [sessions', List.map_map]
          congr 1; funext s; dsimp only [Function.comp_apply]; split_ifs <;> rfl
        let hSt1 := hSt.mono (Nat.le_succ _) (le_refl _)
        have hSt' : ShcrVMStructInv S (mOn + 1) mOff vs' :=
          { hSt1 with
            sessKeys := ⟨by rw [hSids]; exact hSt.sessKeys.1, fun s hs => by
              rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩
              split_ifs <;> exact hSt.sessKeys.2 s0 hs0⟩
            sessLen := by simp only [vs', sessions', List.length_map]; exact Nat.le_trans hSt.sessLen (Nat.le_succ _) }
        have hPF : PausedFresh vs → PausedFresh vs' := by
          intro hpf pv hpv
          obtain ⟨hKind, hFr⟩ := hpf pv hpv
          refine ⟨hKind, fun s hs => ?_⟩
          rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩
          split_ifs <;> exact hFr s0 hs0
        refine ⟨by simp [Function.update, shcrVMStateToFVal,
            keyIndRespToFVal], hSt', hPF, rfl, rfl,
          by simp only [fcost_add_q, hQFI, hQMM, Nat.zero_add], fun {maxB} hInv => ?_⟩
        let hInv1 := hInv.mono (Nat.le_succ _) (le_refl _)
        have hInv' : ShcrVMInv S (mOn + 1) mOff maxB vs' :=
          { hInv1 with
            sessKeys := hSt'.sessKeys
            sessLen := hSt'.sessLen
            sessBytes := fun s hs => by
              rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩
              split_ifs <;> exact hInv.sessBytes s0 hs0 }
        simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, List.length_nil,
          hBkFI, Nat.zero_add]
        exact ⟨hInv',
          nat_lin_mono (nat_add_k_l (nat_lin1_add (nat_add_k_l hStFI)
            (nat_add_k_l (nat_add_k_l (nat_add_k_l (nat_add_k_l (nat_add_k_l (nat_add_k_r (nat_add_k_l hStMM)))))))))
            hSt.sessLen (rfl) (rfl),
          nat_lin_mono (nat_add_k_r (show cMM.bulk ≤ 13 * vs.hst.base.sessions.length + 0 from hBkMM))
            hSt.sessLen (rfl) (rfl),
          nat_lin_mono (nat_lin1_add hHpFI (nat_add_k_l (nat_add_k_l (nat_add_k_r hHpMM))))
            hSt.sessLen (rfl) (rfl)⟩
    | none =>
      dsimp only [handleRevealSessSpec]; rw [hFindI]
      refine EvalOk.peel_prefix (n := 3) rfl ?_
      refine EvalOk.ifTrue_false (by simp [Function.update, Syntax.FBinOp.eval]) ?_
      obtain ⟨eFR, cFR, hEvalFR, hRetFR, hStFR, hBkFR, hQFR, hHpFR⟩ :=
        eval_findRespSessFn (oracleSem := oracleSem) hSid vs.hst.base.respSessions sid hfResp
      refine EvalOk.peel_prefix (n := 1) rfl ?_
      refine EvalOk.seq_call_pure hFS rfl (by simpa [mkCalleeEnv, Function.update] using hEvalFR) ?_
      rw [hRetFR]
      cases hFindR : vs.hst.base.respSessions.find? (fun r => r.sid == sid) with
      | none =>
        refine EvalOk.peel_prefix (n := 2) rfl ?_
        refine EvalOk.ifTrue_false (by simp [Function.update, Syntax.FBinOp.eval]) ?_
        refine EvalOk.of_evalPureBlock rfl ?_
        refine ⟨by simp [Function.update, mkCalleeEnv, keyIndRespToFVal],
          hSt.mono (Nat.le_succ _) (le_refl _), id, rfl, rfl,
          by simp only [fcost_add_q, hQFI, hQFR, Nat.zero_add], fun hInv => ?_⟩
        simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, List.length_nil,
          hBkFI, hBkFR, Nat.zero_add]
        have hFI_s := nat_lin_mono (a' := 40) (b' := 10) hStFI hSt.sessLen (rfl) (rfl)
        have hFR_s := nat_lin_mono (a' := 40) (b' := 10) hStFR hSt.respLen (rfl) (rfl)
        have hFI_h := nat_lin_mono (a' := 32) (b' := 12) hHpFI hSt.sessLen (rfl) (rfl)
        have hFR_h := nat_lin_mono (a' := 32) (b' := 12) hHpFR hSt.respLen (rfl) (rfl)
        exact ⟨hInv.mono (Nat.le_succ _) (le_refl _),
          nat_lin_mono (nat_add_k_l (nat_lin1_add (nat_add_k_l hFI_s)
            (nat_add_k_l (nat_add_k_l (nat_add_k_l (nat_add_k_r (nat_add_k_l hFR_s))))))) (Nat.le_refl _) (rfl) (rfl),
          Nat.zero_le _,
          nat_lin_mono (nat_lin1_add hFI_h (nat_add_k_l (nat_add_k_r hFR_h))) (Nat.le_refl _) (rfl) (rfl)⟩
      | some r =>
        refine EvalOk.peel_prefix (n := 2) rfl ?_
        refine EvalOk.ifTrue_true (by simp [Function.update, Syntax.FBinOp.eval]) ?_
        refine EvalOk.peel_prefix (n := 2) rfl ?_
        cases hT : r.tested with
        | true =>
          simp only [hT, ↓reduceIte]
          refine EvalOk.ifTrue_true (by simp [Function.update]) ?_
          refine EvalOk.of_evalPureBlock rfl ?_
          refine ⟨by simp [Function.update, mkCalleeEnv, keyIndRespToFVal],
            hSt.mono (Nat.le_succ _) (le_refl _), id, rfl, rfl,
            by simp only [fcost_add_q, hQFI, hQFR, Nat.zero_add], fun hInv => ?_⟩
          simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, List.length_nil,
            hBkFI, hBkFR, Nat.zero_add]
          have hFI_s := nat_lin_mono (a' := 40) (b' := 10) hStFI hSt.sessLen (rfl) (rfl)
          have hFR_s := nat_lin_mono (a' := 40) (b' := 10) hStFR hSt.respLen (rfl) (rfl)
          have hFI_h := nat_lin_mono (a' := 32) (b' := 12) hHpFI hSt.sessLen (rfl) (rfl)
          have hFR_h := nat_lin_mono (a' := 32) (b' := 12) hHpFR hSt.respLen (rfl) (rfl)
          exact ⟨hInv.mono (Nat.le_succ _) (le_refl _),
            nat_lin_mono (nat_add_k_l (nat_lin1_add (nat_add_k_l hFI_s)
              (nat_add_k_l (nat_add_k_l (nat_add_k_l (nat_add_k_r (nat_add_k_l hFR_s))))))) (Nat.le_refl _) (rfl) (rfl),
            Nat.zero_le _,
            nat_lin_mono (nat_lin1_add hFI_h (nat_add_k_l (nat_add_k_r hFR_h))) (Nat.le_refl _) (rfl) (rfl)⟩
        | false =>
          simp only [hT, Bool.false_eq_true, ↓reduceIte]
          refine EvalOk.ifTrue_false (by simp [Function.update]) ?_
          obtain ⟨eMM, cMM, hEvalMM, hRetMM, hStMM, hBkMM, hQMM, hHpMM⟩ :=
            eval_mapMarkRespSessFn (oracleSem := oracleSem) hSid hRev vs.hst.base.respSessions sid false hfResp
          refine EvalOk.peel_prefix (n := 1) rfl ?_
          refine EvalOk.seq_call_pure hMMS rfl (by simpa [mkCalleeEnv, Function.update] using hEvalMM) ?_
          rw [hRetMM]
          refine EvalOk.of_evalPureBlock rfl ?_
          let resp' := vs.hst.base.respSessions.map fun x =>
            if x.sid == sid then { x with revealed := true } else x
          let vs' : ShcrVMState S :=
            { vs with hst := { vs.hst with base := { vs.hst.base with respSessions := resp' } } }
          have hSids : resp'.map (·.sid) = vs.hst.base.respSessions.map (·.sid) := by
            simp only [resp', List.map_map]
            congr 1; funext x; dsimp only [Function.comp_apply]; split_ifs <;> rfl
          let hSt1 := hSt.mono (Nat.le_succ _) (le_refl _)
          have hSt' : ShcrVMStructInv S (mOn + 1) mOff vs' :=
            { hSt1 with
              respKeys := ⟨by rw [hSids]; exact hSt.respKeys.1, fun x hx => by
                rcases List.mem_map.mp hx with ⟨x0, hx0, rfl⟩
                split_ifs <;> exact hSt.respKeys.2 x0 hx0⟩
              respLen := by simp only [vs', resp', List.length_map]; exact Nat.le_trans hSt.respLen (Nat.le_succ _) }
          refine ⟨by simp [Function.update, shcrVMStateToFVal,
              keyIndRespToFVal], hSt', id, rfl, rfl,
            by simp only [fcost_add_q, hQFI, hQFR, hQMM, Nat.zero_add], fun {maxB} hInv => ?_⟩
          let hInv1 := hInv.mono (Nat.le_succ _) (le_refl _)
          have hInv' : ShcrVMInv S (mOn + 1) mOff maxB vs' :=
            { hInv1 with
              respKeys := hSt'.respKeys
              respLen := hSt'.respLen
              respBytes := fun x hx => by
                rcases List.mem_map.mp hx with ⟨x0, hx0, rfl⟩
                split_ifs <;> exact hInv.respBytes x0 hx0 }
          simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, List.length_nil,
            hBkFI, hBkFR, Nat.zero_add]
          have hFI_s := nat_lin_mono (a' := 40) (b' := 10) hStFI hSt.sessLen (rfl) (rfl)
          have hFR_s := nat_lin_mono (a' := 40) (b' := 10) hStFR hSt.respLen (rfl) (rfl)
          have hMM_s := nat_lin_mono (a' := 54) (b' := 20) hStMM hSt.respLen (rfl) (rfl)
          have hFI_h := nat_lin_mono (a' := 32) (b' := 12) hHpFI hSt.sessLen (rfl) (rfl)
          have hFR_h := nat_lin_mono (a' := 32) (b' := 12) hHpFR hSt.respLen (rfl) (rfl)
          have hMM_h := nat_lin_mono (a' := 62) (b' := 16) hHpMM hSt.respLen (rfl) (rfl)
          exact ⟨hInv',
            nat_lin_mono (nat_add_k_l (nat_lin1_add (nat_add_k_l hFI_s) (nat_add_k_l (nat_add_k_l (nat_add_k_l
              (nat_lin1_add (nat_add_k_l hFR_s) (nat_add_k_l (nat_add_k_l (nat_add_k_l (nat_add_k_l
                (nat_add_k_l (nat_add_k_r (nat_add_k_l hMM_s))))))))))))) (Nat.le_refl _) (rfl) (rfl),
            nat_lin_mono (nat_add_k_r (show cMM.bulk ≤ 13 * vs.hst.base.respSessions.length + 0 from hBkMM))
              hSt.respLen (rfl) (rfl),
            nat_lin_mono (nat_lin1_add hFI_h (nat_add_k_l (nat_lin1_add hFR_h
              (nat_add_k_l (nat_add_k_l (nat_add_k_r hMM_h)))))) (Nat.le_refl _) (rfl) (rfl)⟩

theorem evalDistEq_handleRevealSessSpec {S : Setup} (P : Primitives)
    (vs : ShcrVMState S) (hst : KeyIndShCrState S) (hEq : vs.hst = stripProvHst hst)
    (sid : SessionId S) :
    EvalDistEq
      (simulateQ (primBaseImpl P) (handleRevealSessSpec (W := primSpec) vs sid))
      (Prod.map id stripProvHst <$>
        simulateQ (primBaseImpl P) ((pqxdhKeyIndShCrActivePrimImpl1Key true S (.revealSessionKey sid)).run hst)) := by
  have hFindI : vs.hst.base.sessions.find? (fun e => e.sid == sid) =
      (hst.base.sessions.find? (fun e => e.sid == sid)).map stripProv := by
    rw [hEq]; simp only [stripProvHst, List.find?_map]; congr 1
  have hRespEq : vs.hst.base.respSessions = hst.base.respSessions := by rw [hEq]; rfl
  simp only [handleRevealSessSpec, pqxdhKeyIndShCrActivePrimImpl1Key, pqxdhKeyIndShCrPrimImpl,
    liftShCrBasePrim_run, pqxdhKeyIndImplPrim, StateT.run_bind, stateT_run_get, get, getThe,
    MonadStateOf.get, set, MonadStateOf.set, pure_bind, hFindI, hRespEq]
  cases hFI : hst.base.sessions.find? (fun e => e.sid == sid) with
  | some e =>
    cases hT : e.tested with
    | true => simp [stripProv, hT, hEq]
    | false =>
      have hMapComm : (vs.hst.base.sessions.map fun s => if s.sid == sid then { s with revealed := true } else s) =
          (hst.base.sessions.map fun s => if s.sid == sid then { s with revealed := true } else s).map stripProv := by
        rw [hEq]; simp only [stripProvHst, List.map_map]
        congr 1; funext s; dsimp only [Function.comp_apply]
        simpa using (stripProv_mark_comm sid false s).symm
      rw [hMapComm]
      simp [StateT.run_map, stateT_run_set, 
        stripProv, hT, hEq, stripProvHst]
  | none =>
    cases hFR : hst.base.respSessions.find? (fun r => r.sid == sid) with
    | none => simp [hEq]
    | some r =>
      cases hT : r.tested with
      | true => simp [hT, hEq]
      | false =>
        simp [StateT.run_map, stateT_run_set, 
          hT, hEq, stripProvHst]

/-! ## 3. `handleRegisterKeyFn` (fn 64) -/

/-- Pure `OracleComp` specification for `handleRegisterKeyFn` (fn 64). -/
@[expose] def handleRegisterKeySpec {ι : Type} {W : OracleSpec ι} {S : Setup}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (vs : ShcrVMState S) (sk : Bytes) :
    OracleComp (unifSpec + W) (KeyIndResponse × KeyIndShCrState S) :=
  if sk.length == 32 then
    emitPrim (.x25519Base sk) >>= fun pk =>
    emitPrim (.pow8 pk) >>= fun p8 =>
    let hst' : KeyIndShCrState S :=
      { vs.hst with base := { vs.hst.base with advKeys := (p8, pk) :: vs.hst.base.advKeys } }
    pure (.pkResp pk, hst')
  else
    pure (.noneResp, vs.hst)

theorem eval_handleRegisterKeyFn {ι : Type} {W : OracleSpec ι}
    {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
    {oracleSem : OracleHandler W}
    {qCost : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost} {cS cB cH : Nat}
    (hO : HandlesPrimOracle emitPrim oracleSem qCost) (hC : PrimCostBounded qCost cS cB cH)
    {p : FProg} (hInst : CryptoInstalled cryptoBaseId p)
    {S : Setup} {mOn mOff fuel : Nat} (hFuel : 1 ≤ fuel)
    (vs : ShcrVMState S) (hSt : ShcrVMStructInv S mOn mOff vs) (sk : Bytes) :
    EvalOk oracleSem p fuel handleRegisterKeyFn.body
      (mkCalleeEnv [shcrVMStateToFVal vs, .bytes sk])
      (handleRegisterKeySpec emitPrim vs sk)
      (fun res e' c =>
        let vs' : ShcrVMState S := { vs with hst := res.2 }
        e' 0 = .tuple [shcrVMStateToFVal vs', keyIndRespToFVal res.1] ∧
        ShcrVMStructInv S (mOn + 1) mOff vs' ∧
        (PausedFresh vs → PausedFresh vs') ∧
        vs'.hst.base.usedRecvOPK = vs.hst.base.usedRecvOPK ∧
        vs'.hst.base.usedRecvNoOPK = vs.hst.base.usedRecvNoOPK ∧
        c.q ≤ 2 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → ShcrVMInv S mOn mOff maxB vs →
          ShcrVMInv S (mOn + 1) mOff maxB vs' ∧
          c.steps ≤ 2 * primUnitStep cS maxB + 60 ∧
          c.bulk ≤ 2 * primUnitBulk cB maxB + 32 ∧
          c.heap ≤ 2 * primUnitHeap cH maxB + 60)) := by
  dsimp only [handleRegisterKeyFn, seqList, handleRegisterKeySpec]
  refine EvalOk.peel_prefix (n := 3) rfl ?_
  have hDecEq : decide (sk.length = 32) = (sk.length == 32) := by
    by_cases h : sk.length = 32 <;> simp [h]
  cases hLen : (sk.length == 32) with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine EvalOk.ifTrue_false (by simp [Function.update, Syntax.FBinOp.eval, hDecEq, hLen]) ?_
    refine EvalOk.of_evalPureBlock rfl ?_
    refine ⟨by simp [Function.update, mkCalleeEnv, keyIndRespToFVal],
      hSt.mono (Nat.le_succ _) (le_refl _), id, rfl, rfl,
      by simp only [fcost_add_q, Nat.zero_add]; exact Nat.zero_le _, fun _ hInv => ?_⟩
    simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, List.length_nil,
      Nat.zero_add]
    exact ⟨hInv.mono (Nat.le_succ _) (le_refl _),
      Nat.le_trans (Nat.le_of_ble_eq_true (rfl)) (Nat.le_add_left _ _),
      Nat.zero_le _,
      Nat.le_trans (Nat.le_of_ble_eq_true (rfl)) (Nat.le_add_left _ _)⟩
  | true =>
    have hSkLen : sk.length = 32 := by simpa using hLen
    simp only [↓reduceIte]
    refine EvalOk.ifTrue_true (by simp [Function.update, Syntax.FBinOp.eval, hDecEq, hLen]) ?_
    refine EvalOk.seq_step (eval_call_x25519Base hO hC hInst (fuel := fuel) hFuel 5 1 _ sk
      (by simp [Function.update, mkCalleeEnv])) (fun pk e1 c1 ⟨he1, hSuppPk, hq1, hbd1⟩ => ?_)
    subst he1
    refine EvalOk.seq_step (eval_call_pow8 hO hC hInst (fuel := fuel) hFuel 6 5 _ pk
      (by simp [Function.update])) (fun p8 e2 c2 ⟨he2, hSuppP8, hq2, hbd2⟩ => ?_)
    subst he2
    refine EvalOk.of_evalPureBlock rfl ?_
    let vs' : ShcrVMState S :=
      { vs with hst := { vs.hst with base := { vs.hst.base with advKeys := (p8, pk) :: vs.hst.base.advKeys } } }
    let hSt1 := hSt.mono (Nat.le_succ _) (le_refl _)
    have hSt' : ShcrVMStructInv S (mOn + 1) mOff vs' :=
      { hSt1 with advLen := Nat.succ_le_succ hSt.advLen }
    refine ⟨by simp [Function.update, shcrVMStateToFVal, keyIndRespToFVal],
      hSt', id, rfl, rfl,
      by simp only [fcost_add_q, Nat.zero_add, Nat.add_zero]; exact Nat.add_le_add hq1 hq2,
      fun {maxB} hSh hInv => ?_⟩
    have hB := hInv.maxBGe
    have hPkLen : pk.length ≤ 2 ^ 14 := shortAns_x25519Base_len (hSh (.x25519Base sk) pk hSuppPk)
    have hP8Len : p8.length ≤ 2 ^ 14 := shortAns_pow8_len (hSh (.pow8 pk) p8 hSuppP8)
    obtain ⟨hs1, hb1, hh1⟩ := hbd1 hB (le_maxB_of_eq_32 hB hSkLen)
    obtain ⟨hs2, hb2, hh2⟩ := hbd2 hB (le_maxB_of_le_pow14 hB hPkLen)
    let hInv1 := hInv.mono (Nat.le_succ _) (le_refl _)
    have hInv' : ShcrVMInv S (mOn + 1) mOff maxB vs' :=
      { hInv1 with
        advLen := hSt'.advLen
        advBytes := fun q hq => by
          rcases List.mem_cons.mp hq with rfl | hq
          · exact le_maxB_of_le_pow14 hB hP8Len
          · exact hInv.advBytes q hq }
    simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, List.length_nil,
      Nat.zero_add]
    have hs1' : c1.steps ≤ 1 * primUnitStep cS maxB + 0 := by simpa only [Nat.one_mul, Nat.add_zero] using hs1
    have hs2' : c2.steps ≤ 1 * primUnitStep cS maxB + 0 := by simpa only [Nat.one_mul, Nat.add_zero] using hs2
    have hb1' : c1.bulk ≤ 1 * primUnitBulk cB maxB + 0 := by simpa only [Nat.one_mul, Nat.add_zero] using hb1
    have hb2' : c2.bulk ≤ 1 * primUnitBulk cB maxB + 0 := by simpa only [Nat.one_mul, Nat.add_zero] using hb2
    have hh1' : c1.heap ≤ 1 * primUnitHeap cH maxB + 0 := by simpa only [Nat.one_mul, Nat.add_zero] using hh1
    have hh2' : c2.heap ≤ 1 * primUnitHeap cH maxB + 0 := by simpa only [Nat.one_mul, Nat.add_zero] using hh2
    exact ⟨hInv',
      nat_lin_mono (nat_add_k_l (nat_add_k_l (nat_lin1_add hs1' (nat_add_k_r hs2')))) (Nat.le_refl _) (rfl) (rfl),
      nat_lin_mono (nat_lin1_add hb1' (nat_add_k_r hb2')) (Nat.le_refl _) (rfl) (rfl),
      nat_lin_mono (nat_add_k_l (nat_lin1_add hh1' (nat_add_k_r hh2'))) (Nat.le_refl _) (rfl) (rfl)⟩

theorem evalDistEq_handleRegisterKeySpec {S : Setup} (P : Primitives)
    (vs : ShcrVMState S) (hst : KeyIndShCrState S) (hEq : vs.hst = stripProvHst hst)
    (sk : Bytes) :
    EvalDistEq
      (simulateQ (primBaseImpl P) (handleRegisterKeySpec primQueryOp vs sk))
      (Prod.map id stripProvHst <$>
        simulateQ (primBaseImpl P) ((pqxdhKeyIndShCrActivePrimImpl1Key true S (.registerKey sk)).run hst)) := by
  simp only [handleRegisterKeySpec, pqxdhKeyIndShCrActivePrimImpl1Key, pqxdhKeyIndShCrPrimImpl,
    liftShCrBasePrim_run, pqxdhKeyIndImplPrim, StateT.run_bind, stateT_run_get, get, getThe,
    MonadStateOf.get, set, MonadStateOf.set, liftM, monadLift, MonadLift.monadLift, pure_bind]
  cases hLen : (sk.length == 32) with
  | false => simp [bne, hLen, hEq]
  | true =>
    simp only [bne, hLen, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      StateT.run_bind, stateT_run_lift, stateT_run_set, stateT_run_pure,
      simulateQ_bind, simulateQ_pure, map_pure, pure_bind, bind_assoc,
      simulateQ_primQueryOp_x25519Base, simulateQ_primQ_x25519Base,
      simulateQ_primQueryOp_pow8, simulateQ_primQ_pow8]
    simp [hEq, stripProvHst]

/-! ## 4. `handleRevealSpkSkFn` (fn 65) -/

/-- Pure `OracleComp` specification for `handleRevealSpkSkFn` (fn 65). -/
@[expose] def handleRevealSpkSkSpec {ι : Type} {W : OracleSpec ι} {S : Setup}
    (vs : ShcrVMState S) (u : Fin S.N_id) (j : Fin S.N_recv) :
    OracleComp (unifSpec + W) (KeyIndResponse × KeyIndShCrState S) :=
  match vs.hst.base.spkBundles.find? (fun e => e.1 == (u.val, j.val)) with
  | none => pure (.noneResp, vs.hst)
  | some (_, bEntry) =>
    let spkBundles' := vs.hst.base.spkBundles.map fun e =>
      if e.1 == (u.val, j.val) then (e.1, { e.2 with revealed := true }) else e
    pure (.spkSkResp bEntry.spkSk,
      { vs.hst with base := { vs.hst.base with spkBundles := spkBundles' } })

theorem eval_handleRevealSpkSkFn {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} (hFSB : p[idFindSpkByKey]? = some findSpkByKeyFn)
    {S : Setup} {mOn mOff fuel : Nat} (hFuel : mOn + 1 ≤ fuel)
    (vs : ShcrVMState S) (hSt : ShcrVMStructInv S mOn mOff vs)
    (u : Fin S.N_id) (j : Fin S.N_recv) :
    EvalOk oracleSem p fuel handleRevealSpkSkFn.body
      (mkCalleeEnv [shcrVMStateToFVal vs, .nat u.val, .nat j.val])
      (handleRevealSpkSkSpec (W := W) vs u j)
      (fun res e' c =>
        let vs' : ShcrVMState S := { vs with hst := res.2 }
        e' 0 = .tuple [shcrVMStateToFVal vs', keyIndRespToFVal res.1] ∧
        ShcrVMStructInv S (mOn + 1) mOff vs' ∧
        (PausedFresh vs → PausedFresh vs') ∧
        vs'.hst.base.usedRecvOPK = vs.hst.base.usedRecvOPK ∧
        vs'.hst.base.usedRecvNoOPK = vs.hst.base.usedRecvNoOPK ∧
        c.q = 0 ∧
        (∀ {maxB : Nat}, ShcrVMInv S mOn mOff maxB vs →
          ShcrVMInv S (mOn + 1) mOff maxB vs' ∧
          c.steps ≤ 14 * mOn + 40 ∧
          c.bulk = 0 ∧
          c.heap ≤ 16 * mOn + 40)) := by
  cases fuel with
  | zero => exact absurd hFuel (Nat.not_succ_le_zero _)
  | succ f =>
    have hfSpk : vs.hst.base.spkBundles.length ≤ f :=
      Nat.le_trans hSt.spkLen (Nat.le_of_succ_le_succ hFuel)
    obtain ⟨eFS, cFS, hEvalFS, hRetFS, hStFS, hBkFS, hQFS, hHpFS⟩ :=
      eval_findSpkByKeyFn (oracleSem := oracleSem) (p := p) vs.hst.base.spkBundles u.val j.val hfSpk
    dsimp only [handleRevealSpkSkFn, seqList]
    refine EvalOk.peel_prefix (n := 1) rfl ?_
    refine EvalOk.seq_call_pure hFSB rfl (by simpa [mkCalleeEnv, Function.update] using hEvalFS) ?_
    rw [hRetFS]
    cases hFind : vs.hst.base.spkBundles.find? (fun e => e.1 == (u.val, j.val)) with
    | none =>
      dsimp only [handleRevealSpkSkSpec]; rw [hFind]
      refine EvalOk.peel_prefix (n := 3) rfl ?_
      refine EvalOk.ifTrue_false (by simp [Function.update, Syntax.FBinOp.eval]) ?_
      refine EvalOk.of_evalPureBlock rfl ?_
      refine ⟨by simp [Function.update, mkCalleeEnv, keyIndRespToFVal],
        hSt.mono (Nat.le_succ _) (le_refl _), id, rfl, rfl,
        by simp only [fcost_add_q, hQFS, Nat.zero_add], fun hInv => ?_⟩
      simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, List.length_nil,
        hBkFS, Nat.zero_add]
      exact ⟨hInv.mono (Nat.le_succ _) (le_refl _),
        nat_lin_mono (nat_add_k_l (nat_add_k_r (nat_add_k_l hStFS))) hSt.spkLen (rfl) (rfl),
        trivial,
        nat_lin_mono (nat_add_k_r hHpFS) hSt.spkLen (rfl) (rfl)⟩
    | some bPair =>
      dsimp only [handleRevealSpkSkSpec]; rw [hFind]
      refine EvalOk.peel_prefix (n := 3) rfl ?_
      refine EvalOk.ifTrue_true (by simp [Function.update, Syntax.FBinOp.eval]) ?_
      refine EvalOk.of_evalPureBlock rfl ?_
      let spkBundles' := vs.hst.base.spkBundles.map fun e =>
        if e.1 == (u.val, j.val) then (e.1, { e.2 with revealed := true }) else e
      let vs' : ShcrVMState S :=
        { vs with hst := { vs.hst with base := { vs.hst.base with spkBundles := spkBundles' } } }
      have hSpkFVal : spkBundles'.map (fun e => spkEntryToFVal e.1 e.2) =
          vs.hst.base.spkBundles.map (fun e => spkEntryToFVal e.1 e.2) := by
        simp only [spkBundles', List.map_map]
        congr 1; funext e; dsimp only [Function.comp_apply]; split_ifs <;> rfl
      have hStateEq : shcrVMStateToFVal vs' = shcrVMStateToFVal vs := by
        simp only [vs', shcrVMStateToFVal, hSpkFVal]
        simp [spkBundles']
      have hFst : spkBundles'.map Prod.fst = vs.hst.base.spkBundles.map Prod.fst := by
        simp only [spkBundles', List.map_map]; congr 1; funext e
        simp only [Function.comp_apply]; split_ifs <;> rfl
      let hSt1 := hSt.mono (Nat.le_succ _) (le_refl _)
      have hSt' : ShcrVMStructInv S (mOn + 1) mOff vs' :=
        { hSt1 with
          spkKeys := ⟨by rw [hFst]; exact hSt.spkKeys.1, fun q hq => by
            rcases List.mem_map.mp hq with ⟨e, he, rfl⟩
            split_ifs <;> exact hSt.spkKeys.2 e he⟩
          spkLen := by simp only [vs', spkBundles', List.length_map]; exact Nat.le_trans hSt.spkLen (Nat.le_succ _) }
      refine ⟨by rw [hStateEq]; simp [Function.update, mkCalleeEnv, keyIndRespToFVal],
        hSt', id, rfl, rfl, by simp only [fcost_add_q, hQFS, Nat.zero_add], fun {maxB} hInv => ?_⟩
      let hInv1 := hInv.mono (Nat.le_succ _) (le_refl _)
      have hInv' : ShcrVMInv S (mOn + 1) mOff maxB vs' :=
        { hInv1 with
          spkKeys := hSt'.spkKeys
          spkLen := hSt'.spkLen
          spkBytes := fun q hq => by
            rcases List.mem_map.mp hq with ⟨e, he, rfl⟩
            split_ifs <;> exact hInv.spkBytes e he }
      simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, List.length_nil,
        hBkFS, Nat.zero_add]
      exact ⟨hInv',
        nat_lin_mono (nat_add_k_l (nat_add_k_r (nat_add_k_l hStFS))) hSt.spkLen (rfl) (rfl),
        trivial,
        nat_lin_mono (nat_add_k_r hHpFS) hSt.spkLen (rfl) (rfl)⟩

theorem evalDistEq_handleRevealSpkSkSpec {S : Setup} (P : Primitives)
    (vs : ShcrVMState S) (hst : KeyIndShCrState S) (hEq : vs.hst = stripProvHst hst)
    (u : Fin S.N_id) (j : Fin S.N_recv) :
    EvalDistEq
      (simulateQ (primBaseImpl P) (handleRevealSpkSkSpec (W := primSpec) vs u j))
      (Prod.map id stripProvHst <$>
        simulateQ (primBaseImpl P) ((pqxdhKeyIndShCrActivePrimImpl1Key true S (.revealSpkSk u j)).run hst)) := by
  have hSpkEq : vs.hst.base.spkBundles = hst.base.spkBundles := by rw [hEq]; rfl
  simp only [handleRevealSpkSkSpec, pqxdhKeyIndShCrActivePrimImpl1Key, pqxdhKeyIndShCrPrimImpl,
    liftShCrBasePrim_run, pqxdhKeyIndImplPrim, StateT.run_bind, stateT_run_get, get, getThe,
    MonadStateOf.get, set, MonadStateOf.set, pure_bind, ← hSpkEq]
  cases hFind : vs.hst.base.spkBundles.find? (fun e => e.1 == (u.val, j.val)) with
  | none => simp [hEq]
  | some bPair =>
    simp [StateT.run_map, stateT_run_set, hEq, stripProvHst]

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrSessHandlersEval
