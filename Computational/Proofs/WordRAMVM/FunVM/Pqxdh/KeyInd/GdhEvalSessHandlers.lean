/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalKeyHandlers -- proof-setup: allow-public-import

/-!
# Evaluation Proofs for `gdhHandleTestSessFn` (`73`) and `gdhHandleRevealSessFn` (`74`)

Proves `EvalOk` with exact `Nat` step/bulk/query/heap bounds and `GdhVMStructInv` / `GdhVMInv` /
`respBytesLe` preservation for session testing and key reveal.
-/

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalSessHandlers

public section

open _root_.SignalPqxdh (KeyIndInitiatorEntry KeyIndRespEntry KeyIndResponse QueryBudget SessionId
  Setup)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FProg FCost FEnv FStmt FVal OracleHandler
  mkCalleeEnv)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Avl (seqList)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (optToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg (keyIndRespToFVal sessionIdToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase (EvalOk evalPureBlock
  initSessToFVal respSessToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers (fcost_add_q)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEntryEval (respBytesLe)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhProg (GdhCfg gdhFProg
  gdhHandleRevealSessFn gdhHandleTestSessFn idGdhFindSessBySid idGdhMapMarkSess mkGdhNone)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalBase (GdhVMInv GdhVMState
  GdhVMStructInv env_patch evalOk_seq_call_pure gdhFProg_get_findSessBySid
  gdhFProg_get_mapMarkSess gdhVMStateToFVal nv)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalLifted (eval_gdhFindInitSessFn
  eval_gdhFindRespSessFn eval_gdhMapMarkInitSessFn eval_gdhMapMarkRespSessFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalCoreHelpers (CostLe)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalKeyHandlers (eval_mkGdhNone)

section SessHandlers

variable {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}

/-! ## 0. Small List-Map Preservation Lemmas -/

private theorem map_sid_markInit {S : Setup} (xs : List (KeyIndInitiatorEntry S))
    (f : KeyIndInitiatorEntry S → KeyIndInitiatorEntry S)
    (hf : ∀ s, (f s).sid = s.sid) :
    (xs.map f).map (fun e => e.sid) = xs.map (fun e => e.sid) := by
  induction xs with
  | nil => rfl
  | cons hd tl ih => simp only [List.map_cons, hf, ih]

private theorem map_sid_markResp {S : Setup} (xs : List (KeyIndRespEntry S))
    (f : KeyIndRespEntry S → KeyIndRespEntry S)
    (hf : ∀ r, (f r).sid = r.sid) :
    (xs.map f).map (fun e => e.sid) = xs.map (fun e => e.sid) := by
  induction xs with
  | nil => rfl
  | cons hd tl ih => simp only [List.map_cons, hf, ih]

private theorem markInit_sessKeys {S : Setup} (xs : List (KeyIndInitiatorEntry S))
    (f : KeyIndInitiatorEntry S → KeyIndInitiatorEntry S)
    (hf : ∀ s, (f s).sid = s.sid)
    (h : (xs.map fun x => x.sid).Nodup ∧
      ∀ s ∈ xs, match s.sid with | .sendOPK _ _ | .sendNoOPK _ _ => True | _ => False) :
    ((xs.map f).map fun x => x.sid).Nodup ∧
      ∀ s ∈ xs.map f, match s.sid with | .sendOPK _ _ | .sendNoOPK _ _ => True | _ => False :=
  ⟨by rw [map_sid_markInit xs f hf]; exact h.1,
   fun _ hs => by rcases List.mem_map.mp hs with ⟨q, hq, rfl⟩; rw [hf]; exact h.2 q hq⟩

private theorem markResp_respKeys {S : Setup} (xs : List (KeyIndRespEntry S))
    (f : KeyIndRespEntry S → KeyIndRespEntry S)
    (hf : ∀ r, (f r).sid = r.sid)
    (h : (xs.map fun x => x.sid).Nodup ∧
      ∀ r ∈ xs, match r.sid with | .recvOPK _ _ _ | .recvNoOPK _ _ _ => True | _ => False) :
    ((xs.map f).map fun x => x.sid).Nodup ∧
      ∀ r ∈ xs.map f, match r.sid with | .recvOPK _ _ _ | .recvNoOPK _ _ _ => True | _ => False :=
  ⟨by rw [map_sid_markResp xs f hf]; exact h.1,
   fun _ hr => by rcases List.mem_map.mp hr with ⟨q, hq, rfl⟩; rw [hf]; exact h.2 q hq⟩

private theorem sess_mul_sum_le {a b m : Nat} (h : a + b ≤ m) (k : Nat) :
    k * a + k * b ≤ k * m := by
  rw [← Nat.mul_add]; exact Nat.mul_le_mul_left k h

/-! ## 1. `73` `gdhHandleTestSessFn` (Pure) -/

/-- Monadic specification matching `gdhHandleTestSessFn` (`73`). -/
@[expose] def gdhHandleTestSessSpec {S : Setup} (vs : GdhVMState S) (sid : SessionId S) :
    OracleComp (unifSpec + W) (KeyIndResponse × GdhVMState S) :=
  match vs.stA.st1.sim.base.sessions.find? (fun e => e.sid == sid) with
  | some e =>
    if e.fresh && !e.tested && !e.revealed then
      let xs' := vs.stA.st1.sim.base.sessions.map fun s =>
        if s.sid == sid then { s with tested := true } else s
      let stA' := { vs.stA with st1 := { vs.stA.st1 with sim := { vs.stA.st1.sim with
        base := { vs.stA.st1.sim.base with sessions := xs' } } } }
      pure (.drKeyResp (if vs.stA.st1.sim.base.secb then e.drKeyReal else e.drKeyRand), { vs with stA := stA' })
    else pure (.noneResp, vs)
  | none =>
    match vs.stA.st1.sim.base.respSessions.find? (fun r => r.sid == sid) with
    | some r =>
      if r.senderHonest && !r.tested && !r.revealed then
        let rs' := vs.stA.st1.sim.base.respSessions.map fun x =>
          if x.sid == sid then { x with tested := true } else x
        let stA' := { vs.stA with st1 := { vs.stA.st1 with sim := { vs.stA.st1.sim with
          base := { vs.stA.st1.sim.base with respSessions := rs' } } } }
        pure (.drKeyResp (if vs.stA.st1.sim.base.secb then r.drKeyReal else r.drKeyRand), { vs with stA := stA' })
      else pure (.noneResp, vs)
    | none => pure (.noneResp, vs)

private def testSessBranch (fld : Nat) : FStmt :=
  seqList [.getPay 3 3, .getField 7 3 8, .getField 8 3 11, .boolNot 8 8, .getField 9 3 12,
    .boolNot 9 9, .ifTrue 7 (.ifTrue 8 (.mov 10 9) (.constBool 10 false)) (.constBool 10 false),
    .ifTrue 10 (seqList [.constBool 11 true, .call 2 idGdhMapMarkSess [2, 1, 11],
      .setField 0 0 fld 2, .getField 11 0 0, .ifTrue 11 (.getField 12 3 9) (.getField 12 3 10),
      .mkTag 12 8 12, .mkTuple 0 [0, 12]]) (mkGdhNone 0 0 11 12)]

private theorem peel_testSess_guard {p : FProg} {fuel fld : Nat} {env : FEnv} {v0 v1 v2 : FVal}
    {vFields : List FVal} {bF bT bR : Bool}
    {α : Type} {comp : OracleComp (unifSpec + W) α} {post : α → FEnv → FCost → Prop}
    (h0 : env 0 = v0) (h1 : env 1 = v1) (h2 : env 2 = v2)
    (h3 : env 3 = .tagged 1 (.tuple vFields))
    (hF : vFields[8]? = some (.bool bF)) (hT : vFields[11]? = some (.bool bT))
    (hR : vFields[12]? = some (.bool bR))
    (hk : ∀ e' c', e' 0 = v0 → e' 1 = v1 → e' 2 = v2 → e' 3 = .tuple vFields →
      e' 10 = .bool (bF && !bT && !bR) → CostLe c' 0 10 0 6 →
      EvalOk oracleSem p fuel (.ifTrue 10 (seqList [.constBool 11 true,
        .call 2 idGdhMapMarkSess [2, 1, 11], .setField 0 0 fld 2, .getField 11 0 0,
        .ifTrue 11 (.getField 12 3 9) (.getField 12 3 10), .mkTag 12 8 12, .mkTuple 0 [0, 12]])
        (mkGdhNone 0 0 11 12)) e' comp (fun a e'' c => post a e'' (c' + c))) :
    EvalOk oracleSem p fuel (testSessBranch fld) env comp post := by
  rw [env_patch (env_patch (env_patch (env_patch rfl h0) h1) h2) h3]
  cases bF <;> cases bT <;> cases bR <;> (
    refine EvalOk.peel_prefix (n := 7)
      (by simp only [testSessBranch, seqList, ShcrEvalBase.evalPurePrefix, ShcrEvalBase.evalPureBlock,
            FunVM.Syntax.evalPureAtom, Option.map_some, Function.update_apply, Nat.reduceEqDiff,
            ↓reduceIte, hF, hT, hR]; rfl) ?_
    exact hk _ _ rfl rfl rfl rfl rfl ⟨by decide, by decide, by decide, by decide⟩)

theorem eval_gdhHandleTestSessFn (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {mOn mOff fuel : Nat} (hFuel : mOn + 2 ≤ fuel) (vs : GdhVMState S)
    (hSt : GdhVMStructInv S mOn mOff vs) (sid : SessionId S) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel gdhHandleTestSessFn.body
      (mkCalleeEnv [gdhVMStateToFVal vs, sessionIdToFVal sid])
      (gdhHandleTestSessSpec vs sid)
      (fun res e' c =>
        e' 0 = .tuple [gdhVMStateToFVal res.2, keyIndRespToFVal res.1] ∧
        GdhVMStructInv S mOn mOff res.2 ∧ c.q = 0 ∧
        (∀ {maxB : Nat}, GdhVMInv S mOn mOff maxB vs →
          GdhVMInv S mOn mOff maxB res.2 ∧ respBytesLe maxB res.1) ∧
        CostLe c 0 (94 * mOn + 140) (13 * mOn + 20) (94 * mOn + 160)) := by
  obtain ⟨f0, rfl⟩ := Nat.exists_eq_add_of_le'
    (Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_trans (Nat.le_add_left 2 _) hFuel))
  have hSLe : vs.stA.st1.sim.base.sessions.length ≤ mOn := Nat.le_trans (Nat.le_add_right _ _) hSt.sessSumLen
  have hRLe : vs.stA.st1.sim.base.respSessions.length ≤ mOn := Nat.le_trans (Nat.le_add_left _ _) hSt.sessSumLen
  have hfS : vs.stA.st1.sim.base.sessions.length + 1 ≤ f0 :=
    Nat.le_trans (Nat.succ_le_succ hSLe) (Nat.le_of_succ_le_succ hFuel)
  have hfR : vs.stA.st1.sim.base.respSessions.length + 1 ≤ f0 :=
    Nat.le_trans (Nat.succ_le_succ hRLe) (Nat.le_of_succ_le_succ hFuel)
  let sLen := vs.stA.st1.sim.base.sessions.length
  let rLen := vs.stA.st1.sim.base.respSessions.length
  refine EvalOk.peel_prefix (n := 1) (cPre := { steps := 1 }) rfl ?_
  rcases eval_gdhFindInitSessFn (oracleSem := oracleSem) cfg S b
    vs.stA.st1.sim.base.sessions sid hfS with ⟨ef1, cf1, hEv1, hef10, hcf1S, hcf1B, hcf1Q, hcf1H⟩
  have hcf1C : CostLe cf1 0 (40 * sLen + 10) 0 (32 * sLen + 12) :=
    ⟨Nat.le_of_eq hcf1Q, hcf1S, Nat.le_of_eq hcf1B, hcf1H⟩
  refine evalOk_seq_call_pure (gdhFProg_get_findSessBySid cfg S b) rfl hEv1 ?_
  rw [hef10]; unfold gdhHandleTestSessSpec
  cases hFind1Eq : vs.stA.st1.sim.base.sessions.find? (fun e => e.sid == sid) with
  | some e =>
    have hMem := List.mem_of_find?_eq_some hFind1Eq
    refine EvalOk.peel_prefix (n := 3) (cPre := { steps := 3, heap := 6 }) rfl (EvalOk.ifTrue_true rfl ?_)
    refine peel_testSess_guard (vFields := _) (bF := e.fresh) (bT := e.tested) (bR := e.revealed)
      rfl rfl rfl rfl rfl rfl rfl fun e4 c4 he40 he41 he42 he43 he410 hc4 => ?_
    cases hOk : (e.fresh && !e.tested && !e.revealed) with
    | false =>
      rw [hOk] at he410; simp only [hOk, Bool.false_eq_true, ↓reduceIte]
      rcases eval_mkGdhNone (t1 := 11) (t2 := 12) (by decide) (by decide) (by decide) he40 with
        ⟨e5, c5, hNone, h50, hc5⟩
      refine EvalOk.ifTrue_false he410 (EvalOk.of_evalPureBlock hNone
        ⟨h50, hSt, by simp only [fcost_add_q, hcf1C.q_eq_zero, hc4.q_eq_zero, hc5.q_eq_zero],
         fun hInv => ⟨hInv, trivial⟩, ?_⟩)
      have hC := (CostLe.of_step1.add (((CostLe.of_stepk 4).add hcf1C).add ((CostLe.of_sh 3 6).add
        (CostLe.of_step1.add (hc4.add (CostLe.of_step1.add hc5)))))).poly_mono [sLen]
        (q1 := 0 + (0 + 0 + (0 + (0 + (0 + (0 + 0)))))) (q2 := 0)
        (s1 := 1 + (4 + (40 * nv 0 + 10) + (3 + (1 + (10 + (1 + 6)))))) (s2 := 94 * nv 0 + 140)
        (b1 := 0 + (0 + 0 + (0 + (0 + (0 + (0 + 0)))))) (b2 := 0)
        (h1 := 0 + (0 + (32 * nv 0 + 12) + (6 + (0 + (6 + (0 + 12)))))) (h2 := 94 * nv 0 + 160)
      exact hC.mono (Nat.le_refl 0) (Nat.add_le_add_right (Nat.mul_le_mul_left 94 hSLe) 140)
        (Nat.zero_le _) (Nat.add_le_add_right (Nat.mul_le_mul_left 94 hSLe) 160)
    | true =>
      rw [hOk] at he410; simp only [hOk, ↓reduceIte]
      refine EvalOk.ifTrue_true he410 ?_
      rw [env_patch (env_patch (env_patch (env_patch rfl he40) he41) he42) he43]
      refine EvalOk.peel_prefix (n := 1) (cPre := { steps := 1, heap := 2 }) rfl ?_
      let xs' := vs.stA.st1.sim.base.sessions.map fun s => if s.sid == sid then { s with tested := true } else s
      rcases eval_gdhMapMarkInitSessFn (oracleSem := oracleSem) cfg S b
        vs.stA.st1.sim.base.sessions sid true hfS with ⟨em, cm, hEvM, hem0, hcmS, hcmB, hcmQ, hcmH⟩
      have hcmC : CostLe cm 0 (54 * sLen + 20) (13 * sLen) (62 * sLen + 16) :=
        ⟨Nat.le_of_eq hcmQ, hcmS, hcmB, hcmH⟩
      refine evalOk_seq_call_pure (gdhFProg_get_mapMarkSess cfg S b) rfl hEvM ?_
      rw [hem0]
      let vs' : GdhVMState S := { vs with stA := { vs.stA with st1 := { vs.stA.st1 with
        sim := { vs.stA.st1.sim with base := { vs.stA.st1.sim.base with sessions := xs' } } } } }
      let dkOut := if vs.stA.st1.sim.base.secb then e.drKeyReal else e.drKeyRand
      have hLen : xs'.length = sLen := List.length_map _
      have hSK := markInit_sessKeys vs.stA.st1.sim.base.sessions
        (fun s => if s.sid == sid then { s with tested := true } else s)
        (fun s => by split <;> rfl) hSt.sessKeys
      have hSum' : xs'.length + vs.stA.st1.sim.base.respSessions.length ≤ mOn := by
        rw [hLen]; exact hSt.sessSumLen
      have hFg' : vs'.fgSessL.length ≤ xs'.length + vs.stA.st1.sim.base.respSessions.length := by
        dsimp only [vs']; rw [hLen]; exact hSt.fgSessLen
      have hOpk' : vs'.stA.sendOpkCnt ≤ xs'.length := by
        dsimp only [vs']; rw [hLen]; exact hSt.sendOpkLe
      have hSt' : GdhVMStructInv S mOn mOff vs' :=
        { hSt with sessKeys := hSK, sessSumLen := hSum', fgSessLen := hFg', sendOpkLe := hOpk' }
      have hTail : ∃ e7 c7, evalPureBlock (seqList [.setField 0 0 4 2, .getField 11 0 0,
            .ifTrue 11 (.getField 12 3 9) (.getField 12 3 10), .mkTag 12 8 12, .mkTuple 0 [0, 12]])
          (Function.update (Function.update (Function.update (Function.update (Function.update
            (Function.update e4 0 (gdhVMStateToFVal vs)) 1 (sessionIdToFVal sid))
            2 (.list (vs.stA.st1.sim.base.sessions.map initSessToFVal)))
            3 (initSessToFVal e)) 11 (.bool true)) 2 (.list (xs'.map initSessToFVal))) = some (e7, c7) ∧
          e7 0 = .tuple [gdhVMStateToFVal vs', keyIndRespToFVal (.drKeyResp dkOut)] ∧
          CostLe c7 0 8 16 25 := by
        dsimp only [vs', dkOut]
        cases hSec : vs.stA.st1.sim.base.secb <;> (
          refine ⟨_, { steps := 8, bulk := 16, heap := 25 },
            by dsimp only [gdhVMStateToFVal]; rw [hSec]; rfl, ?_, by decide, by decide, by decide, by decide⟩
          dsimp only [gdhVMStateToFVal, keyIndRespToFVal]; rw [hLen]; rfl)
      rcases hTail with ⟨e7, c7, hTail, h70, hc7⟩
      refine EvalOk.of_evalPureBlock hTail ⟨h70, hSt',
        by simp only [fcost_add_q, hcf1C.q_eq_zero, hc4.q_eq_zero, hcmC.q_eq_zero, hc7.q_eq_zero], ?_, ?_⟩
      · intro maxB hInv
        rcases hInv.sessBytes e hMem with ⟨_, _, _, _, _, _, _, hR1, hR2, hR3, hD1, hD2, hD3⟩
        have hDkB : respBytesLe maxB (.drKeyResp dkOut) := by
          dsimp only [respBytesLe, dkOut]; cases vs.stA.st1.sim.base.secb
          · exact ⟨hD1, hD2, hD3⟩
          · exact ⟨hR1, hR2, hR3⟩
        exact ⟨{ hInv with
            sessKeys := hSK, sessSumLen := hSt'.sessSumLen,
            fgSessLen := hSt'.fgSessLen, sendOpkLe := hSt'.sendOpkLe,
            sessBytes := fun s hs => by
              rcases List.mem_map.mp hs with ⟨q, hq, rfl⟩
              by_cases hEq : (q.sid == sid) = true <;> simp only [hEq, ↓reduceIte, Bool.false_eq_true] <;> exact hInv.sessBytes q hq },
          hDkB⟩
      · have hC := (CostLe.of_step1.add (((CostLe.of_stepk 4).add hcf1C).add ((CostLe.of_sh 3 6).add
          (CostLe.of_step1.add (hc4.add (CostLe.of_step1.add ((CostLe.of_sh 1 2).add
            (((CostLe.of_stepk 5).add hcmC).add hc7)))))))).poly_mono [sLen]
          (q1 := 0 + (0 + 0 + (0 + (0 + (0 + (0 + (0 + (0 + 0 + 0)))))))) (q2 := 0)
          (s1 := 1 + (4 + (40 * nv 0 + 10) + (3 + (1 + (10 + (1 + (1 + (5 + (54 * nv 0 + 20) + 8))))))))
          (s2 := 94 * nv 0 + 140)
          (b1 := 0 + (0 + 0 + (0 + (0 + (0 + (0 + (0 + (0 + 13 * nv 0 + 16))))))))
          (b2 := 13 * nv 0 + 20)
          (h1 := 0 + (0 + (32 * nv 0 + 12) + (6 + (0 + (6 + (0 + (2 + (0 + (62 * nv 0 + 16) + 25))))))))
          (h2 := 94 * nv 0 + 160)
        exact hC.mono (Nat.le_refl 0) (Nat.add_le_add_right (Nat.mul_le_mul_left 94 hSLe) 140)
          (Nat.add_le_add_right (Nat.mul_le_mul_left 13 hSLe) 20)
          (Nat.add_le_add_right (Nat.mul_le_mul_left 94 hSLe) 160)
  | none =>
    refine EvalOk.peel_prefix (n := 3) (cPre := { steps := 3, heap := 6 }) rfl (EvalOk.ifTrue_false rfl ?_)
    refine EvalOk.peel_prefix (n := 1) (cPre := { steps := 1 }) rfl ?_
    rcases eval_gdhFindRespSessFn (oracleSem := oracleSem) cfg S b
      vs.stA.st1.sim.base.respSessions sid hfR with ⟨ef2, cf2, hEv2, hef20, hcf2S, hcf2B, hcf2Q, hcf2H⟩
    have hcf2C : CostLe cf2 0 (40 * rLen + 10) 0 (32 * rLen + 12) :=
      ⟨Nat.le_of_eq hcf2Q, hcf2S, Nat.le_of_eq hcf2B, hcf2H⟩
    refine evalOk_seq_call_pure (gdhFProg_get_findSessBySid cfg S b) rfl hEv2 ?_
    rw [hef20]
    cases hFind2Eq : vs.stA.st1.sim.base.respSessions.find? (fun r => r.sid == sid) with
    | none =>
      refine EvalOk.peel_prefix (n := 2) (cPre := { steps := 2, heap := 4 }) rfl (EvalOk.ifTrue_false rfl ?_)
      rcases eval_mkGdhNone (t1 := 11) (t2 := 12) (by decide) (by decide) (by decide) rfl with
        ⟨e7, c7, hNone, h70, hc7⟩
      refine EvalOk.of_evalPureBlock hNone
        ⟨h70, hSt, by simp only [fcost_add_q, hcf1C.q_eq_zero, hcf2C.q_eq_zero, hc7.q_eq_zero],
         fun hInv => ⟨hInv, trivial⟩, ?_⟩
      have hC := (CostLe.of_step1.add (((CostLe.of_stepk 4).add hcf1C).add ((CostLe.of_sh 3 6).add
        (CostLe.of_step1.add (CostLe.of_step1.add (((CostLe.of_stepk 4).add hcf2C).add
          ((CostLe.of_sh 2 4).add (CostLe.of_step1.add hc7)))))))).poly_mono [sLen, rLen]
        (q1 := 0 + (0 + 0 + (0 + (0 + (0 + (0 + 0 + (0 + (0 + 0)))))))) (q2 := 0)
        (s1 := 1 + (4 + (40 * nv 0 + 10) + (3 + (1 + (1 + (4 + (40 * nv 1 + 10) + (2 + (1 + 6))))))))
        (s2 := 94 * nv 0 + 94 * nv 1 + 140)
        (b1 := 0 + (0 + 0 + (0 + (0 + (0 + (0 + 0 + (0 + (0 + 0)))))))) (b2 := 0)
        (h1 := 0 + (0 + (32 * nv 0 + 12) + (6 + (0 + (0 + (0 + (32 * nv 1 + 12) + (4 + (0 + 12))))))))
        (h2 := 94 * nv 0 + 94 * nv 1 + 160)
      exact hC.mono (Nat.le_refl 0) (Nat.add_le_add_right (sess_mul_sum_le hSt.sessSumLen 94) 140)
        (Nat.zero_le _) (Nat.add_le_add_right (sess_mul_sum_le hSt.sessSumLen 94) 160)
    | some r =>
      have hMem := List.mem_of_find?_eq_some hFind2Eq
      refine EvalOk.peel_prefix (n := 2) (cPre := { steps := 2, heap := 4 }) rfl (EvalOk.ifTrue_true rfl ?_)
      refine peel_testSess_guard (vFields := _) (bF := r.senderHonest) (bT := r.tested) (bR := r.revealed)
        rfl rfl rfl rfl rfl rfl rfl fun e7 c7 he70 he71 he72 he73 he710 hc7 => ?_
      cases hOk : (r.senderHonest && !r.tested && !r.revealed) with
      | false =>
        rw [hOk] at he710; simp only [hOk, Bool.false_eq_true, ↓reduceIte]
        rcases eval_mkGdhNone (t1 := 11) (t2 := 12) (by decide) (by decide) (by decide) he70 with
          ⟨e8, c8, hNone, h80, hc8⟩
        refine EvalOk.ifTrue_false he710 (EvalOk.of_evalPureBlock hNone
          ⟨h80, hSt, by simp only [fcost_add_q, hcf1C.q_eq_zero, hcf2C.q_eq_zero, hc7.q_eq_zero, hc8.q_eq_zero],
           fun hInv => ⟨hInv, trivial⟩, ?_⟩)
        have hC := (CostLe.of_step1.add (((CostLe.of_stepk 4).add hcf1C).add ((CostLe.of_sh 3 6).add
          (CostLe.of_step1.add (CostLe.of_step1.add (((CostLe.of_stepk 4).add hcf2C).add
            ((CostLe.of_sh 2 4).add (CostLe.of_step1.add (hc7.add (CostLe.of_step1.add hc8)))))))))).poly_mono [sLen, rLen]
          (q1 := 0 + (0 + 0 + (0 + (0 + (0 + (0 + 0 + (0 + (0 + (0 + (0 + 0)))))))))) (q2 := 0)
          (s1 := 1 + (4 + (40 * nv 0 + 10) + (3 + (1 + (1 + (4 + (40 * nv 1 + 10) + (2 + (1 + (10 + (1 + 6))))))))))
          (s2 := 94 * nv 0 + 94 * nv 1 + 140)
          (b1 := 0 + (0 + 0 + (0 + (0 + (0 + (0 + 0 + (0 + (0 + (0 + (0 + 0)))))))))) (b2 := 0)
          (h1 := 0 + (0 + (32 * nv 0 + 12) + (6 + (0 + (0 + (0 + (32 * nv 1 + 12) + (4 + (0 + (6 + (0 + 12))))))))))
          (h2 := 94 * nv 0 + 94 * nv 1 + 160)
        exact hC.mono (Nat.le_refl 0) (Nat.add_le_add_right (sess_mul_sum_le hSt.sessSumLen 94) 140)
          (Nat.zero_le _) (Nat.add_le_add_right (sess_mul_sum_le hSt.sessSumLen 94) 160)
      | true =>
        rw [hOk] at he710; simp only [hOk, ↓reduceIte]
        refine EvalOk.ifTrue_true he710 ?_
        rw [env_patch (env_patch (env_patch (env_patch rfl he70) he71) he72) he73]
        refine EvalOk.peel_prefix (n := 1) (cPre := { steps := 1, heap := 2 }) rfl ?_
        let rs' := vs.stA.st1.sim.base.respSessions.map fun x => if x.sid == sid then { x with tested := true } else x
        rcases eval_gdhMapMarkRespSessFn (oracleSem := oracleSem) cfg S b
          vs.stA.st1.sim.base.respSessions sid true hfR with ⟨em, cm, hEvM, hem0, hcmS, hcmB, hcmQ, hcmH⟩
        have hcmC : CostLe cm 0 (54 * rLen + 20) (13 * rLen) (62 * rLen + 16) :=
          ⟨Nat.le_of_eq hcmQ, hcmS, hcmB, hcmH⟩
        refine evalOk_seq_call_pure (gdhFProg_get_mapMarkSess cfg S b) rfl hEvM ?_
        rw [hem0]
        let vs' : GdhVMState S := { vs with stA := { vs.stA with st1 := { vs.stA.st1 with
          sim := { vs.stA.st1.sim with base := { vs.stA.st1.sim.base with respSessions := rs' } } } } }
        let dkOut := if vs.stA.st1.sim.base.secb then r.drKeyReal else r.drKeyRand
        have hLen : rs'.length = rLen := List.length_map _
        have hRK := markResp_respKeys vs.stA.st1.sim.base.respSessions
          (fun x => if x.sid == sid then { x with tested := true } else x)
          (fun x => by split <;> rfl) hSt.respKeys
        have hSum' : vs.stA.st1.sim.base.sessions.length + rs'.length ≤ mOn := by
          rw [hLen]; exact hSt.sessSumLen
        have hFg' : vs'.fgSessL.length ≤ vs.stA.st1.sim.base.sessions.length + rs'.length := by
          dsimp only [vs']; rw [hLen]; exact hSt.fgSessLen
        have hSt' : GdhVMStructInv S mOn mOff vs' :=
          { hSt with respKeys := hRK, sessSumLen := hSum', fgSessLen := hFg' }
        have hTail : ∃ e10 c10, evalPureBlock (seqList [.setField 0 0 5 2, .getField 11 0 0,
              .ifTrue 11 (.getField 12 3 9) (.getField 12 3 10), .mkTag 12 8 12, .mkTuple 0 [0, 12]])
            (Function.update (Function.update (Function.update (Function.update (Function.update
              (Function.update e7 0 (gdhVMStateToFVal vs)) 1 (sessionIdToFVal sid))
              2 (.list (vs.stA.st1.sim.base.respSessions.map respSessToFVal)))
              3 (respSessToFVal r)) 11 (.bool true)) 2 (.list (rs'.map respSessToFVal))) = some (e10, c10) ∧
            e10 0 = .tuple [gdhVMStateToFVal vs', keyIndRespToFVal (.drKeyResp dkOut)] ∧
            CostLe c10 0 8 16 25 := by
          dsimp only [vs', dkOut]
          cases hSec : vs.stA.st1.sim.base.secb <;> (
            refine ⟨_, { steps := 8, bulk := 16, heap := 25 },
              by dsimp only [gdhVMStateToFVal]; rw [hSec]; rfl, ?_, by decide, by decide, by decide, by decide⟩
            dsimp only [gdhVMStateToFVal, keyIndRespToFVal]; rfl)
        rcases hTail with ⟨e10, c10, hTail, h100, hc10⟩
        refine EvalOk.of_evalPureBlock hTail ⟨h100, hSt',
          by simp only [fcost_add_q, hcf1C.q_eq_zero, hcf2C.q_eq_zero, hc7.q_eq_zero, hcmC.q_eq_zero, hc10.q_eq_zero], ?_, ?_⟩
        · intro maxB hInv
          rcases hInv.respBytes r hMem with ⟨_, _, _, _, _, _, _, hR1, hR2, hR3, hD1, hD2, hD3⟩
          have hDkB : respBytesLe maxB (.drKeyResp dkOut) := by
            dsimp only [respBytesLe, dkOut]; cases vs.stA.st1.sim.base.secb
            · exact ⟨hD1, hD2, hD3⟩
            · exact ⟨hR1, hR2, hR3⟩
          exact ⟨{ hInv with
              respKeys := hRK, sessSumLen := hSt'.sessSumLen, fgSessLen := hSt'.fgSessLen,
              respBytes := fun x hx => by
                rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
                by_cases hEq : (q.sid == sid) = true <;> simp only [hEq, ↓reduceIte, Bool.false_eq_true] <;> exact hInv.respBytes q hq },
            hDkB⟩
        · have hC := (CostLe.of_step1.add (((CostLe.of_stepk 4).add hcf1C).add ((CostLe.of_sh 3 6).add
            (CostLe.of_step1.add (CostLe.of_step1.add (((CostLe.of_stepk 4).add hcf2C).add
              ((CostLe.of_sh 2 4).add (CostLe.of_step1.add (hc7.add (CostLe.of_step1.add
                ((CostLe.of_sh 1 2).add (((CostLe.of_stepk 5).add hcmC).add hc10)))))))))))).poly_mono [sLen, rLen]
            (q1 := 0 + (0 + 0 + (0 + (0 + (0 + (0 + 0 + (0 + (0 + (0 + (0 + (0 + (0 + 0 + 0)))))))))))) (q2 := 0)
            (s1 := 1 + (4 + (40 * nv 0 + 10) + (3 + (1 + (1 + (4 + (40 * nv 1 + 10) + (2 + (1 + (10 + (1 + (1 + (5 + (54 * nv 1 + 20) + 8))))))))))))
            (s2 := 94 * nv 0 + 94 * nv 1 + 140)
            (b1 := 0 + (0 + 0 + (0 + (0 + (0 + (0 + 0 + (0 + (0 + (0 + (0 + (0 + (0 + 13 * nv 1 + 16))))))))))))
            (b2 := 13 * nv 1 + 20)
            (h1 := 0 + (0 + (32 * nv 0 + 12) + (6 + (0 + (0 + (0 + (32 * nv 1 + 12) + (4 + (0 + (6 + (0 + (2 + (0 + (62 * nv 1 + 16) + 25))))))))))))
            (h2 := 94 * nv 0 + 94 * nv 1 + 160)
          exact hC.mono (Nat.le_refl 0) (Nat.add_le_add_right (sess_mul_sum_le hSt.sessSumLen 94) 140)
            (Nat.add_le_add_right (Nat.mul_le_mul_left 13 hRLe) 20)
            (Nat.add_le_add_right (sess_mul_sum_le hSt.sessSumLen 94) 160)

/-! ## 2. `74` `gdhHandleRevealSessFn` (Pure) -/

/-- Monadic specification matching `gdhHandleRevealSessFn` (`74`). -/
@[expose] def gdhHandleRevealSessSpec {S : Setup} (vs : GdhVMState S) (sid : SessionId S) :
    OracleComp (unifSpec + W) (KeyIndResponse × GdhVMState S) :=
  match vs.stA.st1.sim.base.sessions.find? (fun e => e.sid == sid) with
  | some e =>
    if e.tested then pure (.noneResp, vs)
    else
      let xs' := vs.stA.st1.sim.base.sessions.map fun s =>
        if s.sid == sid then { s with revealed := true } else s
      let stA' := { vs.stA with st1 := { vs.stA.st1 with sim := { vs.stA.st1.sim with
        base := { vs.stA.st1.sim.base with sessions := xs' } } } }
      pure (.drKeyResp e.drKeyReal, { vs with stA := stA' })
  | none =>
    match vs.stA.st1.sim.base.respSessions.find? (fun r => r.sid == sid) with
    | some r =>
      if r.tested then pure (.noneResp, vs)
      else
        let rs' := vs.stA.st1.sim.base.respSessions.map fun x =>
          if x.sid == sid then { x with revealed := true } else x
        let stA' := { vs.stA with st1 := { vs.stA.st1 with sim := { vs.stA.st1.sim with
          base := { vs.stA.st1.sim.base with respSessions := rs' } } } }
        pure (.drKeyResp r.drKeyReal, { vs with stA := stA' })
    | none => pure (.noneResp, vs)

theorem eval_gdhHandleRevealSessFn (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {mOn mOff fuel : Nat} (hFuel : mOn + 2 ≤ fuel) (vs : GdhVMState S)
    (hSt : GdhVMStructInv S mOn mOff vs) (sid : SessionId S) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel gdhHandleRevealSessFn.body
      (mkCalleeEnv [gdhVMStateToFVal vs, sessionIdToFVal sid])
      (gdhHandleRevealSessSpec vs sid)
      (fun res e' c =>
        e' 0 = .tuple [gdhVMStateToFVal res.2, keyIndRespToFVal res.1] ∧
        GdhVMStructInv S mOn mOff res.2 ∧ c.q = 0 ∧
        (∀ {maxB : Nat}, GdhVMInv S mOn mOff maxB vs →
          GdhVMInv S mOn mOff maxB res.2 ∧ respBytesLe maxB res.1) ∧
        CostLe c 0 (94 * mOn + 120) (13 * mOn + 20) (94 * mOn + 140)) := by
  obtain ⟨f0, rfl⟩ := Nat.exists_eq_add_of_le'
    (Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_trans (Nat.le_add_left 2 _) hFuel))
  have hSLe : vs.stA.st1.sim.base.sessions.length ≤ mOn := Nat.le_trans (Nat.le_add_right _ _) hSt.sessSumLen
  have hRLe : vs.stA.st1.sim.base.respSessions.length ≤ mOn := Nat.le_trans (Nat.le_add_left _ _) hSt.sessSumLen
  have hfS : vs.stA.st1.sim.base.sessions.length + 1 ≤ f0 :=
    Nat.le_trans (Nat.succ_le_succ hSLe) (Nat.le_of_succ_le_succ hFuel)
  have hfR : vs.stA.st1.sim.base.respSessions.length + 1 ≤ f0 :=
    Nat.le_trans (Nat.succ_le_succ hRLe) (Nat.le_of_succ_le_succ hFuel)
  let sLen := vs.stA.st1.sim.base.sessions.length
  let rLen := vs.stA.st1.sim.base.respSessions.length
  refine EvalOk.peel_prefix (n := 1) (cPre := { steps := 1 }) rfl ?_
  rcases eval_gdhFindInitSessFn (oracleSem := oracleSem) cfg S b
    vs.stA.st1.sim.base.sessions sid hfS with ⟨ef1, cf1, hEv1, hef10, hcf1S, hcf1B, hcf1Q, hcf1H⟩
  have hcf1C : CostLe cf1 0 (40 * sLen + 10) 0 (32 * sLen + 12) :=
    ⟨Nat.le_of_eq hcf1Q, hcf1S, Nat.le_of_eq hcf1B, hcf1H⟩
  refine evalOk_seq_call_pure (gdhFProg_get_findSessBySid cfg S b) rfl hEv1 ?_
  rw [hef10]; unfold gdhHandleRevealSessSpec
  cases hFind1Eq : vs.stA.st1.sim.base.sessions.find? (fun e => e.sid == sid) with
  | some e =>
    have hMem := List.mem_of_find?_eq_some hFind1Eq
    refine EvalOk.peel_prefix (n := 3) (cPre := { steps := 3, heap := 6 }) rfl (EvalOk.ifTrue_true rfl ?_)
    refine EvalOk.peel_prefix (n := 2) (cPre := { steps := 2 }) rfl ?_
    cases hT : e.tested with
    | true =>
      simp only [hT, ↓reduceIte]
      rcases eval_mkGdhNone (t1 := 8) (t2 := 9) (by decide) (by decide) (by decide) rfl with
        ⟨e5, c5, hNone, h50, hc5⟩
      refine EvalOk.ifTrue_true (by simp only [Function.update_self, initSessToFVal, hT])
        (EvalOk.of_evalPureBlock hNone ?_)
      refine ⟨h50, hSt, by simp only [fcost_add_q, hcf1C.q_eq_zero, hc5.q_eq_zero],
        fun hInv => ⟨hInv, trivial⟩, ?_⟩
      have hC := (CostLe.of_step1.add (((CostLe.of_stepk 4).add hcf1C).add ((CostLe.of_sh 3 6).add
        (CostLe.of_step1.add ((CostLe.of_stepk 2).add (CostLe.of_step1.add hc5)))))).poly_mono [sLen]
        (q1 := 0 + (0 + 0 + (0 + (0 + (0 + (0 + 0)))))) (q2 := 0)
        (s1 := 1 + (4 + (40 * nv 0 + 10) + (3 + (1 + (2 + (1 + 6)))))) (s2 := 94 * nv 0 + 120)
        (b1 := 0 + (0 + 0 + (0 + (0 + (0 + (0 + 0)))))) (b2 := 0)
        (h1 := 0 + (0 + (32 * nv 0 + 12) + (6 + (0 + (0 + (0 + 12)))))) (h2 := 94 * nv 0 + 140)
      exact hC.mono (Nat.le_refl 0) (Nat.add_le_add_right (Nat.mul_le_mul_left 94 hSLe) 120)
        (Nat.zero_le _) (Nat.add_le_add_right (Nat.mul_le_mul_left 94 hSLe) 140)
    | false =>
      simp only [hT, Bool.false_eq_true, ↓reduceIte]
      refine EvalOk.ifTrue_false (by simp only [Function.update_self, initSessToFVal, hT]) ?_
      refine EvalOk.peel_prefix (n := 1) (cPre := { steps := 1, heap := 2 }) rfl ?_
      let xs' := vs.stA.st1.sim.base.sessions.map fun s => if s.sid == sid then { s with revealed := true } else s
      rcases eval_gdhMapMarkInitSessFn (oracleSem := oracleSem) cfg S b
        vs.stA.st1.sim.base.sessions sid false hfS with ⟨em, cm, hEvM, hem0, hcmS, hcmB, hcmQ, hcmH⟩
      have hcmC : CostLe cm 0 (54 * sLen + 20) (13 * sLen) (62 * sLen + 16) :=
        ⟨Nat.le_of_eq hcmQ, hcmS, hcmB, hcmH⟩
      refine evalOk_seq_call_pure (gdhFProg_get_mapMarkSess cfg S b) rfl hEvM ?_
      rw [hem0]
      let vs' : GdhVMState S := { vs with stA := { vs.stA with st1 := { vs.stA.st1 with
        sim := { vs.stA.st1.sim with base := { vs.stA.st1.sim.base with sessions := xs' } } } } }
      have hLen : xs'.length = sLen := List.length_map _
      have hSK := markInit_sessKeys vs.stA.st1.sim.base.sessions
        (fun s => if s.sid == sid then { s with revealed := true } else s)
        (fun s => by split <;> rfl) hSt.sessKeys
      have hSum' : xs'.length + vs.stA.st1.sim.base.respSessions.length ≤ mOn := by
        rw [hLen]; exact hSt.sessSumLen
      have hFg' : vs'.fgSessL.length ≤ xs'.length + vs.stA.st1.sim.base.respSessions.length := by
        dsimp only [vs']; rw [hLen]; exact hSt.fgSessLen
      have hOpk' : vs'.stA.sendOpkCnt ≤ xs'.length := by
        dsimp only [vs']; rw [hLen]; exact hSt.sendOpkLe
      have hSt' : GdhVMStructInv S mOn mOff vs' :=
        { hSt with sessKeys := hSK, sessSumLen := hSum', fgSessLen := hFg', sendOpkLe := hOpk' }
      refine EvalOk.of_evalPureBlock (c := { steps := 6, bulk := 16, heap := 25 }) rfl ?_
      refine ⟨by dsimp only [gdhVMStateToFVal, keyIndRespToFVal, vs']; rw [hLen]; rfl, hSt',
        by simp only [fcost_add_q, hcf1C.q_eq_zero, hcmC.q_eq_zero], ?_, ?_⟩
      · intro maxB hInv
        rcases hInv.sessBytes e hMem with ⟨_, _, _, _, _, _, _, hR1, hR2, hR3, _, _, _⟩
        exact ⟨{ hInv with
            sessKeys := hSK, sessSumLen := hSt'.sessSumLen,
            fgSessLen := hSt'.fgSessLen, sendOpkLe := hSt'.sendOpkLe,
            sessBytes := fun s hs => by
              rcases List.mem_map.mp hs with ⟨q, hq, rfl⟩
              by_cases hEq : (q.sid == sid) = true <;> simp only [hEq, ↓reduceIte, Bool.false_eq_true] <;> exact hInv.sessBytes q hq },
          ⟨hR1, hR2, hR3⟩⟩
      · have hC := (CostLe.of_step1.add (((CostLe.of_stepk 4).add hcf1C).add ((CostLe.of_sh 3 6).add
          (CostLe.of_step1.add ((CostLe.of_stepk 2).add (CostLe.of_step1.add ((CostLe.of_sh 1 2).add
            (((CostLe.of_stepk 5).add hcmC).add (CostLe.of_step (s := 6) (b := 16) (h := 25)))))))))).poly_mono [sLen]
          (q1 := 0 + (0 + 0 + (0 + (0 + (0 + (0 + (0 + (0 + 0 + 0)))))))) (q2 := 0)
          (s1 := 1 + (4 + (40 * nv 0 + 10) + (3 + (1 + (2 + (1 + (1 + (5 + (54 * nv 0 + 20) + 6))))))))
          (s2 := 94 * nv 0 + 120)
          (b1 := 0 + (0 + 0 + (0 + (0 + (0 + (0 + (0 + (0 + 13 * nv 0 + 16))))))))
          (b2 := 13 * nv 0 + 20)
          (h1 := 0 + (0 + (32 * nv 0 + 12) + (6 + (0 + (0 + (0 + (2 + (0 + (62 * nv 0 + 16) + 25))))))))
          (h2 := 94 * nv 0 + 140)
        exact hC.mono (Nat.le_refl 0) (Nat.add_le_add_right (Nat.mul_le_mul_left 94 hSLe) 120)
          (Nat.add_le_add_right (Nat.mul_le_mul_left 13 hSLe) 20)
          (Nat.add_le_add_right (Nat.mul_le_mul_left 94 hSLe) 140)
  | none =>
    refine EvalOk.peel_prefix (n := 3) (cPre := { steps := 3, heap := 6 }) rfl (EvalOk.ifTrue_false rfl ?_)
    refine EvalOk.peel_prefix (n := 1) (cPre := { steps := 1 }) rfl ?_
    rcases eval_gdhFindRespSessFn (oracleSem := oracleSem) cfg S b
      vs.stA.st1.sim.base.respSessions sid hfR with ⟨ef2, cf2, hEv2, hef20, hcf2S, hcf2B, hcf2Q, hcf2H⟩
    have hcf2C : CostLe cf2 0 (40 * rLen + 10) 0 (32 * rLen + 12) :=
      ⟨Nat.le_of_eq hcf2Q, hcf2S, Nat.le_of_eq hcf2B, hcf2H⟩
    refine evalOk_seq_call_pure (gdhFProg_get_findSessBySid cfg S b) rfl hEv2 ?_
    rw [hef20]
    cases hFind2Eq : vs.stA.st1.sim.base.respSessions.find? (fun r => r.sid == sid) with
    | none =>
      refine EvalOk.peel_prefix (n := 2) (cPre := { steps := 2, heap := 4 }) rfl (EvalOk.ifTrue_false rfl ?_)
      rcases eval_mkGdhNone (t1 := 8) (t2 := 9) (by decide) (by decide) (by decide) rfl with
        ⟨e7, c7, hNone, h70, hc7⟩
      refine EvalOk.of_evalPureBlock hNone
        ⟨h70, hSt, by simp only [fcost_add_q, hcf1C.q_eq_zero, hcf2C.q_eq_zero, hc7.q_eq_zero],
         fun hInv => ⟨hInv, trivial⟩, ?_⟩
      have hC := (CostLe.of_step1.add (((CostLe.of_stepk 4).add hcf1C).add ((CostLe.of_sh 3 6).add
        (CostLe.of_step1.add (CostLe.of_step1.add (((CostLe.of_stepk 4).add hcf2C).add
          ((CostLe.of_sh 2 4).add (CostLe.of_step1.add hc7)))))))).poly_mono [sLen, rLen]
        (q1 := 0 + (0 + 0 + (0 + (0 + (0 + (0 + 0 + (0 + (0 + 0)))))))) (q2 := 0)
        (s1 := 1 + (4 + (40 * nv 0 + 10) + (3 + (1 + (1 + (4 + (40 * nv 1 + 10) + (2 + (1 + 6))))))))
        (s2 := 94 * nv 0 + 94 * nv 1 + 120)
        (b1 := 0 + (0 + 0 + (0 + (0 + (0 + (0 + 0 + (0 + (0 + 0)))))))) (b2 := 0)
        (h1 := 0 + (0 + (32 * nv 0 + 12) + (6 + (0 + (0 + (0 + (32 * nv 1 + 12) + (4 + (0 + 12))))))))
        (h2 := 94 * nv 0 + 94 * nv 1 + 140)
      exact hC.mono (Nat.le_refl 0) (Nat.add_le_add_right (sess_mul_sum_le hSt.sessSumLen 94) 120)
        (Nat.zero_le _) (Nat.add_le_add_right (sess_mul_sum_le hSt.sessSumLen 94) 140)
    | some r =>
      have hMem := List.mem_of_find?_eq_some hFind2Eq
      refine EvalOk.peel_prefix (n := 2) (cPre := { steps := 2, heap := 4 }) rfl (EvalOk.ifTrue_true rfl ?_)
      refine EvalOk.peel_prefix (n := 2) (cPre := { steps := 2 }) rfl ?_
      cases hT : r.tested with
      | true =>
        simp only [hT, ↓reduceIte]
        rcases eval_mkGdhNone (t1 := 8) (t2 := 9) (by decide) (by decide) (by decide) rfl with
          ⟨e8, c8, hNone, h80, hc8⟩
        refine EvalOk.ifTrue_true (by simp only [Function.update_self, respSessToFVal, hT])
          (EvalOk.of_evalPureBlock hNone ?_)
        refine ⟨h80, hSt, by simp only [fcost_add_q, hcf1C.q_eq_zero, hcf2C.q_eq_zero, hc8.q_eq_zero],
          fun hInv => ⟨hInv, trivial⟩, ?_⟩
        have hC := (CostLe.of_step1.add (((CostLe.of_stepk 4).add hcf1C).add ((CostLe.of_sh 3 6).add
          (CostLe.of_step1.add (CostLe.of_step1.add (((CostLe.of_stepk 4).add hcf2C).add
            ((CostLe.of_sh 2 4).add (CostLe.of_step1.add ((CostLe.of_stepk 2).add
              (CostLe.of_step1.add hc8)))))))))).poly_mono [sLen, rLen]
          (q1 := 0 + (0 + 0 + (0 + (0 + (0 + (0 + 0 + (0 + (0 + (0 + (0 + 0)))))))))) (q2 := 0)
          (s1 := 1 + (4 + (40 * nv 0 + 10) + (3 + (1 + (1 + (4 + (40 * nv 1 + 10) + (2 + (1 + (2 + (1 + 6))))))))))
          (s2 := 94 * nv 0 + 94 * nv 1 + 120)
          (b1 := 0 + (0 + 0 + (0 + (0 + (0 + (0 + 0 + (0 + (0 + (0 + (0 + 0)))))))))) (b2 := 0)
          (h1 := 0 + (0 + (32 * nv 0 + 12) + (6 + (0 + (0 + (0 + (32 * nv 1 + 12) + (4 + (0 + (0 + (0 + 12))))))))))
          (h2 := 94 * nv 0 + 94 * nv 1 + 140)
        exact hC.mono (Nat.le_refl 0) (Nat.add_le_add_right (sess_mul_sum_le hSt.sessSumLen 94) 120)
          (Nat.zero_le _) (Nat.add_le_add_right (sess_mul_sum_le hSt.sessSumLen 94) 140)
      | false =>
        simp only [hT, Bool.false_eq_true, ↓reduceIte]
        refine EvalOk.ifTrue_false (by simp only [Function.update_self, respSessToFVal, hT]) ?_
        refine EvalOk.peel_prefix (n := 1) (cPre := { steps := 1, heap := 2 }) rfl ?_
        let rs' := vs.stA.st1.sim.base.respSessions.map fun x => if x.sid == sid then { x with revealed := true } else x
        rcases eval_gdhMapMarkRespSessFn (oracleSem := oracleSem) cfg S b
          vs.stA.st1.sim.base.respSessions sid false hfR with ⟨em, cm, hEvM, hem0, hcmS, hcmB, hcmQ, hcmH⟩
        have hcmC : CostLe cm 0 (54 * rLen + 20) (13 * rLen) (62 * rLen + 16) :=
          ⟨Nat.le_of_eq hcmQ, hcmS, hcmB, hcmH⟩
        refine evalOk_seq_call_pure (gdhFProg_get_mapMarkSess cfg S b) rfl hEvM ?_
        rw [hem0]
        let vs' : GdhVMState S := { vs with stA := { vs.stA with st1 := { vs.stA.st1 with
          sim := { vs.stA.st1.sim with base := { vs.stA.st1.sim.base with respSessions := rs' } } } } }
        have hLen : rs'.length = rLen := List.length_map _
        have hRK := markResp_respKeys vs.stA.st1.sim.base.respSessions
          (fun x => if x.sid == sid then { x with revealed := true } else x)
          (fun x => by split <;> rfl) hSt.respKeys
        have hSum' : vs.stA.st1.sim.base.sessions.length + rs'.length ≤ mOn := by
          rw [hLen]; exact hSt.sessSumLen
        have hFg' : vs'.fgSessL.length ≤ vs.stA.st1.sim.base.sessions.length + rs'.length := by
          dsimp only [vs']; rw [hLen]; exact hSt.fgSessLen
        have hSt' : GdhVMStructInv S mOn mOff vs' :=
          { hSt with respKeys := hRK, sessSumLen := hSum', fgSessLen := hFg' }
        refine EvalOk.of_evalPureBlock (c := { steps := 6, bulk := 16, heap := 25 }) rfl ?_
        refine ⟨rfl, hSt', by simp only [fcost_add_q, hcf1C.q_eq_zero, hcf2C.q_eq_zero, hcmC.q_eq_zero], ?_, ?_⟩
        · intro maxB hInv
          rcases hInv.respBytes r hMem with ⟨_, _, _, _, _, _, _, hR1, hR2, hR3, _, _, _⟩
          exact ⟨{ hInv with
              respKeys := hRK, sessSumLen := hSt'.sessSumLen, fgSessLen := hSt'.fgSessLen,
              respBytes := fun x hx => by
                rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
                by_cases hEq : (q.sid == sid) = true <;> simp only [hEq, ↓reduceIte, Bool.false_eq_true] <;> exact hInv.respBytes q hq },
            ⟨hR1, hR2, hR3⟩⟩
        · have hC := (CostLe.of_step1.add (((CostLe.of_stepk 4).add hcf1C).add ((CostLe.of_sh 3 6).add
            (CostLe.of_step1.add (CostLe.of_step1.add (((CostLe.of_stepk 4).add hcf2C).add
              ((CostLe.of_sh 2 4).add (CostLe.of_step1.add ((CostLe.of_stepk 2).add (CostLe.of_step1.add
                ((CostLe.of_sh 1 2).add (((CostLe.of_stepk 5).add hcmC).add
                  (CostLe.of_step (s := 6) (b := 16) (h := 25)))))))))))))).poly_mono [sLen, rLen]
            (q1 := 0 + (0 + 0 + (0 + (0 + (0 + (0 + 0 + (0 + (0 + (0 + (0 + (0 + (0 + 0 + 0)))))))))))) (q2 := 0)
            (s1 := 1 + (4 + (40 * nv 0 + 10) + (3 + (1 + (1 + (4 + (40 * nv 1 + 10) + (2 + (1 + (2 + (1 + (1 + (5 + (54 * nv 1 + 20) + 6))))))))))))
            (s2 := 94 * nv 0 + 94 * nv 1 + 120)
            (b1 := 0 + (0 + 0 + (0 + (0 + (0 + (0 + 0 + (0 + (0 + (0 + (0 + (0 + (0 + 13 * nv 1 + 16))))))))))))
            (b2 := 13 * nv 1 + 20)
            (h1 := 0 + (0 + (32 * nv 0 + 12) + (6 + (0 + (0 + (0 + (32 * nv 1 + 12) + (4 + (0 + (0 + (0 + (2 + (0 + (62 * nv 1 + 16) + 25))))))))))))
            (h2 := 94 * nv 0 + 94 * nv 1 + 140)
          exact hC.mono (Nat.le_refl 0) (Nat.add_le_add_right (sess_mul_sum_le hSt.sessSumLen 94) 120)
            (Nat.add_le_add_right (Nat.mul_le_mul_left 13 hRLe) 20)
            (Nat.add_le_add_right (sess_mul_sum_le hSt.sessSumLen 94) 140)

end SessHandlers

end

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalSessHandlers
