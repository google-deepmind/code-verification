/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigKeyHandlersEval -- proof-setup: allow-public-import
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPureHelpers
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigRoEval

/-!
# FunVM KeyInd `Sig` Session Query Handlers Evaluation (`TestSess`, `RevealSess`)

Symbolic evaluation (`EvalOk`) and invariant preservation (`SigVMStructInv` / `SigVMInv`
with `mOn → mOn + 1`) for `sigHandleTestSessFn` (`.testSession sid`) and
`sigHandleRevealSessFn` (`.revealSessionKey sid`).
-/

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigSessHandlersEval

public section

open _root_.SignalPqxdh (DRKey KeyIndInitiatorEntry KeyIndRespEntry KeyIndResponse
  QueryBudget SessionId Setup)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FCost FEnv FProg FStmt FVal
  OracleHandler evalFStmt mkCalleeEnv)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (drKeyToFVal optToFVal seqList)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg (keyIndRespToFVal mkRespNone
  sessionIdToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase (EvalOk
  evalPureBlock evalPurePrefix initSessToFVal respSessToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPureHelpers (evalFStmt_call_pure)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEntryEval (respBytesLe)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigProg (idSigFindSessBySid
  idSigMapMarkSess sigFProg sigHandleRevealSessFn sigHandleTestSessFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigEvalBase (EnvAgrees SigVMInv SigVMState
  SigVMStructInv envAgrees_mkCalleeEnv evalOk_block evalOk_peel linLe_sound ls nat_le_ble
  sigFProg_get_findSessBySid sigFProg_get_mapMarkSess sigFProg_get_revList sigFProg_get_sidEq
  sigVMStateToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigListEval (eval_sigFindSessBySidFn
  eval_sigMapMarkSessFn_gen fcost_add_bulk_eq fcost_add_heap_eq fcost_add_q_eq fcost_add_steps_eq)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigRoEval (evalOk_seq_pureStmt)

variable {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}

/-! ## Shared Helpers -/

private theorem initSess_enc_spec {S : Setup} (s : KeyIndInitiatorEntry S) :
    ∃ vs : List FVal, vs.length = 13 ∧ initSessToFVal s = .tuple vs ∧
      vs[0]? = some (sessionIdToFVal s.sid) ∧ vs[8]? = some (.bool s.fresh) ∧
      vs[9]? = some (drKeyToFVal s.drKeyReal) ∧ vs[10]? = some (drKeyToFVal s.drKeyRand) ∧
      vs[11]? = some (.bool s.tested) ∧ vs[12]? = some (.bool s.revealed) ∧
      .tuple (vs.set 11 (.bool true)) = initSessToFVal { s with tested := true } ∧
      .tuple (vs.set 12 (.bool true)) = initSessToFVal { s with revealed := true } :=
  ⟨[sessionIdToFVal s.sid, .bytes s.peerIkPk, .bytes s.peerSpkPk, optToFVal .bytes s.peerOpkPk?,
    .bytes s.peerPqspkPk, .bytes s.hdr.ikAPk, .bytes s.hdr.ekAPk, .bytes s.hdr.kemCt,
    .bool s.fresh, drKeyToFVal s.drKeyReal, drKeyToFVal s.drKeyRand, .bool s.tested,
    .bool s.revealed], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem respSess_enc_spec {S : Setup} (r : KeyIndRespEntry S) :
    ∃ vs : List FVal, vs.length = 13 ∧ respSessToFVal r = .tuple vs ∧
      vs[0]? = some (sessionIdToFVal r.sid) ∧ vs[8]? = some (.bool r.senderHonest) ∧
      vs[9]? = some (drKeyToFVal r.drKeyReal) ∧ vs[10]? = some (drKeyToFVal r.drKeyRand) ∧
      vs[11]? = some (.bool r.tested) ∧ vs[12]? = some (.bool r.revealed) ∧
      .tuple (vs.set 11 (.bool true)) = respSessToFVal { r with tested := true } ∧
      .tuple (vs.set 12 (.bool true)) = respSessToFVal { r with revealed := true } :=
  ⟨[sessionIdToFVal r.sid, .bytes r.respIkPk, .bytes r.spkPk, optToFVal .bytes r.opkPk?,
    .bytes r.pqspkPk, .bytes r.hdr.ikAPk, .bytes r.hdr.ekAPk, .bytes r.hdr.kemCt,
    .bool r.senderHonest, drKeyToFVal r.drKeyReal, drKeyToFVal r.drKeyRand, .bool r.tested,
    .bool r.revealed], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem map_initSess_sid_eq {S : Setup} (xs : List (KeyIndInitiatorEntry S))
    (sid : SessionId S) (isTest : Bool) :
    (xs.map fun s => if s.sid == sid then
        (if isTest then { s with tested := true } else { s with revealed := true }) else s).map (·.sid) =
      xs.map (·.sid) := by
  simp only [List.map_map]; apply List.map_congr_left
  intro s _; dsimp only [Function.comp]; split <;> [split <;> rfl; rfl]

private theorem map_respSess_sid_eq {S : Setup} (xs : List (KeyIndRespEntry S))
    (sid : SessionId S) (isTest : Bool) :
    (xs.map fun r => if r.sid == sid then
        (if isTest then { r with tested := true } else { r with revealed := true }) else r).map (·.sid) =
      xs.map (·.sid) := by
  simp only [List.map_map]; apply List.map_congr_left
  intro r _; dsimp only [Function.comp]; split <;> [split <;> rfl; rfl]

private theorem sigMarkInitSess_struct {S : Setup} {mOn mOff : Nat}
    (vs : SigVMState S) (hSt : SigVMStructInv S mOn mOff vs) (sid : SessionId S) (isTest : Bool) :
    let ss' := vs.st.inner.fg.base.sessions.map fun s =>
      if s.sid == sid then (if isTest then { s with tested := true } else { s with revealed := true }) else s
    let base' := { vs.st.inner.fg.base with sessions := ss' }
    let vs' : SigVMState S := { vs with
      st := { vs.st with inner := { vs.st.inner with fg := { vs.st.inner.fg with base := base' } } } }
    SigVMStructInv S (mOn + 1) mOff vs' :=
  { hSt.mono (Nat.le_succ mOn) (Nat.le_refl mOff) with
    sess_nodup := by rw [map_initSess_sid_eq]; exact hSt.sess_nodup
    sess_len_on := by rw [List.length_map]; exact Nat.le_succ_of_le hSt.sess_len_on }

private theorem sigMarkRespSess_struct {S : Setup} {mOn mOff : Nat}
    (vs : SigVMState S) (hSt : SigVMStructInv S mOn mOff vs) (sid : SessionId S) (isTest : Bool) :
    let rs' := vs.st.inner.fg.base.respSessions.map fun r =>
      if r.sid == sid then (if isTest then { r with tested := true } else { r with revealed := true }) else r
    let base' := { vs.st.inner.fg.base with respSessions := rs' }
    let vs' : SigVMState S := { vs with
      st := { vs.st with inner := { vs.st.inner with fg := { vs.st.inner.fg with base := base' } } } }
    SigVMStructInv S (mOn + 1) mOff vs' :=
  { hSt.mono (Nat.le_succ mOn) (Nat.le_refl mOff) with
    resp_nodup := by rw [map_respSess_sid_eq]; exact hSt.resp_nodup
    resp_len_on := by rw [List.length_map]; exact Nat.le_succ_of_le hSt.resp_len_on }

private theorem drKey_respBytes_if {maxB : Nat} (secb : Bool) (k1 k2 : DRKey)
    (h1 : k1.rootKey.length ≤ maxB ∧ k1.chainKey.length ≤ maxB ∧ k1.pqrKey.length ≤ maxB)
    (h2 : k2.rootKey.length ≤ maxB ∧ k2.chainKey.length ≤ maxB ∧ k2.pqrKey.length ≤ maxB) :
    respBytesLe maxB (.drKeyResp (if secb then k1 else k2)) := by
  cases secb; exact h2; exact h1

/-! ## 1. `sigHandleTestSessFn` -/

@[expose] def sigHandleTestSessSpec {S : Setup} (vs : SigVMState S) (sid : SessionId S) :
    OracleComp (unifSpec + W) (SigVMState S × KeyIndResponse) :=
  match vs.st.inner.fg.base.sessions.find? (fun e => e.sid == sid) with
  | some e =>
    if e.fresh && !e.tested && !e.revealed then
      let ss' := vs.st.inner.fg.base.sessions.map fun s =>
        if s.sid == sid then { s with tested := true } else s
      let base' := { vs.st.inner.fg.base with sessions := ss' }
      let vs' : SigVMState S := { vs with
        st := { vs.st with inner := { vs.st.inner with fg := { vs.st.inner.fg with base := base' } } } }
      pure (vs', .drKeyResp (if vs.st.inner.fg.base.secb then e.drKeyReal else e.drKeyRand))
    else
      pure (vs, .noneResp)
  | none =>
    match vs.st.inner.fg.base.respSessions.find? (fun r => r.sid == sid) with
    | some r =>
      if r.senderHonest && !r.tested && !r.revealed then
        let rs' := vs.st.inner.fg.base.respSessions.map fun x =>
          if x.sid == sid then { x with tested := true } else x
        let base' := { vs.st.inner.fg.base with respSessions := rs' }
        let vs' : SigVMState S := { vs with
          st := { vs.st with inner := { vs.st.inner with fg := { vs.st.inner.fg with base := base' } } } }
        pure (vs', .drKeyResp (if vs.st.inner.fg.base.secb then r.drKeyReal else r.drKeyRand))
      else
        pure (vs, .noneResp)
    | none => pure (vs, .noneResp)

private def testSessHitStmt (slot : Nat) : FStmt := seqList [
  .getPay 3 3, .getField 7 3 8, .getField 8 3 11, .boolNot 8 8, .ifTrue 7 (.mov 7 8) .skip,
  .getField 8 3 12, .boolNot 8 8, .ifTrue 7 (.mov 7 8) .skip,
  .ifTrue 7 (seqList [.constBool 9 true, .call 2 idSigMapMarkSess [2, 1, 9], .setField 0 0 slot 2,
    .getField 10 0 0, .ifTrue 10 (.getField 11 3 9) (.getField 11 3 10), .mkTag 11 8 11,
    .mkTuple 0 [0, 11]])
    (mkRespNone 0 0 12 13) ]

private def testSessElseStmt : FStmt := seqList [
  .getField 2 0 5, .call 3 idSigFindSessBySid [2, 1], .getTag 4 3, .natOp 6 .eq 4 5,
  .ifTrue 6 (testSessHitStmt 5) (mkRespNone 0 0 12 13) ]

private theorem eval_testSessHit_gen {S : Setup} {α : Type}
    (tO : Nat) (b : QueryBudget) {fuel' : Nat} (slot : Nat)
    (sidOf : α → SessionId S) (enc : α → FVal) (mark : Bool → α → α)
    (freshOf testedOf revealedOf : α → Bool) (realOf randOf : α → DRKey)
    (hEnc : ∀ x, ∃ vs : List FVal, vs.length = 13 ∧ enc x = .tuple vs ∧
      vs[0]? = some (sessionIdToFVal (sidOf x)) ∧ vs[8]? = some (.bool (freshOf x)) ∧
      vs[9]? = some (drKeyToFVal (realOf x)) ∧ vs[10]? = some (drKeyToFVal (randOf x)) ∧
      vs[11]? = some (.bool (testedOf x)) ∧ vs[12]? = some (.bool (revealedOf x)) ∧
      .tuple (vs.set 11 (.bool true)) = enc (mark true x) ∧
      .tuple (vs.set 12 (.bool true)) = enc (mark false x))
    (vs vsMarked : SigVMState S) (xs : List α) (x : α) (sid : SessionId S)
    (hFuel : xs.length + 1 ≤ fuel')
    (hSec : vsMarked.st.inner.fg.base.secb = vs.st.inner.fg.base.secb)
    (hSet : ∀ (v : List FVal), sigVMStateToFVal vs = .tuple v →
      slot < v.length ∧
      FVal.tuple (v.set slot (.list ((xs.map fun y => if sidOf y == sid then mark true y else y).map enc))) =
        sigVMStateToFVal vsMarked)
    {env : FEnv} (hA : EnvAgrees env [(0, sigVMStateToFVal vs), (1, sessionIdToFVal sid),
      (2, .list (xs.map enc)), (3, .tagged 1 (enc x))]) :
    let ok := freshOf x && !testedOf x && !revealedOf x
    let rOut : SigVMState S × KeyIndResponse :=
      if ok then (vsMarked, .drKeyResp (if vs.st.inner.fg.base.secb then realOf x else randOf x))
      else (vs, .noneResp)
    EvalOk oracleSem (sigFProg tO S b) (fuel' + 1) (testSessHitStmt slot) env (pure rOut)
      (fun r e' c =>
        r = rOut ∧ e' 0 = .tuple [sigVMStateToFVal r.1, keyIndRespToFVal r.2] ∧
        c.q = 0 ∧ c.steps ≤ 50 * xs.length + 50 ∧
        c.bulk ≤ 13 * xs.length + 20 ∧ c.heap ≤ 64 * xs.length + 60) := by
  obtain ⟨vsX, _, hEncX, _, hX8, hX9, hX10, hX11, hX12, _, _⟩ := hEnc x
  have hCheck : ∃ e1 c1, evalPurePrefix 8 (testSessHitStmt slot) env {} =
      some (.ifTrue 7 (seqList [.constBool 9 true, .call 2 idSigMapMarkSess [2, 1, 9],
        .setField 0 0 slot 2, .getField 10 0 0, .ifTrue 10 (.getField 11 3 9) (.getField 11 3 10),
        .mkTag 11 8 11, .mkTuple 0 [0, 11]]) (mkRespNone 0 0 12 13), e1, c1) ∧
      EnvAgrees e1 [(0, sigVMStateToFVal vs), (1, sessionIdToFVal sid),
        (2, .list (xs.map enc)), (3, enc x), (7, .bool (freshOf x && !testedOf x && !revealedOf x))] ∧
      c1.q = 0 ∧ c1.steps ≤ 12 ∧ c1.bulk = 0 ∧ c1.heap ≤ 4 := by
    have h0 := hA.get 0 rfl; have h1 := hA.get 1 rfl; have h2 := hA.get 2 rfl; have h3 := hA.get 3 rfl
    cases hFr : freshOf x <;> cases hTe : testedOf x <;> cases hRe : revealedOf x <;>
    · simp only [testSessHitStmt, seqList, evalPurePrefix, evalPureBlock, FunVM.Syntax.evalPureAtom,
        h3, hEncX, hX8, hX11, hX12, hFr, hTe, hRe, Function.update,
        Nat.reduceEqDiff, dite_true, dite_false, Option.map]
      exact ⟨_, _, rfl,
        .cons (by simp [h0]) (.cons (by simp [h1]) (.cons (by simp [h2]) (.cons (by simp) (.cons (by simp) .nil)))),
        rfl, nat_le_ble rfl, rfl, nat_le_ble rfl⟩
  rcases hCheck with ⟨e1, c1, hPre1, hA1, hc1q, hc1s, hc1b, hc1h⟩
  refine EvalOk.peel_prefix hPre1 ?_
  cases hOk : (freshOf x && !testedOf x && !revealedOf x) with
  | false =>
    refine EvalOk.ifTrue_false (by rw [hA1.get 7 rfl, hOk])
      (evalOk_block hA1 rfl rfl fun e2 hA2 => by
        simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq,
          hc1q, hc1b, Nat.zero_add, Nat.add_zero]
        exact ⟨trivial, by simpa [hOk, keyIndRespToFVal] using hA2.get 0 rfl, trivial,
          Nat.le_trans (Nat.add_le_add_right hc1s 6) (Nat.le_trans (nat_le_ble rfl) (Nat.le_add_left _ _)),
          Nat.zero_le _,
          Nat.le_trans (Nat.add_le_add_right hc1h 8) (Nat.le_trans (nat_le_ble rfl) (Nat.le_add_left _ _))⟩)
  | true =>
    refine EvalOk.ifTrue_true (by rw [hA1.get 7 rfl, hOk]) (evalOk_peel (n := 1) hA1 rfl fun e2 hA2 => ?_)
    have hEncM : ∀ y, ∃ vsY : List FVal, vsY.length = 13 ∧ enc y = .tuple vsY ∧
        vsY[0]? = some (sessionIdToFVal (sidOf y)) ∧
        .tuple (vsY.set 11 (.bool true)) = enc (mark true y) ∧
        .tuple (vsY.set 12 (.bool true)) = enc (mark false y) := fun y =>
      let ⟨vsY, hL, hE, h0', _, _, _, _, _, h11, h12⟩ := hEnc y; ⟨vsY, hL, hE, h0', h11, h12⟩
    obtain ⟨eM, cM, hMBody, hM0, hMQ, hMBulk, hMSteps, hMHeap⟩ :=
      eval_sigMapMarkSessFn_gen (oracleSem := oracleSem) (sigFProg_get_sidEq tO S b)
        (sigFProg_get_revList tO S b) sidOf enc mark hEncM xs sid true hFuel
    refine evalOk_seq_pureStmt (evalFStmt_call_pure (sigFProg_get_mapMarkSess tO S b) rfl
      (by simp only [List.map, hA2.get 2 rfl, hA2.get 1 rfl, hA2.get 9 rfl]; exact hMBody)) ?_
    obtain ⟨vSt, hVSt, hVLen⟩ : ∃ vSt : List FVal, sigVMStateToFVal vs = .tuple vSt ∧ vSt.length = 20 := ⟨_, rfl, rfl⟩
    obtain ⟨hSlotLt, hSetEq⟩ := hSet vSt hVSt
    have hSlot20 : slot < 20 := hVLen ▸ hSlotLt
    obtain ⟨vMk, hVMk, hVMk0⟩ : ∃ vMk : List FVal, sigVMStateToFVal vsMarked = .tuple vMk ∧ vMk[0]? = some (.bool vs.st.inner.fg.base.secb) :=
      ⟨_, rfl, by simp [hSec]⟩
    have hSetMk : FVal.tuple (vSt.set slot (eM 0)) = .tuple vMk := by rw [hM0, hSetEq, hVMk]
    have hTail : ∃ e3 c3, evalPureBlock (seqList [
        .setField 0 0 slot 2, .getField 10 0 0, .ifTrue 10 (.getField 11 3 9) (.getField 11 3 10),
        .mkTag 11 8 11, .mkTuple 0 [0, 11]]) (Function.update e2 2 (eM 0)) = some (e3, c3) ∧
        e3 0 = .tuple [sigVMStateToFVal vsMarked,
          keyIndRespToFVal (.drKeyResp (if vs.st.inner.fg.base.secb then realOf x else randOf x))] ∧
        c3.q = 0 ∧ c3.steps = 8 ∧ c3.bulk = 20 ∧ c3.heap = 29 := by
      have he20 := hA2.get 0 rfl; have he23 := hA2.get 3 rfl
      cases hSb : vs.st.inner.fg.base.secb <;>
      · simp only [seqList, evalPureBlock, FunVM.Syntax.evalPureAtom, Function.update,
          he20, he23, hVSt, hVLen, hSlot20, hSetMk, hVMk, hVMk0, hSb, hEncX, hX9, hX10,
          List.map, Nat.reduceEqDiff, dite_true, dite_false, ite_true, Option.map]
        exact ⟨_, _, rfl, by simp [keyIndRespToFVal], rfl, rfl, rfl, rfl⟩
    rcases hTail with ⟨e3, c3, hTailB, he30, hc3q, hc3s, hc3b, hc3h⟩
    refine EvalOk.of_evalPureBlock hTailB ?_
    simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq,
      hc1q, hMQ, hc3q, hc1b, hc3b, hc3s, hc3h, Nat.zero_add, Nat.add_zero]
    exact ⟨trivial, by simpa [hOk] using he30, trivial,
      Nat.le_trans (Nat.add_le_add hc1s (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left hMSteps 5) 8) 1) 1))
        (linLe_sound [xs.length] (12 + (1 + (1 + (5 + (ls 50 0 + 16) + 8)))) (ls 50 0 + 50) rfl),
      Nat.add_le_add_right hMBulk 20,
      Nat.le_trans (Nat.add_le_add hc1h (Nat.add_le_add_left (Nat.add_le_add_right hMHeap 29) 2))
        (linLe_sound [xs.length] (4 + (2 + (ls 64 0 + 8 + 29))) (ls 64 0 + 60) rfl)⟩

theorem eval_sigHandleTestSessFn {S : Setup}
    (tO : Nat) (b : QueryBudget) {mOn mOff fuel : Nat}
    (hFuel : mOn + 2 ≤ fuel)
    (vs : SigVMState S) (hSt : SigVMStructInv S mOn mOff vs) (sid : SessionId S) :
    EvalOk oracleSem (sigFProg tO S b) fuel sigHandleTestSessFn.body
      (mkCalleeEnv [sigVMStateToFVal vs, sessionIdToFVal sid])
      (sigHandleTestSessSpec (W := W) vs sid)
      (fun r e' c =>
        e' 0 = .tuple [sigVMStateToFVal r.1, keyIndRespToFVal r.2] ∧
        r.1.st.inner.targetParty = vs.st.inner.targetParty ∧
        r.1.st.inner.signBudget = vs.st.inner.signBudget ∧
        SigVMStructInv S (mOn + 1) mOff r.1 ∧
        c.q = 0 ∧
        c.steps ≤ 130 * mOn + 100 ∧
        c.bulk ≤ 13 * mOn + 24 ∧
        c.heap ≤ 128 * mOn + 100 ∧
        (∀ {maxB : Nat}, SigVMInv S mOn mOff maxB vs →
          SigVMInv S (mOn + 1) mOff maxB r.1 ∧ respBytesLe maxB r.2)) := by
  obtain ⟨fuel', rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_trans (Nat.le_add_left 1 1) (Nat.le_add_left 2 mOn)) hFuel)
  have hFuelInit : vs.st.inner.fg.base.sessions.length + 1 ≤ fuel' :=
    Nat.le_trans (Nat.succ_le_succ hSt.sess_len_on) (Nat.le_of_succ_le_succ hFuel)
  have hFuelResp : vs.st.inner.fg.base.respSessions.length + 1 ≤ fuel' :=
    Nat.le_trans (Nat.succ_le_succ hSt.resp_len_on) (Nat.le_of_succ_le_succ hFuel)
  dsimp only [sigHandleTestSessFn, seqList]
  refine evalOk_peel (n := 1) (envAgrees_mkCalleeEnv [sigVMStateToFVal vs, sessionIdToFVal sid]) rfl fun e1 hA1 => ?_
  obtain ⟨eF1, cF1, hF1Body, hF10, hF1Q, hF1B, hF1S, hF1H⟩ :=
    eval_sigFindSessBySidFn (oracleSem := oracleSem) (sigFProg_get_sidEq tO S b)
      (·.sid) initSessToFVal (fun s => let ⟨v, _, h1, h2, _⟩ := initSess_enc_spec s; ⟨v, h1, h2⟩)
      vs.st.inner.fg.base.sessions sid hFuelInit
  refine evalOk_seq_pureStmt (evalFStmt_call_pure (sigFProg_get_findSessBySid tO S b) rfl
    (by simp only [List.map, hA1.get 2 rfl, hA1.get 1 rfl]; exact hF1Body)) ?_
  have hF1SM : cF1.steps ≤ 40 * mOn + 10 := Nat.le_trans hF1S (Nat.add_le_add_right (Nat.mul_le_mul_left 40 hSt.sess_len_on) 10)
  have hF1HM : cF1.heap ≤ 32 * mOn + 8 := Nat.le_trans hF1H (Nat.add_le_add_right (Nat.mul_le_mul_left 32 hSt.sess_len_on) 8)
  cases hFind1 : vs.st.inner.fg.base.sessions.find? (fun e => e.sid == sid) with
  | some e =>
    have hMemE : e ∈ vs.st.inner.fg.base.sessions := List.mem_of_find?_eq_some hFind1
    refine evalOk_peel (n := 3) ((hA1.update 3 (eF1 0)).rebind 3 (.tagged 1 (initSessToFVal e)) (by rw [Function.update_self, hF10, hFind1]; rfl)) rfl fun e3 hA3 =>
      EvalOk.ifTrue_true (hA3.get 6 rfl) ?_
    let ss' := vs.st.inner.fg.base.sessions.map fun s => if s.sid == sid then { s with tested := true } else s
    let vsM : SigVMState S := { vs with st := { vs.st with inner := { vs.st.inner with fg := { vs.st.inner.fg with base := { vs.st.inner.fg.base with sessions := ss' } } } } }
    have hSpec : sigHandleTestSessSpec (W := W) vs sid = pure (
        if e.fresh && !e.tested && !e.revealed then (vsM, .drKeyResp (if vs.st.inner.fg.base.secb then e.drKeyReal else e.drKeyRand)) else (vs, .noneResp)) := by
      cases hOk : (e.fresh && !e.tested && !e.revealed) <;> simp [sigHandleTestSessSpec, hFind1, hOk, vsM, ss']
    refine (eval_testSessHit_gen tO b 4 (·.sid) initSessToFVal
        (fun b s => if b then { s with tested := true } else { s with revealed := true })
        (·.fresh) (·.tested) (·.revealed) (·.drKeyReal) (·.drKeyRand)
        initSess_enc_spec vs vsM vs.st.inner.fg.base.sessions e sid hFuelInit rfl
        (fun v hv => by cases hv; exact ⟨nat_le_ble rfl, by simp [sigVMStateToFVal, vsM, ss', List.set]⟩)
        (.cons (hA3.get 0 rfl) (.cons (hA3.get 1 rfl) (.cons (hA3.get 2 rfl) (.cons (hA3.get 3 rfl) .nil))))).conseq hSpec.symm
      fun r e' cw ⟨hrEq, he'0, hqW, hsW, hbW, hhW⟩ => by
        have hsWM := Nat.le_trans hsW (Nat.add_le_add_right (Nat.mul_le_mul_left 50 hSt.sess_len_on) 50)
        have hbWM := Nat.le_trans hbW (Nat.add_le_add_right (Nat.mul_le_mul_left 13 hSt.sess_len_on) 20)
        have hhWM := Nat.le_trans hhW (Nat.add_le_add_right (Nat.mul_le_mul_left 64 hSt.sess_len_on) 60)
        simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq, hF1Q, hqW, hF1B, Nat.zero_add]
        refine ⟨he'0, by subst hrEq; cases (e.fresh && !e.tested && !e.revealed) <;> rfl,
          by subst hrEq; cases (e.fresh && !e.tested && !e.revealed) <;> rfl,
          by subst hrEq; cases (e.fresh && !e.tested && !e.revealed); exact hSt.mono (Nat.le_succ mOn) (Nat.le_refl mOff); exact sigMarkInitSess_struct vs hSt sid true,
          trivial,
          Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_left hF1SM 4) (Nat.add_le_add_left (Nat.add_le_add_left hsWM 1) 3)) 1)
            (linLe_sound [mOn] (1 + (4 + (ls 40 0 + 10) + (3 + (1 + (ls 50 0 + 50))))) (ls 130 0 + 100) rfl),
          Nat.le_trans hbWM (Nat.add_le_add_left (nat_le_ble rfl) _),
          Nat.le_trans (Nat.add_le_add hF1HM (Nat.add_le_add_left hhWM 6))
            (linLe_sound [mOn] (ls 32 0 + 8 + (6 + (ls 64 0 + 60))) (ls 128 0 + 100) rfl),
          fun hInv => by
            subst hrEq; cases (e.fresh && !e.tested && !e.revealed)
            · exact ⟨hInv.mono (Nat.le_succ mOn) (Nat.le_refl mOff), trivial⟩
            · have hB := hInv.sess_bytes e hMemE
              exact ⟨SigVMInv.ofStruct (sigMarkInitSess_struct vs hInv.toStruct sid true) hInv.roKey_le hInv.roVal_le hInv.fgL_bytes
                hInv.prin_bytes hInv.spk_bytes hInv.opk_bytes
                (fun s hs => by rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩; split <;> exact hInv.sess_bytes s0 hs0)
                hInv.resp_bytes hInv.seenKyber_lt hInv.advKeyPows_bytes hInv.targetPk_le hInv.forgery_bytes,
                drKey_respBytes_if vs.st.inner.fg.base.secb e.drKeyReal e.drKeyRand
                  ⟨hB.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.1⟩
                  ⟨hB.2.2.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩⟩
  | none =>
    refine evalOk_peel (n := 3) ((hA1.update 3 (eF1 0)).rebind 3 (.tagged 0 .unit) (by rw [Function.update_self, hF10, hFind1]; rfl)) rfl fun e3 hA3 =>
      EvalOk.ifTrue_false (hA3.get 6 rfl) (evalOk_peel (n := 1) hA3 rfl fun e4 hA4 => ?_)
    obtain ⟨eF2, cF2, hF2Body, hF20, hF2Q, hF2B, hF2S, hF2H⟩ :=
      eval_sigFindSessBySidFn (oracleSem := oracleSem) (sigFProg_get_sidEq tO S b)
        (·.sid) respSessToFVal (fun r => let ⟨v, _, h1, h2, _⟩ := respSess_enc_spec r; ⟨v, h1, h2⟩)
        vs.st.inner.fg.base.respSessions sid hFuelResp
    refine evalOk_seq_pureStmt (evalFStmt_call_pure (sigFProg_get_findSessBySid tO S b) rfl
      (by simp only [List.map, hA4.get 2 rfl, hA4.get 1 rfl]; exact hF2Body)) ?_
    have hF2SM : cF2.steps ≤ 40 * mOn + 10 := Nat.le_trans hF2S (Nat.add_le_add_right (Nat.mul_le_mul_left 40 hSt.resp_len_on) 10)
    have hF2HM : cF2.heap ≤ 32 * mOn + 8 := Nat.le_trans hF2H (Nat.add_le_add_right (Nat.mul_le_mul_left 32 hSt.resp_len_on) 8)
    cases hFind2 : vs.st.inner.fg.base.respSessions.find? (fun r => r.sid == sid) with
    | none =>
      refine evalOk_peel (n := 2) ((hA4.update 3 (eF2 0)).rebind 3 (.tagged 0 .unit) (by rw [Function.update_self, hF20, hFind2]; rfl)) rfl fun e6 hA6 =>
        EvalOk.ifTrue_false (hA6.get 6 rfl) (evalOk_block hA6 rfl (by dsimp only [sigHandleTestSessSpec]; rw [hFind1, hFind2]) fun e7 hA7 => by
          simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq, hF1Q, hF2Q, hF1B, hF2B, Nat.zero_add, Nat.add_zero]
          exact ⟨hA7.get 0 rfl, trivial, trivial, hSt.mono (Nat.le_succ mOn) (Nat.le_refl mOff), trivial,
            Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_left hF1SM 4)
                (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left hF2SM 4) 8) 1) 1) 3)) 1)
              (linLe_sound [mOn] (1 + (4 + (ls 40 0 + 10) + (3 + (1 + (1 + (4 + (ls 40 0 + 10) + 8)))))) (ls 130 0 + 100) rfl),
            Nat.zero_le _,
            Nat.le_trans (Nat.add_le_add hF1HM (Nat.add_le_add_left (Nat.add_le_add_right hF2HM 12) 6))
              (linLe_sound [mOn] (ls 32 0 + 8 + (6 + (ls 32 0 + 8 + 12))) (ls 128 0 + 100) rfl),
            fun hInv => ⟨hInv.mono (Nat.le_succ mOn) (Nat.le_refl mOff), trivial⟩⟩)
    | some rr =>
      have hMemR : rr ∈ vs.st.inner.fg.base.respSessions := List.mem_of_find?_eq_some hFind2
      refine evalOk_peel (n := 2) ((hA4.update 3 (eF2 0)).rebind 3 (.tagged 1 (respSessToFVal rr)) (by rw [Function.update_self, hF20, hFind2]; rfl)) rfl fun e6 hA6 =>
        EvalOk.ifTrue_true (hA6.get 6 rfl) ?_
      let rs' := vs.st.inner.fg.base.respSessions.map fun x => if x.sid == sid then { x with tested := true } else x
      let vsM : SigVMState S := { vs with st := { vs.st with inner := { vs.st.inner with fg := { vs.st.inner.fg with base := { vs.st.inner.fg.base with respSessions := rs' } } } } }
      have hSpec : sigHandleTestSessSpec (W := W) vs sid = pure (
          if rr.senderHonest && !rr.tested && !rr.revealed then (vsM, .drKeyResp (if vs.st.inner.fg.base.secb then rr.drKeyReal else rr.drKeyRand)) else (vs, .noneResp)) := by
        cases hOk : (rr.senderHonest && !rr.tested && !rr.revealed) <;> simp [sigHandleTestSessSpec, hFind1, hFind2, hOk, vsM, rs']
      refine (eval_testSessHit_gen tO b 5 (·.sid) respSessToFVal
          (fun b x => if b then { x with tested := true } else { x with revealed := true })
          (·.senderHonest) (·.tested) (·.revealed) (·.drKeyReal) (·.drKeyRand)
          respSess_enc_spec vs vsM vs.st.inner.fg.base.respSessions rr sid hFuelResp rfl
          (fun v hv => by cases hv; exact ⟨nat_le_ble rfl, by simp [sigVMStateToFVal, vsM, rs', List.set]⟩)
          (.cons (hA6.get 0 rfl) (.cons (hA6.get 1 rfl) (.cons (hA6.get 2 rfl) (.cons (hA6.get 3 rfl) .nil))))).conseq hSpec.symm
        fun r e' cw ⟨hrEq, he'0, hqW, hsW, hbW, hhW⟩ => by
          have hsWM := Nat.le_trans hsW (Nat.add_le_add_right (Nat.mul_le_mul_left 50 hSt.resp_len_on) 50)
          have hbWM := Nat.le_trans hbW (Nat.add_le_add_right (Nat.mul_le_mul_left 13 hSt.resp_len_on) 20)
          have hhWM := Nat.le_trans hhW (Nat.add_le_add_right (Nat.mul_le_mul_left 64 hSt.resp_len_on) 60)
          simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq, hF1Q, hF2Q, hqW, hF1B, hF2B, Nat.zero_add]
          refine ⟨he'0, by subst hrEq; cases (rr.senderHonest && !rr.tested && !rr.revealed) <;> rfl,
            by subst hrEq; cases (rr.senderHonest && !rr.tested && !rr.revealed) <;> rfl,
            by subst hrEq; cases (rr.senderHonest && !rr.tested && !rr.revealed); exact hSt.mono (Nat.le_succ mOn) (Nat.le_refl mOff); exact sigMarkRespSess_struct vs hSt sid true,
            trivial,
            Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_left hF1SM 4)
                (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_left hF2SM 4)
                  (Nat.add_le_add_left (Nat.add_le_add_left hsWM 1) 2)) 1) 1) 3)) 1)
              (linLe_sound [mOn] (1 + (4 + (ls 40 0 + 10) + (3 + (1 + (1 + (4 + (ls 40 0 + 10) + (2 + (1 + (ls 50 0 + 50))))))))) (ls 130 0 + 100) rfl),
            Nat.le_trans hbWM (Nat.add_le_add_left (nat_le_ble rfl) _),
            Nat.le_trans (Nat.add_le_add hF1HM (Nat.add_le_add_left (Nat.add_le_add hF2HM (Nat.add_le_add_left hhWM 4)) 6))
              (linLe_sound [mOn] (ls 32 0 + 8 + (6 + (ls 32 0 + 8 + (4 + (ls 64 0 + 60))))) (ls 128 0 + 100) rfl),
            fun hInv => by
              subst hrEq; cases (rr.senderHonest && !rr.tested && !rr.revealed)
              · exact ⟨hInv.mono (Nat.le_succ mOn) (Nat.le_refl mOff), trivial⟩
              · have hB := hInv.resp_bytes rr hMemR
                exact ⟨SigVMInv.ofStruct (sigMarkRespSess_struct vs hInv.toStruct sid true) hInv.roKey_le hInv.roVal_le hInv.fgL_bytes
                  hInv.prin_bytes hInv.spk_bytes hInv.opk_bytes hInv.sess_bytes
                  (fun r hr => by rcases List.mem_map.mp hr with ⟨r0, hr0, rfl⟩; split <;> exact hInv.resp_bytes r0 hr0)
                  hInv.seenKyber_lt hInv.advKeyPows_bytes hInv.targetPk_le hInv.forgery_bytes,
                  drKey_respBytes_if vs.st.inner.fg.base.secb rr.drKeyReal rr.drKeyRand
                    ⟨hB.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.1⟩
                    ⟨hB.2.2.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩⟩

/-! ## 2. `sigHandleRevealSessFn` -/

@[expose] def sigHandleRevealSessSpec {S : Setup} (vs : SigVMState S) (sid : SessionId S) :
    OracleComp (unifSpec + W) (SigVMState S × KeyIndResponse) :=
  match vs.st.inner.fg.base.sessions.find? (fun e => e.sid == sid) with
  | some e =>
    if e.tested then pure (vs, .noneResp)
    else
      let ss' := vs.st.inner.fg.base.sessions.map fun s =>
        if s.sid == sid then { s with revealed := true } else s
      let base' := { vs.st.inner.fg.base with sessions := ss' }
      let vs' : SigVMState S := { vs with
        st := { vs.st with inner := { vs.st.inner with fg := { vs.st.inner.fg with base := base' } } } }
      pure (vs', .drKeyResp e.drKeyReal)
  | none =>
    match vs.st.inner.fg.base.respSessions.find? (fun r => r.sid == sid) with
    | some r =>
      if r.tested then pure (vs, .noneResp)
      else
        let rs' := vs.st.inner.fg.base.respSessions.map fun x =>
          if x.sid == sid then { x with revealed := true } else x
        let base' := { vs.st.inner.fg.base with respSessions := rs' }
        let vs' : SigVMState S := { vs with
          st := { vs.st with inner := { vs.st.inner with fg := { vs.st.inner.fg with base := base' } } } }
        pure (vs', .drKeyResp r.drKeyReal)
    | none => pure (vs, .noneResp)

private def revealSessHitStmt (slot : Nat) : FStmt := seqList [
  .getPay 3 3, .getField 7 3 11,
  .ifTrue 7 (mkRespNone 0 0 12 13) (seqList [.constBool 9 false,
    .call 2 idSigMapMarkSess [2, 1, 9], .setField 0 0 slot 2, .getField 11 3 9,
    .mkTag 11 8 11, .mkTuple 0 [0, 11]]) ]

private def revealSessElseStmt : FStmt := seqList [
  .getField 2 0 5, .call 3 idSigFindSessBySid [2, 1], .getTag 4 3, .natOp 6 .eq 4 5,
  .ifTrue 6 (revealSessHitStmt 5) (mkRespNone 0 0 12 13) ]

private theorem eval_revealSessHit_gen {S : Setup} {α : Type}
    (tO : Nat) (b : QueryBudget) {fuel' : Nat} (slot : Nat)
    (sidOf : α → SessionId S) (enc : α → FVal) (mark : Bool → α → α)
    (testedOf : α → Bool) (realOf : α → DRKey)
    (hEnc : ∀ x, ∃ vs : List FVal, vs.length = 13 ∧ enc x = .tuple vs ∧
      vs[0]? = some (sessionIdToFVal (sidOf x)) ∧ vs[9]? = some (drKeyToFVal (realOf x)) ∧
      vs[11]? = some (.bool (testedOf x)) ∧
      .tuple (vs.set 11 (.bool true)) = enc (mark true x) ∧
      .tuple (vs.set 12 (.bool true)) = enc (mark false x))
    (vs vsMarked : SigVMState S) (xs : List α) (x : α) (sid : SessionId S)
    (hFuel : xs.length + 1 ≤ fuel')
    (hSet : ∀ (v : List FVal), sigVMStateToFVal vs = .tuple v →
      slot < v.length ∧
      FVal.tuple (v.set slot (.list ((xs.map fun y => if sidOf y == sid then mark false y else y).map enc))) =
        sigVMStateToFVal vsMarked)
    {env : FEnv} (hA : EnvAgrees env [(0, sigVMStateToFVal vs), (1, sessionIdToFVal sid),
      (2, .list (xs.map enc)), (3, .tagged 1 (enc x))]) :
    let rOut : SigVMState S × KeyIndResponse :=
      if testedOf x then (vs, .noneResp) else (vsMarked, .drKeyResp (realOf x))
    EvalOk oracleSem (sigFProg tO S b) (fuel' + 1) (revealSessHitStmt slot) env (pure rOut)
      (fun r e' c =>
        r = rOut ∧ e' 0 = .tuple [sigVMStateToFVal r.1, keyIndRespToFVal r.2] ∧
        c.q = 0 ∧ c.steps ≤ 50 * xs.length + 50 ∧
        c.bulk ≤ 13 * xs.length + 20 ∧ c.heap ≤ 64 * xs.length + 60) := by
  obtain ⟨vsX, _, hEncX, _, hX9, hX11, _, _⟩ := hEnc x
  have hCheck : ∃ e1 c1, evalPurePrefix 2 (revealSessHitStmt slot) env {} =
      some (.ifTrue 7 (mkRespNone 0 0 12 13) (seqList [.constBool 9 false,
        .call 2 idSigMapMarkSess [2, 1, 9], .setField 0 0 slot 2, .getField 11 3 9,
        .mkTag 11 8 11, .mkTuple 0 [0, 11]]), e1, c1) ∧
      EnvAgrees e1 [(0, sigVMStateToFVal vs), (1, sessionIdToFVal sid),
        (2, .list (xs.map enc)), (3, enc x), (7, .bool (testedOf x))] ∧
      c1.q = 0 ∧ c1.steps = 2 ∧ c1.bulk = 0 ∧ c1.heap = 0 := by
    have h0 := hA.get 0 rfl; have h1 := hA.get 1 rfl; have h2 := hA.get 2 rfl; have h3 := hA.get 3 rfl
    refine ⟨_, { steps := 2 }, by simp only [revealSessHitStmt, seqList, evalPurePrefix, evalPureBlock, FunVM.Syntax.evalPureAtom, h3, hEncX, hX11, Function.update, dite_true, Option.map]; rfl,
      .cons (by simp [h0]) (.cons (by simp [h1]) (.cons (by simp [h2]) (.cons (by simp [hEncX]) (.cons (by simp) .nil)))),
      rfl, rfl, rfl, rfl⟩
  rcases hCheck with ⟨e1, c1, hPre1, hA1, hc1q, hc1s, hc1b, hc1h⟩
  refine EvalOk.peel_prefix hPre1 ?_
  cases hTe : testedOf x with
  | true =>
    refine EvalOk.ifTrue_true (by rw [hA1.get 7 rfl, hTe])
      (evalOk_block hA1 rfl rfl fun e2 hA2 => by
        simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq,
          hc1q, hc1s, hc1b, hc1h, Nat.zero_add, Nat.add_zero]
        exact ⟨trivial, by simpa [hTe, keyIndRespToFVal] using hA2.get 0 rfl, trivial,
          Nat.le_trans (nat_le_ble rfl) (Nat.le_add_left _ _), Nat.zero_le _,
          Nat.le_trans (nat_le_ble rfl) (Nat.le_add_left _ _)⟩)
  | false =>
    refine EvalOk.ifTrue_false (by rw [hA1.get 7 rfl, hTe]) (evalOk_peel (n := 1) hA1 rfl fun e2 hA2 => ?_)
    have hEncM : ∀ y, ∃ vsY : List FVal, vsY.length = 13 ∧ enc y = .tuple vsY ∧
        vsY[0]? = some (sessionIdToFVal (sidOf y)) ∧
        .tuple (vsY.set 11 (.bool true)) = enc (mark true y) ∧
        .tuple (vsY.set 12 (.bool true)) = enc (mark false y) := fun y =>
      let ⟨vsY, hL, hE, h0', _, _, h11, h12⟩ := hEnc y; ⟨vsY, hL, hE, h0', h11, h12⟩
    obtain ⟨eM, cM, hMBody, hM0, hMQ, hMBulk, hMSteps, hMHeap⟩ :=
      eval_sigMapMarkSessFn_gen (oracleSem := oracleSem) (sigFProg_get_sidEq tO S b)
        (sigFProg_get_revList tO S b) sidOf enc mark hEncM xs sid false hFuel
    refine evalOk_seq_pureStmt (evalFStmt_call_pure (sigFProg_get_mapMarkSess tO S b) rfl
      (by simp only [List.map, hA2.get 2 rfl, hA2.get 1 rfl, hA2.get 9 rfl]; exact hMBody)) ?_
    obtain ⟨vSt, hVSt, hVLen⟩ : ∃ vSt : List FVal, sigVMStateToFVal vs = .tuple vSt ∧ vSt.length = 20 := ⟨_, rfl, rfl⟩
    obtain ⟨hSlotLt, hSetEq⟩ := hSet vSt hVSt
    have hSlot20 : slot < 20 := hVLen ▸ hSlotLt
    have hSetMk : FVal.tuple (vSt.set slot (eM 0)) = sigVMStateToFVal vsMarked := by rw [hM0, hSetEq]
    have hTail : ∃ e3 c3, evalPureBlock (seqList [
        .setField 0 0 slot 2, .getField 11 3 9, .mkTag 11 8 11, .mkTuple 0 [0, 11]])
        (Function.update e2 2 (eM 0)) = some (e3, c3) ∧
        e3 0 = .tuple [sigVMStateToFVal vsMarked, keyIndRespToFVal (.drKeyResp (realOf x))] ∧
        c3.q = 0 ∧ c3.steps = 6 ∧ c3.bulk = 20 ∧ c3.heap = 29 := by
      have he20 := hA2.get 0 rfl; have he23 := hA2.get 3 rfl
      simp only [seqList, evalPureBlock, FunVM.Syntax.evalPureAtom, Function.update,
        he20, he23, hVSt, hVLen, hSlot20, hSetMk, hEncX, hX9, List.map,
        Nat.reduceEqDiff, dite_true, dite_false, ite_true, Option.map]
      exact ⟨_, _, rfl, by simp [keyIndRespToFVal], rfl, rfl, rfl, rfl⟩
    rcases hTail with ⟨e3, c3, hTailB, he30, hc3q, hc3s, hc3b, hc3h⟩
    refine EvalOk.of_evalPureBlock hTailB ?_
    simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq,
      hc1q, hMQ, hc3q, hc1b, hc3b, hc1s, hc3s, hc1h, hc3h, Nat.zero_add, Nat.add_zero]
    exact ⟨trivial, by simpa [hTe] using he30, trivial,
      Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left hMSteps 5) 6) 1) 1) 2)
        (linLe_sound [xs.length] (2 + (1 + (1 + (5 + (ls 50 0 + 16) + 6)))) (ls 50 0 + 50) rfl),
      Nat.add_le_add_right hMBulk 20,
      Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right hMHeap 29) 2)
        (linLe_sound [xs.length] (2 + (ls 64 0 + 8 + 29)) (ls 64 0 + 60) rfl)⟩

theorem eval_sigHandleRevealSessFn {S : Setup}
    (tO : Nat) (b : QueryBudget) {mOn mOff fuel : Nat}
    (hFuel : mOn + 2 ≤ fuel)
    (vs : SigVMState S) (hSt : SigVMStructInv S mOn mOff vs) (sid : SessionId S) :
    EvalOk oracleSem (sigFProg tO S b) fuel sigHandleRevealSessFn.body
      (mkCalleeEnv [sigVMStateToFVal vs, sessionIdToFVal sid])
      (sigHandleRevealSessSpec (W := W) vs sid)
      (fun r e' c =>
        e' 0 = .tuple [sigVMStateToFVal r.1, keyIndRespToFVal r.2] ∧
        r.1.st.inner.targetParty = vs.st.inner.targetParty ∧
        r.1.st.inner.signBudget = vs.st.inner.signBudget ∧
        SigVMStructInv S (mOn + 1) mOff r.1 ∧
        c.q = 0 ∧
        c.steps ≤ 130 * mOn + 100 ∧
        c.bulk ≤ 13 * mOn + 24 ∧
        c.heap ≤ 128 * mOn + 100 ∧
        (∀ {maxB : Nat}, SigVMInv S mOn mOff maxB vs →
          SigVMInv S (mOn + 1) mOff maxB r.1 ∧ respBytesLe maxB r.2)) := by
  obtain ⟨fuel', rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_trans (Nat.le_add_left 1 1) (Nat.le_add_left 2 mOn)) hFuel)
  have hFuelInit : vs.st.inner.fg.base.sessions.length + 1 ≤ fuel' :=
    Nat.le_trans (Nat.succ_le_succ hSt.sess_len_on) (Nat.le_of_succ_le_succ hFuel)
  have hFuelResp : vs.st.inner.fg.base.respSessions.length + 1 ≤ fuel' :=
    Nat.le_trans (Nat.succ_le_succ hSt.resp_len_on) (Nat.le_of_succ_le_succ hFuel)
  dsimp only [sigHandleRevealSessFn, seqList]
  refine evalOk_peel (n := 1) (envAgrees_mkCalleeEnv [sigVMStateToFVal vs, sessionIdToFVal sid]) rfl fun e1 hA1 => ?_
  obtain ⟨eF1, cF1, hF1Body, hF10, hF1Q, hF1B, hF1S, hF1H⟩ :=
    eval_sigFindSessBySidFn (oracleSem := oracleSem) (sigFProg_get_sidEq tO S b)
      (·.sid) initSessToFVal (fun s => let ⟨v, _, h1, h2, _⟩ := initSess_enc_spec s; ⟨v, h1, h2⟩)
      vs.st.inner.fg.base.sessions sid hFuelInit
  refine evalOk_seq_pureStmt (evalFStmt_call_pure (sigFProg_get_findSessBySid tO S b) rfl
    (by simp only [List.map, hA1.get 2 rfl, hA1.get 1 rfl]; exact hF1Body)) ?_
  have hF1SM : cF1.steps ≤ 40 * mOn + 10 := Nat.le_trans hF1S (Nat.add_le_add_right (Nat.mul_le_mul_left 40 hSt.sess_len_on) 10)
  have hF1HM : cF1.heap ≤ 32 * mOn + 8 := Nat.le_trans hF1H (Nat.add_le_add_right (Nat.mul_le_mul_left 32 hSt.sess_len_on) 8)
  cases hFind1 : vs.st.inner.fg.base.sessions.find? (fun e => e.sid == sid) with
  | some e =>
    have hMemE : e ∈ vs.st.inner.fg.base.sessions := List.mem_of_find?_eq_some hFind1
    refine evalOk_peel (n := 3) ((hA1.update 3 (eF1 0)).rebind 3 (.tagged 1 (initSessToFVal e)) (by rw [Function.update_self, hF10, hFind1]; rfl)) rfl fun e3 hA3 =>
      EvalOk.ifTrue_true (hA3.get 6 rfl) ?_
    let ss' := vs.st.inner.fg.base.sessions.map fun s => if s.sid == sid then { s with revealed := true } else s
    let vsM : SigVMState S := { vs with st := { vs.st with inner := { vs.st.inner with fg := { vs.st.inner.fg with base := { vs.st.inner.fg.base with sessions := ss' } } } } }
    have hSpec : sigHandleRevealSessSpec (W := W) vs sid = pure (if e.tested then (vs, .noneResp) else (vsM, .drKeyResp e.drKeyReal)) := by
      cases hTe : e.tested <;> simp [sigHandleRevealSessSpec, hFind1, hTe, vsM, ss']
    refine (eval_revealSessHit_gen tO b 4 (·.sid) initSessToFVal
        (fun b s => if b then { s with tested := true } else { s with revealed := true })
        (·.tested) (·.drKeyReal)
        (fun s => let ⟨v, hL, hE, h0', _, h9, _, h11, _, h11s, h12s⟩ := initSess_enc_spec s; ⟨v, hL, hE, h0', h9, h11, h11s, h12s⟩)
        vs vsM vs.st.inner.fg.base.sessions e sid hFuelInit
        (fun v hv => by cases hv; exact ⟨nat_le_ble rfl, by simp [sigVMStateToFVal, vsM, ss', List.set]⟩)
        (.cons (hA3.get 0 rfl) (.cons (hA3.get 1 rfl) (.cons (hA3.get 2 rfl) (.cons (hA3.get 3 rfl) .nil))))).conseq hSpec.symm
      fun r e' cw ⟨hrEq, he'0, hqW, hsW, hbW, hhW⟩ => by
        have hsWM := Nat.le_trans hsW (Nat.add_le_add_right (Nat.mul_le_mul_left 50 hSt.sess_len_on) 50)
        have hbWM := Nat.le_trans hbW (Nat.add_le_add_right (Nat.mul_le_mul_left 13 hSt.sess_len_on) 20)
        have hhWM := Nat.le_trans hhW (Nat.add_le_add_right (Nat.mul_le_mul_left 64 hSt.sess_len_on) 60)
        simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq, hF1Q, hqW, hF1B, Nat.zero_add]
        refine ⟨he'0, by subst hrEq; cases e.tested <;> rfl, by subst hrEq; cases e.tested <;> rfl,
          by subst hrEq; cases e.tested; exact sigMarkInitSess_struct vs hSt sid false; exact hSt.mono (Nat.le_succ mOn) (Nat.le_refl mOff),
          trivial,
          Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_left hF1SM 4) (Nat.add_le_add_left (Nat.add_le_add_left hsWM 1) 3)) 1)
            (linLe_sound [mOn] (1 + (4 + (ls 40 0 + 10) + (3 + (1 + (ls 50 0 + 50))))) (ls 130 0 + 100) rfl),
          Nat.le_trans hbWM (Nat.add_le_add_left (nat_le_ble rfl) _),
          Nat.le_trans (Nat.add_le_add hF1HM (Nat.add_le_add_left hhWM 6))
            (linLe_sound [mOn] (ls 32 0 + 8 + (6 + (ls 64 0 + 60))) (ls 128 0 + 100) rfl),
          fun hInv => by
            subst hrEq; cases e.tested
            · have hB := hInv.sess_bytes e hMemE
              exact ⟨SigVMInv.ofStruct (sigMarkInitSess_struct vs hInv.toStruct sid false) hInv.roKey_le hInv.roVal_le hInv.fgL_bytes
                hInv.prin_bytes hInv.spk_bytes hInv.opk_bytes
                (fun s hs => by rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩; split <;> exact hInv.sess_bytes s0 hs0)
                hInv.resp_bytes hInv.seenKyber_lt hInv.advKeyPows_bytes hInv.targetPk_le hInv.forgery_bytes,
                ⟨hB.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.1⟩⟩
            · exact ⟨hInv.mono (Nat.le_succ mOn) (Nat.le_refl mOff), trivial⟩⟩
  | none =>
    refine evalOk_peel (n := 3) ((hA1.update 3 (eF1 0)).rebind 3 (.tagged 0 .unit) (by rw [Function.update_self, hF10, hFind1]; rfl)) rfl fun e3 hA3 =>
      EvalOk.ifTrue_false (hA3.get 6 rfl) (evalOk_peel (n := 1) hA3 rfl fun e4 hA4 => ?_)
    obtain ⟨eF2, cF2, hF2Body, hF20, hF2Q, hF2B, hF2S, hF2H⟩ :=
      eval_sigFindSessBySidFn (oracleSem := oracleSem) (sigFProg_get_sidEq tO S b)
        (·.sid) respSessToFVal (fun r => let ⟨v, _, h1, h2, _⟩ := respSess_enc_spec r; ⟨v, h1, h2⟩)
        vs.st.inner.fg.base.respSessions sid hFuelResp
    refine evalOk_seq_pureStmt (evalFStmt_call_pure (sigFProg_get_findSessBySid tO S b) rfl
      (by simp only [List.map, hA4.get 2 rfl, hA4.get 1 rfl]; exact hF2Body)) ?_
    have hF2SM : cF2.steps ≤ 40 * mOn + 10 := Nat.le_trans hF2S (Nat.add_le_add_right (Nat.mul_le_mul_left 40 hSt.resp_len_on) 10)
    have hF2HM : cF2.heap ≤ 32 * mOn + 8 := Nat.le_trans hF2H (Nat.add_le_add_right (Nat.mul_le_mul_left 32 hSt.resp_len_on) 8)
    cases hFind2 : vs.st.inner.fg.base.respSessions.find? (fun r => r.sid == sid) with
    | none =>
      refine evalOk_peel (n := 2) ((hA4.update 3 (eF2 0)).rebind 3 (.tagged 0 .unit) (by rw [Function.update_self, hF20, hFind2]; rfl)) rfl fun e6 hA6 =>
        EvalOk.ifTrue_false (hA6.get 6 rfl) (evalOk_block hA6 rfl (by dsimp only [sigHandleRevealSessSpec]; rw [hFind1, hFind2]) fun e7 hA7 => by
          simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq, hF1Q, hF2Q, hF1B, hF2B, Nat.zero_add, Nat.add_zero]
          exact ⟨hA7.get 0 rfl, trivial, trivial, hSt.mono (Nat.le_succ mOn) (Nat.le_refl mOff), trivial,
            Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_left hF1SM 4)
                (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left hF2SM 4) 8) 1) 1) 3)) 1)
              (linLe_sound [mOn] (1 + (4 + (ls 40 0 + 10) + (3 + (1 + (1 + (4 + (ls 40 0 + 10) + 8)))))) (ls 130 0 + 100) rfl),
            Nat.zero_le _,
            Nat.le_trans (Nat.add_le_add hF1HM (Nat.add_le_add_left (Nat.add_le_add_right hF2HM 12) 6))
              (linLe_sound [mOn] (ls 32 0 + 8 + (6 + (ls 32 0 + 8 + 12))) (ls 128 0 + 100) rfl),
            fun hInv => ⟨hInv.mono (Nat.le_succ mOn) (Nat.le_refl mOff), trivial⟩⟩)
    | some rr =>
      have hMemR : rr ∈ vs.st.inner.fg.base.respSessions := List.mem_of_find?_eq_some hFind2
      refine evalOk_peel (n := 2) ((hA4.update 3 (eF2 0)).rebind 3 (.tagged 1 (respSessToFVal rr)) (by rw [Function.update_self, hF20, hFind2]; rfl)) rfl fun e6 hA6 =>
        EvalOk.ifTrue_true (hA6.get 6 rfl) ?_
      let rs' := vs.st.inner.fg.base.respSessions.map fun x => if x.sid == sid then { x with revealed := true } else x
      let vsM : SigVMState S := { vs with st := { vs.st with inner := { vs.st.inner with fg := { vs.st.inner.fg with base := { vs.st.inner.fg.base with respSessions := rs' } } } } }
      have hSpec : sigHandleRevealSessSpec (W := W) vs sid = pure (if rr.tested then (vs, .noneResp) else (vsM, .drKeyResp rr.drKeyReal)) := by
        cases hTe : rr.tested <;> simp [sigHandleRevealSessSpec, hFind1, hFind2, hTe, vsM, rs']
      refine (eval_revealSessHit_gen tO b 5 (·.sid) respSessToFVal
          (fun b x => if b then { x with tested := true } else { x with revealed := true })
          (·.tested) (·.drKeyReal)
          (fun r => let ⟨v, hL, hE, h0', _, h9, _, h11, _, h11s, h12s⟩ := respSess_enc_spec r; ⟨v, hL, hE, h0', h9, h11, h11s, h12s⟩)
          vs vsM vs.st.inner.fg.base.respSessions rr sid hFuelResp
          (fun v hv => by cases hv; exact ⟨nat_le_ble rfl, by simp [sigVMStateToFVal, vsM, rs', List.set]⟩)
          (.cons (hA6.get 0 rfl) (.cons (hA6.get 1 rfl) (.cons (hA6.get 2 rfl) (.cons (hA6.get 3 rfl) .nil))))).conseq hSpec.symm
        fun r e' cw ⟨hrEq, he'0, hqW, hsW, hbW, hhW⟩ => by
          have hsWM := Nat.le_trans hsW (Nat.add_le_add_right (Nat.mul_le_mul_left 50 hSt.resp_len_on) 50)
          have hbWM := Nat.le_trans hbW (Nat.add_le_add_right (Nat.mul_le_mul_left 13 hSt.resp_len_on) 20)
          have hhWM := Nat.le_trans hhW (Nat.add_le_add_right (Nat.mul_le_mul_left 64 hSt.resp_len_on) 60)
          simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq, hF1Q, hF2Q, hqW, hF1B, hF2B, Nat.zero_add]
          refine ⟨he'0, by subst hrEq; cases rr.tested <;> rfl, by subst hrEq; cases rr.tested <;> rfl,
            by subst hrEq; cases rr.tested; exact sigMarkRespSess_struct vs hSt sid false; exact hSt.mono (Nat.le_succ mOn) (Nat.le_refl mOff),
            trivial,
            Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_left hF1SM 4)
                (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_left hF2SM 4)
                  (Nat.add_le_add_left (Nat.add_le_add_left hsWM 1) 2)) 1) 1) 3)) 1)
              (linLe_sound [mOn] (1 + (4 + (ls 40 0 + 10) + (3 + (1 + (1 + (4 + (ls 40 0 + 10) + (2 + (1 + (ls 50 0 + 50))))))))) (ls 130 0 + 100) rfl),
            Nat.le_trans hbWM (Nat.add_le_add_left (nat_le_ble rfl) _),
            Nat.le_trans (Nat.add_le_add hF1HM (Nat.add_le_add_left (Nat.add_le_add hF2HM (Nat.add_le_add_left hhWM 4)) 6))
              (linLe_sound [mOn] (ls 32 0 + 8 + (6 + (ls 32 0 + 8 + (4 + (ls 64 0 + 60))))) (ls 128 0 + 100) rfl),
            fun hInv => by
              subst hrEq; cases rr.tested
              · have hB := hInv.resp_bytes rr hMemR
                exact ⟨SigVMInv.ofStruct (sigMarkRespSess_struct vs hInv.toStruct sid false) hInv.roKey_le hInv.roVal_le hInv.fgL_bytes
                  hInv.prin_bytes hInv.spk_bytes hInv.opk_bytes hInv.sess_bytes
                  (fun r hr => by rcases List.mem_map.mp hr with ⟨r0, hr0, rfl⟩; split <;> exact hInv.resp_bytes r0 hr0)
                  hInv.seenKyber_lt hInv.advKeyPows_bytes hInv.targetPk_le hInv.forgery_bytes,
                  ⟨hB.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.1⟩⟩
              · exact ⟨hInv.mono (Nat.le_succ mOn) (Nat.le_refl mOff), trivial⟩⟩

end

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigSessHandlersEval
