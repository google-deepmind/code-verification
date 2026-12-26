/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigEvalBase -- proof-setup: allow-public-import
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPureHelpers

/-!
# `Sig`-Specific List Helpers and Entry Evaluations (`sigInitFn` / `sigFinishFn`)

Evaluates the `Sig` list-manipulation helpers (`sigFindSessBySidFn`, `sigMapCorruptPrinFn`,
`sigMapConsumeOpkFn`, `sigMapMarkSessFn`, `sigSpkMintedFn`, `sigLookupSpkSkFn`) and the
one-stage entry functions (`sigInitFn`, `sigFinishFn`) over `sigFProg`, and exports reusable
`evalPureBlock_of_match` / `evalPurePrefix_of_match` / `eval_call_pow8_sig` combinators.
-/

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigListEval

public section

open _root_.SignalPqxdh (Bytes DRKey KeyIndInitiatorEntry KeyIndRespEntry KeyIndState OpkEntry
  PrimQuery PrincipalEntry QueryBudget SessionId Setup SpkBundleEntry primSpec)
open _root_.SignalPqxdh.Security.FgGapDh (FgKeyIndSimState)
open _root_.SignalPqxdh.Security.Sig1Key (Sig1KeySimState)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (activeSigBudget)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FCost FEnv FProg FStmt FVal OracleHandler
  evalFStmt mkCalleeEnv sampleBytes)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Avl (AvlTree)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (bytesPairToFVal idPrimPow8 optToFVal
  primAnsCap primAnsToFVal primQueryCap seqList)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib (HandlesSigDdhOracle
  eval_primSigDdhFn_ok primSigDdhFnOf primSigDdhInstalled_primFn primSigDdhOverhead)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg (cryptoBaseId revListFn
  sessionIdToFVal sidEqFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase (EvalOk PrimCostBounded
  evalPureBlock evalPurePrefix opkEntryToFVal prinEntryToFVal sampleBoolVM spkEntryToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers (EmitShort
  primCap_pow8_le primUnitBulk primUnitHeap primUnitStep)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPureHelpers (evalFStmt_call_pure
  evalFStmt_ifTrue_pure_true evalFStmt_peel_pure evalFStmt_seq_pure evalFStmt_whileTrue_pure_step
  eval_revListFn eval_sidEqFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigProg (effTargetOrd idSigRevList
  idSigSidEq sigFProg sigFProg_primSigDdhInstalled sigFindSessBySidFn sigFinishFn sigInitFn
  sigLookupSpkSkFn sigMapConsumeOpkFn sigMapCorruptPrinFn sigMapMarkSessFn sigSpkMintedFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigEvalBase (EnvAgrees SigVMInv
  SigVMState SigVMStructInv advKeyPowToFVal costLe_add_const
  envAgrees_mkCalleeEnv evalFStmt_block_regs_ex evalFStmt_of_runBlock evalFStmt_peel_regs_ex
  evalOk_of_runBlock evalOk_peel_regs linLe_sound ls lv nat_le_ble rmBind rmBind2 rmBool rmGet rmList
  rmSet rmTuple runAtom runBlock runPrefix sigShadowInv_empty sigVMStateToFVal)

theorem fcost_add_steps_eq (a b : FCost) : (a + b).steps = a.steps + b.steps := rfl
theorem fcost_add_bulk_eq (a b : FCost) : (a + b).bulk = a.bulk + b.bulk := rfl
theorem fcost_add_q_eq (a b : FCost) : (a + b).q = a.q + b.q := rfl
theorem fcost_add_heap_eq (a b : FCost) : (a + b).heap = a.heap + b.heap := rfl

theorem evalPureBlock_of_match {s : FStmt} {env : FEnv} {P : FEnv → FCost → Prop}
    (h : match evalPureBlock s env with | some (e, c) => P e c | none => False) :
    ∃ e c, evalPureBlock s env = some (e, c) ∧ P e c := by
  cases he : evalPureBlock s env with
  | none => rw [he] at h; exact False.elim h
  | some r => rw [he] at h; exact ⟨r.1, r.2, rfl, h⟩

theorem evalPurePrefix_of_match {n : Nat} {s sRest : FStmt} {env : FEnv}
    {P : FEnv → FCost → Prop}
    (h : match evalPurePrefix n s env {} with
      | some (s', e, c) => s' = sRest ∧ P e c | none => False) :
    ∃ e c, evalPurePrefix n s env {} = some (sRest, e, c) ∧ P e c := by
  cases he : evalPurePrefix n s env {} with
  | none => rw [he] at h; exact False.elim h
  | some r => rw [he] at h; exact ⟨r.2.1, r.2.2, h.1 ▸ rfl, h.2⟩

private theorem sid_decide_eq_beq {S : Setup} (a b : SessionId S) :
    decide (a = b) = (a == b) := by
  cases h : (a == b) with
  | true => exact decide_eq_true (beq_iff_eq.mp h)
  | false => exact decide_eq_false (fun he => by rw [he, beq_self_eq_true] at h; cases h)

private theorem loop_lin_step {c1 c2 a k1 k2 n : Nat} (h1 : c1 ≤ k1) (h2 : c2 ≤ a * n + k2)
    (hk : Nat.ble k1 a = true) : c1 + c2 ≤ a * (n + 1) + k2 := by
  have h := Nat.add_le_add (Nat.le_trans h1 (nat_le_ble hk)) h2
  rw [Nat.mul_add, Nat.mul_one]
  exact Nat.le_trans h (linLe_sound [a * n, a, k2] (lv 1 + (lv 0 + lv 2)) (lv 0 + lv 1 + lv 2) rfl)

private theorem loop_lin_done {c1 a k1 k2 n : Nat} (h1 : c1 ≤ k1)
    (hk : Nat.ble k1 (a + k2) = true) : c1 ≤ a * (n + 1) + k2 := by
  rw [Nat.mul_add, Nat.mul_one]
  exact Nat.le_trans (Nat.le_trans h1 (nat_le_ble hk))
    (linLe_sound [a * n, a, k2] (lv 1 + lv 2) (lv 0 + lv 1 + lv 2) rfl)

/-! ## 1. Pure List Helpers (`sigFindSessBySid`, `sigMapCorruptPrin`, `sigMapConsumeOpk`, `sigMapMarkSess`, `sigSpkMinted`) -/

private theorem eval_sigFindSessBySid_loop {ι : Type} {W : OracleSpec ι}
    {oracleSem : OracleHandler W} {p : FProg} {S : Setup} {α : Type}
    (hSid : p[idSigSidEq]? = some sidEqFn) (sidOf : α → SessionId S) (enc : α → FVal)
    (hEnc : ∀ x, ∃ vs, enc x = .tuple vs ∧ vs[0]? = some (sessionIdToFVal (sidOf x)))
    (target : SessionId S) :
    ∀ (xs : List α) (fuel : Nat) (env : FEnv),
      xs.length + 1 ≤ fuel →
      env 0 = .tagged 0 .unit → env 1 = sessionIdToFVal target →
      env 2 = .list (xs.map enc) → env 3 = .bool (!xs.isEmpty) →
      ∃ e' c, evalFStmt oracleSem p fuel
        (.whileTrue 3 (seqList [.head 4 2, .tail 2 2, .getField 5 4 0, .call 6 idSigSidEq [5, 1],
          .ifTrue 6 (seqList [.mkTag 0 1 4, .constBool 3 false]) (seqList [.isNil 3 2, .boolNot 3 3])]))
        env = pure (some (e', c)) ∧
        e' 0 = optToFVal enc (xs.find? fun x => sidOf x == target) ∧
        c.q = 0 ∧ c.bulk = 0 ∧ c.steps ≤ 40 * xs.length + 1 ∧ c.heap ≤ 32 * xs.length
  | [], fuel, env, _, h0, _, _, h3 =>
      ⟨env, { steps := 1 }, by cases fuel <;> simp [evalFStmt, FunVM.Syntax.evalFStmtStep, h3],
        by simp [h0, optToFVal], rfl, rfl, Nat.le_refl 1, Nat.zero_le _⟩
  | _ :: _, 0, _, hFuel, _, _, _, _ => absurd hFuel (Nat.not_le_of_gt (Nat.succ_pos _))
  | _ :: _, 1, _, hFuel, _, _, _, _ => absurd (Nat.le_of_succ_le_succ hFuel) (Nat.not_le_of_gt (Nat.succ_pos _))
  | x :: rest, fuel + 2, env, hFuel, h0, h1, h2, h3 => by
      rcases hEnc x with ⟨vs, hxEnc, hvs0⟩
      have hA0 : EnvAgrees env [(0, .tagged 0 .unit), (1, sessionIdToFVal target), (2, .list (.tuple vs :: rest.map enc))] :=
        .cons h0 (.cons h1 (.cons (by simpa only [List.map_cons, hxEnc] using h2) .nil))
      rcases SigEvalBase.runPrefix_sound (n := 2)
          (s := seqList [.head 4 2, .tail 2 2, .getField 5 4 0, .call 6 idSigSidEq [5, 1],
            .ifTrue 6 (seqList [.mkTag 0 1 4, .constBool 3 false]) (seqList [.isNil 3 2, .boolNot 3 3])])
          hA0 rfl with ⟨e0, hPre2, hA0', _⟩
      have hG : evalPureBlock (.getField 5 4 0) e0 =
          some (Function.update e0 5 (sessionIdToFVal (sidOf x)), { steps := 1 }) := by
        simp [evalPureBlock, FunVM.Syntax.evalPureAtom, hA0'.get 4 rfl, hvs0]
      have hA1 := hA0'.update 5 (sessionIdToFVal (sidOf x))
      rcases eval_sidEqFn (oracleSem := oracleSem) (p := p) (sidOf x) target fuel with
        ⟨eSid, cSid, hSidE, hSid0, hSidS, hSidB, hSidQ, hSidH⟩
      have hCall := evalFStmt_call_pure (dst := 6) (fnId := idSigSidEq) (args := [5, 1]) (env := Function.update e0 5 (sessionIdToFVal (sidOf x)))
        hSid rfl (by rw [show [5, 1].map (Function.update e0 5 (sessionIdToFVal (sidOf x))) = [sessionIdToFVal (sidOf x), sessionIdToFVal target] by
          simp only [List.map_cons, List.map_nil, hA1.get 5 rfl, hA1.get 1 rfl]]; exact hSidE)
      have hA2 := (hA1.update 6 (eSid 0)).rebind 6 (.bool (sidOf x == target))
        (by rw [Function.update_self, hSid0, sid_decide_eq_beq])
      cases hEq : (sidOf x == target) with
      | true =>
          have hA2' := hA2.rebind_bool 6 rfl hEq
          rcases evalFStmt_of_runBlock (oracleSem := oracleSem) (p := p) (fuel + 1) hA2'
              (s := .ifTrue 6 (seqList [.mkTag 0 1 4, .constBool 3 false]) (seqList [.isNil 3 2, .boolNot 3 3])) rfl with
            ⟨e3, hBr, hA3, _⟩
          have hBody := evalFStmt_peel_pure hPre2
            (evalFStmt_seq_pure (ShcrEvalBase.evalFStmt_of_evalPureBlock (fuel + 1) hG) (evalFStmt_seq_pure hCall hBr))
          have hDone : ∀ body, evalFStmt oracleSem p (fuel + 1) (.whileTrue 3 body) e3 = pure (some (e3, { steps := 1 })) :=
            fun _ => FunVM.Syntax.evalFStmt_whileTrue_false _ _ _ _ _ _ (hA3.get 3 rfl)
          refine ⟨e3, _, evalFStmt_whileTrue_pure_step (by simpa using h3) hBody (hDone _),
            by simpa only [List.find?_cons, hEq, optToFVal, ← hxEnc] using hA3.get 0 rfl,
            by simp [fcost_add_q_eq, hSidQ], by simp [fcost_add_bulk_eq, hSidB], ?_, ?_⟩
          · simp only [fcost_add_steps_eq, List.length_cons, Nat.zero_add]
            exact loop_lin_done (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left hSidS 4) 3) 1) 2) 1) 1) rfl
          · simp only [fcost_add_heap_eq, List.length_cons, Nat.zero_add, Nat.add_zero]
            exact loop_lin_done (a := 32) (k2 := 0) (Nat.add_le_add_right hSidH 5) rfl
      | false =>
          have hA2' := hA2.rebind_bool 6 rfl hEq
          rcases evalFStmt_of_runBlock (oracleSem := oracleSem) (p := p) (fuel + 1) hA2'
              (s := .ifTrue 6 (seqList [.mkTag 0 1 4, .constBool 3 false]) (seqList [.isNil 3 2, .boolNot 3 3])) rfl with
            ⟨e3, hBr, hA3, _⟩
          have hBody := evalFStmt_peel_pure hPre2
            (evalFStmt_seq_pure (ShcrEvalBase.evalFStmt_of_evalPureBlock (fuel + 1) hG) (evalFStmt_seq_pure hCall hBr))
          rcases eval_sigFindSessBySid_loop hSid sidOf enc hEnc target rest (fuel + 1) e3
              (Nat.le_of_succ_le_succ hFuel) (hA3.get 0 rfl) (hA3.get 1 rfl) (hA3.get 2 rfl)
              (by rw [hA3.get 3 rfl, List.isEmpty_map]) with ⟨e', cRest, hRest, hRes0, hRQ, hRB, hRS, hRH⟩
          refine ⟨e', _, evalFStmt_whileTrue_pure_step (by simpa using h3) hBody hRest,
            by simpa only [List.find?_cons, hEq] using hRes0,
            by simp [fcost_add_q_eq, hSidQ, hRQ], by simp [fcost_add_bulk_eq, hSidB, hRB], ?_, ?_⟩
          · simp only [fcost_add_steps_eq, List.length_cons, Nat.zero_add]
            exact loop_lin_step (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left hSidS 4) 3) 1) 2) 1) hRS rfl
          · simp only [fcost_add_heap_eq, List.length_cons, Nat.zero_add]
            exact loop_lin_step (k2 := 0) (Nat.add_le_add_right hSidH 4) hRH rfl

theorem eval_sigFindSessBySidFn {ι : Type} {W : OracleSpec ι}
    {oracleSem : OracleHandler W} {p : FProg} {S : Setup} {α : Type}
    (hSid : p[idSigSidEq]? = some sidEqFn) (sidOf : α → SessionId S) (enc : α → FVal)
    (hEnc : ∀ x, ∃ vs, enc x = .tuple vs ∧ vs[0]? = some (sessionIdToFVal (sidOf x)))
    (xs : List α) (target : SessionId S) {fuel : Nat} (hFuel : xs.length + 1 ≤ fuel) :
    ∃ e' c, evalFStmt oracleSem p fuel sigFindSessBySidFn.body
        (mkCalleeEnv [.list (xs.map enc), sessionIdToFVal target]) = pure (some (e', c)) ∧
      e' 0 = optToFVal enc (xs.find? fun x => sidOf x == target) ∧
      c.q = 0 ∧ c.bulk = 0 ∧ c.steps ≤ 40 * xs.length + 10 ∧ c.heap ≤ 32 * xs.length + 8 := by
  refine evalFStmt_peel_regs_ex (n := 5) (envAgrees_mkCalleeEnv _) rfl fun e1 hA1 _ => ?_
  rcases eval_sigFindSessBySid_loop (oracleSem := oracleSem) hSid sidOf enc hEnc target xs fuel e1 hFuel
      (hA1.get 0 rfl) (hA1.get 1 rfl) (hA1.get 2 rfl) (by rw [hA1.get 3 rfl, List.isEmpty_map]) with
    ⟨e', cL, hL, h0, hQ, hB, hS, hH⟩
  exact ⟨e', cL, hL, h0, by simp [fcost_add_q_eq, hQ], by simp [fcost_add_bulk_eq, hB],
    by simp only [fcost_add_steps_eq]; exact costLe_add_const (Nat.le_refl 5) hS rfl,
    by simp only [fcost_add_heap_eq]; exact costLe_add_const (k2 := 0) (Nat.le_refl 8) hH rfl⟩

private theorem eval_sigMapCorruptPrin_loop {ι : Type} {W : OracleSpec ι}
    {oracleSem : OracleHandler W} {p : FProg} (u : Nat) :
    ∀ (ps : List (Nat × PrincipalEntry)) (acc : List FVal) (fuel : Nat) (env : FEnv),
      ps.length ≤ fuel → env 1 = .nat u →
      env 2 = .list (ps.map fun e => prinEntryToFVal e.1 e.2) →
      env 3 = .list acc → env 4 = .bool (!ps.isEmpty) →
      ∃ e' c, evalFStmt oracleSem p fuel
        (.whileTrue 4 (seqList [.head 5 2, .tail 2 2, .getField 6 5 0, .natOp 7 .eq 6 1,
          .ifTrue 7 (seqList [.constBool 8 true, .setField 5 5 3 8]) .skip,
          .mkCons 3 5 3, .isNil 4 2, .boolNot 4 4])) env = pure (some (e', c)) ∧
        e' 3 = .list ((ps.map fun e => if e.1 == u then prinEntryToFVal e.1 { e.2 with corrupted := true } else prinEntryToFVal e.1 e.2).reverse ++ acc) ∧
        c.q = 0 ∧ c.bulk ≤ 5 * ps.length ∧ c.steps ≤ 16 * ps.length + 1 ∧ c.heap ≤ 20 * ps.length
  | [], acc, fuel, env, _, _, _, h3, h4 =>
      ⟨env, { steps := 1 }, by cases fuel <;> simp [evalFStmt, FunVM.Syntax.evalFStmtStep, h4],
        by simp [h3], rfl, Nat.zero_le _, Nat.le_refl 1, Nat.zero_le _⟩
  | e :: rest, acc, fuel + 1, env, hFuel, h1, h2, h3, h4 => by
      let ev := if e.1 == u then prinEntryToFVal e.1 { e.2 with corrupted := true } else prinEntryToFVal e.1 e.2
      have hA0 : EnvAgrees env [(1, .nat u), (2, .list (prinEntryToFVal e.1 e.2 :: rest.map fun x => prinEntryToFVal x.1 x.2)), (3, .list acc)] :=
        .cons h1 (.cons h2 (.cons h3 .nil))
      have hStep : ∃ e1 c1, evalFStmt oracleSem p fuel
          (seqList [.head 5 2, .tail 2 2, .getField 6 5 0, .natOp 7 .eq 6 1,
            .ifTrue 7 (seqList [.constBool 8 true, .setField 5 5 3 8]) .skip,
            .mkCons 3 5 3, .isNil 4 2, .boolNot 4 4]) env = pure (some (e1, c1)) ∧
          e1 1 = .nat u ∧ e1 2 = .list (rest.map fun x => prinEntryToFVal x.1 x.2) ∧
          e1 3 = .list (ev :: acc) ∧ e1 4 = .bool (!rest.isEmpty) ∧
          c1.q = 0 ∧ c1.bulk ≤ 5 ∧ c1.steps ≤ 14 ∧ c1.heap ≤ 20 := by
        refine evalFStmt_peel_regs_ex (n := 4) hA0 rfl fun e1 hA1 _ => ?_
        cases hEq : (e.1 == u) <;> (
          have hA1' := hA1.rebind_bool 7 rfl hEq
          refine evalFStmt_block_regs_ex hA1' rfl fun e2 hA2 _ =>
            ⟨hA2.get 1 rfl, hA2.get 2 rfl,
             by simp only [ev, hEq, Bool.false_eq_true, ↓reduceIte]; exact hA2.get 3 rfl,
             by rw [hA2.get 4 rfl, List.isEmpty_map], rfl, nat_le_ble rfl, nat_le_ble rfl, nat_le_ble rfl⟩)
      rcases hStep with ⟨e1, c1, hB, h1', h2', h3', h4', hQ1, hB1, hS1, hH1⟩
      rcases eval_sigMapCorruptPrin_loop u rest (ev :: acc) fuel e1 (Nat.le_of_succ_le_succ hFuel) h1' h2' h3' h4' with
        ⟨e', cR, hR, hR3, hQR, hBR, hSR, hHR⟩
      refine ⟨e', _, evalFStmt_whileTrue_pure_step (by simpa using h4) hB hR,
        by simpa [List.reverse_cons, List.append_assoc, ev] using hR3,
        by simp [fcost_add_q_eq, hQ1, hQR],
        by simp only [fcost_add_bulk_eq, Nat.zero_add, List.length_cons]; exact loop_lin_step (k2 := 0) hB1 hBR rfl,
        by simp only [fcost_add_steps_eq, List.length_cons]; exact loop_lin_step (Nat.add_le_add_left hS1 1) hSR rfl,
        by simp only [fcost_add_heap_eq, Nat.zero_add, List.length_cons]; exact loop_lin_step (k2 := 0) hH1 hHR rfl⟩

theorem eval_sigMapCorruptPrinFn {ι : Type} {W : OracleSpec ι}
    {oracleSem : OracleHandler W} {p : FProg} (hRev : p[idSigRevList]? = some revListFn)
    (ps : List (Nat × PrincipalEntry)) (u : Nat) {fuel : Nat} (hFuel : ps.length + 1 ≤ fuel) :
    ∃ e' c, evalFStmt oracleSem p fuel sigMapCorruptPrinFn.body
        (mkCalleeEnv [.list (ps.map fun e => prinEntryToFVal e.1 e.2), .nat u]) = pure (some (e', c)) ∧
      e' 0 = .list ((ps.map fun e => if e.1 == u then (e.1, { e.2 with corrupted := true }) else e).map
        fun e => prinEntryToFVal e.1 e.2) ∧
      c.q = 0 ∧ c.bulk ≤ 5 * ps.length ∧ c.steps ≤ 24 * ps.length + 16 ∧ c.heap ≤ 28 * ps.length + 8 := by
  cases fuel with
  | zero => exact absurd hFuel (Nat.not_le_of_gt (Nat.succ_pos _))
  | succ f =>
      refine evalFStmt_peel_regs_ex (n := 4) (envAgrees_mkCalleeEnv _) rfl fun e1 hA1 _ => ?_
      rcases eval_sigMapCorruptPrin_loop (oracleSem := oracleSem) (p := p) u ps [] (f + 1) e1
          (Nat.le_of_succ_le hFuel) (hA1.get 1 rfl) (hA1.get 2 rfl) (hA1.get 3 rfl)
          (by rw [hA1.get 4 rfl, List.isEmpty_map]) with ⟨eL, cL, hL, hL3, hQL, hBL, hSL, hHL⟩
      let mapped := ps.map fun e => if e.1 == u then prinEntryToFVal e.1 { e.2 with corrupted := true } else prinEntryToFVal e.1 e.2
      rcases eval_revListFn (oracleSem := oracleSem) (p := p) (fuel := f) mapped.reverse
          (by rw [List.length_reverse, List.length_map]; exact Nat.le_of_succ_le_succ hFuel) with
        ⟨eR, cR, hR, hR0, hSR, hBR, hQR, hHR⟩
      have hCall := evalFStmt_call_pure (dst := 0) (fnId := idSigRevList) (args := [3]) (env := eL)
        hRev rfl (by simpa [hL3, mapped] using hR)
      refine ⟨_, _, evalFStmt_seq_pure hL hCall, ?_, by simp [fcost_add_q_eq, hQL, hQR],
        by simp [fcost_add_bulk_eq, hBR]; exact hBL, ?_, ?_⟩
      · simp only [Function.update_self, hR0, List.reverse_reverse, mapped, List.map_map]
        congr 1; exact List.map_congr_left (fun e _ => by dsimp only [Function.comp_apply]; split <;> rfl)
      · simp only [fcost_add_steps_eq]; rw [List.length_reverse, List.length_map] at hSR
        exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add hSL (Nat.add_le_add_left hSR 3)) 4)
          (linLe_sound [ps.length] (4 + (ls 16 0 + 1 + (3 + (ls 6 0 + 6)))) (ls 24 0 + 16) rfl)
      · simp only [fcost_add_heap_eq, Nat.zero_add]; rw [List.length_reverse, List.length_map] at hHR
        exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add hHL hHR) 4)
          (linLe_sound [ps.length] (4 + (ls 20 0 + (ls 7 0 + 4))) (ls 28 0 + 8) rfl)

private theorem eval_sigMapConsumeOpk_loop {ι : Type} {W : OracleSpec ι}
    {oracleSem : OracleHandler W} {p : FProg} (u j o : Nat) :
    ∀ (opks : List ((Nat × Nat × Nat) × OpkEntry)) (acc : List FVal) (fuel : Nat) (env : FEnv),
      opks.length ≤ fuel → env 1 = .nat u → env 2 = .nat j → env 3 = .nat o →
      env 4 = .list (opks.map fun e => opkEntryToFVal e.1 e.2) →
      env 5 = .list acc → env 6 = .bool (!opks.isEmpty) →
      ∃ e' c, evalFStmt oracleSem p fuel
        (.whileTrue 6 (seqList [.head 7 4, .tail 4 4, .getField 8 7 0, .natOp 9 .eq 8 1,
          .ifTrue 9 (seqList [.getField 8 7 1, .natOp 9 .eq 8 2]) .skip,
          .ifTrue 9 (seqList [.getField 8 7 2, .natOp 9 .eq 8 3]) .skip,
          .ifTrue 9 (seqList [.constBool 10 true, .setField 7 7 5 10]) .skip,
          .mkCons 5 7 5, .isNil 6 4, .boolNot 6 6])) env = pure (some (e', c)) ∧
        e' 5 = .list ((opks.map fun e => if e.1 == (u, j, o) then opkEntryToFVal e.1 { e.2 with consumed := true } else opkEntryToFVal e.1 e.2).reverse ++ acc) ∧
        c.q = 0 ∧ c.bulk ≤ 6 * opks.length ∧ c.steps ≤ 24 * opks.length + 1 ∧ c.heap ≤ 24 * opks.length
  | [], acc, fuel, env, _, _, _, _, _, h5, h6 =>
      ⟨env, { steps := 1 }, by cases fuel <;> simp [evalFStmt, FunVM.Syntax.evalFStmtStep, h6],
        by simp [h5], rfl, Nat.zero_le _, Nat.le_refl 1, Nat.zero_le _⟩
  | e :: rest, acc, fuel + 1, env, hFuel, h1, h2, h3, h4, h5, h6 => by
      let ev := if e.1 == (u, j, o) then opkEntryToFVal e.1 { e.2 with consumed := true } else opkEntryToFVal e.1 e.2
      have hEqT : (e.1 == (u, j, o)) = ((e.1.1 == u) && ((e.1.2.1 == j) && (e.1.2.2 == o))) := rfl
      have hA0 : EnvAgrees env [(1, .nat u), (2, .nat j), (3, .nat o),
          (4, .list (opkEntryToFVal e.1 e.2 :: rest.map fun x => opkEntryToFVal x.1 x.2)), (5, .list acc)] :=
        .cons h1 (.cons h2 (.cons h3 (.cons h4 (.cons h5 .nil))))
      have hStep : ∃ e1 c1, evalFStmt oracleSem p fuel
          (seqList [.head 7 4, .tail 4 4, .getField 8 7 0, .natOp 9 .eq 8 1,
            .ifTrue 9 (seqList [.getField 8 7 1, .natOp 9 .eq 8 2]) .skip,
            .ifTrue 9 (seqList [.getField 8 7 2, .natOp 9 .eq 8 3]) .skip,
            .ifTrue 9 (seqList [.constBool 10 true, .setField 7 7 5 10]) .skip,
            .mkCons 5 7 5, .isNil 6 4, .boolNot 6 6]) env = pure (some (e1, c1)) ∧
          e1 1 = .nat u ∧ e1 2 = .nat j ∧ e1 3 = .nat o ∧
          e1 4 = .list (rest.map fun x => opkEntryToFVal x.1 x.2) ∧
          e1 5 = .list (ev :: acc) ∧ e1 6 = .bool (!rest.isEmpty) ∧
          c1.q = 0 ∧ c1.bulk ≤ 6 ∧ c1.steps ≤ 22 ∧ c1.heap ≤ 24 := by
        refine evalFStmt_peel_regs_ex (n := 4) hA0 rfl fun e1 hA1 _ => ?_
        cases hEq1 : (e.1.1 == u) with
        | false =>
          have hA1' := hA1.rebind_bool 9 rfl hEq1
          refine evalFStmt_block_regs_ex hA1' rfl fun e2 hA2 _ =>
            ⟨hA2.get 1 rfl, hA2.get 2 rfl, hA2.get 3 rfl, hA2.get 4 rfl,
             by simp only [ev, hEqT, hEq1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact hA2.get 5 rfl,
             by rw [hA2.get 6 rfl, List.isEmpty_map], rfl, nat_le_ble rfl, nat_le_ble rfl, nat_le_ble rfl⟩
        | true =>
          have hA1' := hA1.rebind_bool 9 rfl hEq1
          refine evalFStmt_peel_regs_ex (n := 1) hA1' rfl fun e2 hA2 _ => ?_
          cases hEq2 : (e.1.2.1 == j) with
          | false =>
            have hA2' := hA2.rebind_bool 9 rfl hEq2
            refine evalFStmt_block_regs_ex hA2' rfl fun e3 hA3 _ =>
              ⟨hA3.get 1 rfl, hA3.get 2 rfl, hA3.get 3 rfl, hA3.get 4 rfl,
               by simp only [ev, hEqT, hEq1, hEq2, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; exact hA3.get 5 rfl,
               by rw [hA3.get 6 rfl, List.isEmpty_map], rfl, nat_le_ble rfl, nat_le_ble rfl, nat_le_ble rfl⟩
          | true =>
            have hA2' := hA2.rebind_bool 9 rfl hEq2
            refine evalFStmt_peel_regs_ex (n := 1) hA2' rfl fun e3 hA3 _ => ?_
            cases hEq3 : (e.1.2.2 == o) <;> (
              have hA3' := hA3.rebind_bool 9 rfl hEq3
              refine evalFStmt_block_regs_ex hA3' rfl fun e4 hA4 _ =>
                ⟨hA4.get 1 rfl, hA4.get 2 rfl, hA4.get 3 rfl, hA4.get 4 rfl,
                 by simp only [ev, hEqT, hEq1, hEq2, hEq3, Bool.true_and, Bool.false_eq_true, ↓reduceIte]; exact hA4.get 5 rfl,
                 by rw [hA4.get 6 rfl, List.isEmpty_map], rfl, nat_le_ble rfl, nat_le_ble rfl, nat_le_ble rfl⟩)
      rcases hStep with ⟨e1, c1, hB, h1', h2', h3', h4', h5', h6', hQ1, hB1, hS1, hH1⟩
      rcases eval_sigMapConsumeOpk_loop u j o rest (ev :: acc) fuel e1 (Nat.le_of_succ_le_succ hFuel)
          h1' h2' h3' h4' h5' h6' with ⟨e', cR, hR, hR5, hQR, hBR, hSR, hHR⟩
      refine ⟨e', _, evalFStmt_whileTrue_pure_step (by simpa using h6) hB hR,
        by simpa [List.reverse_cons, List.append_assoc, ev] using hR5,
        by simp [fcost_add_q_eq, hQ1, hQR],
        by simp only [fcost_add_bulk_eq, Nat.zero_add, List.length_cons]; exact loop_lin_step (k2 := 0) hB1 hBR rfl,
        by simp only [fcost_add_steps_eq, List.length_cons]; exact loop_lin_step (Nat.add_le_add_left hS1 1) hSR rfl,
        by simp only [fcost_add_heap_eq, Nat.zero_add, List.length_cons]; exact loop_lin_step (k2 := 0) hH1 hHR rfl⟩

theorem eval_sigMapConsumeOpkFn {ι : Type} {W : OracleSpec ι}
    {oracleSem : OracleHandler W} {p : FProg} (hRev : p[idSigRevList]? = some revListFn)
    (opks : List ((Nat × Nat × Nat) × OpkEntry)) (u j o : Nat) {fuel : Nat}
    (hFuel : opks.length + 1 ≤ fuel) :
    ∃ e' c, evalFStmt oracleSem p fuel sigMapConsumeOpkFn.body
        (mkCalleeEnv [.list (opks.map fun e => opkEntryToFVal e.1 e.2), .nat u, .nat j, .nat o]) = pure (some (e', c)) ∧
      e' 0 = .list ((opks.map fun e => if e.1 == (u, j, o) then (e.1, { e.2 with consumed := true }) else e).map
        fun e => opkEntryToFVal e.1 e.2) ∧
      c.q = 0 ∧ c.bulk ≤ 6 * opks.length ∧ c.steps ≤ 32 * opks.length + 16 ∧ c.heap ≤ 32 * opks.length + 8 := by
  cases fuel with
  | zero => exact absurd hFuel (Nat.not_le_of_gt (Nat.succ_pos _))
  | succ f =>
      refine evalFStmt_peel_regs_ex (n := 4) (envAgrees_mkCalleeEnv _) rfl fun e1 hA1 _ => ?_
      rcases eval_sigMapConsumeOpk_loop (oracleSem := oracleSem) (p := p) u j o opks [] (f + 1) e1
          (Nat.le_of_succ_le hFuel) (hA1.get 1 rfl) (hA1.get 2 rfl) (hA1.get 3 rfl) (hA1.get 4 rfl)
          (hA1.get 5 rfl) (by rw [hA1.get 6 rfl, List.isEmpty_map]) with ⟨eL, cL, hL, hL5, hQL, hBL, hSL, hHL⟩
      let mapped := opks.map fun e => if e.1 == (u, j, o) then opkEntryToFVal e.1 { e.2 with consumed := true } else opkEntryToFVal e.1 e.2
      rcases eval_revListFn (oracleSem := oracleSem) (p := p) (fuel := f) mapped.reverse
          (by rw [List.length_reverse, List.length_map]; exact Nat.le_of_succ_le_succ hFuel) with
        ⟨eR, cR, hR, hR0, hSR, hBR, hQR, hHR⟩
      have hCall := evalFStmt_call_pure (dst := 0) (fnId := idSigRevList) (args := [5]) (env := eL)
        hRev rfl (by simpa [hL5, mapped] using hR)
      refine ⟨_, _, evalFStmt_seq_pure hL hCall, ?_, by simp [fcost_add_q_eq, hQL, hQR],
        by simp [fcost_add_bulk_eq, hBR]; exact hBL, ?_, ?_⟩
      · simp only [Function.update_self, hR0, List.reverse_reverse, mapped, List.map_map]
        congr 1; exact List.map_congr_left (fun e _ => by dsimp only [Function.comp_apply]; split <;> rfl)
      · simp only [fcost_add_steps_eq]; rw [List.length_reverse, List.length_map] at hSR
        exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add hSL (Nat.add_le_add_left hSR 3)) 4)
          (linLe_sound [opks.length] (4 + (ls 24 0 + 1 + (3 + (ls 6 0 + 6)))) (ls 32 0 + 16) rfl)
      · simp only [fcost_add_heap_eq, Nat.zero_add]; rw [List.length_reverse, List.length_map] at hHR
        exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add hHL hHR) 4)
          (linLe_sound [opks.length] (4 + (ls 24 0 + (ls 7 0 + 4))) (ls 32 0 + 8) rfl)

private theorem eval_sigMapMarkSess_loop {ι : Type} {W : OracleSpec ι}
    {oracleSem : OracleHandler W} {p : FProg} {S : Setup} {α : Type}
    (hSid : p[idSigSidEq]? = some sidEqFn) (sidOf : α → SessionId S) (enc : α → FVal)
    (mark : Bool → α → α)
    (hEnc : ∀ x, ∃ vs : List FVal, vs.length = 13 ∧ enc x = .tuple vs ∧
      vs[0]? = some (sessionIdToFVal (sidOf x)) ∧
      .tuple (vs.set 11 (.bool true)) = enc (mark true x) ∧
      .tuple (vs.set 12 (.bool true)) = enc (mark false x))
    (target : SessionId S) (isTest : Bool) :
    ∀ (xs : List α) (acc : List FVal) (fuel : Nat) (env : FEnv),
      xs.length + 1 ≤ fuel → env 1 = sessionIdToFVal target → env 2 = .bool isTest →
      env 3 = .list (xs.map enc) → env 4 = .list acc → env 5 = .bool (!xs.isEmpty) →
      ∃ e' c, evalFStmt oracleSem p fuel
        (.whileTrue 5 (seqList [.head 6 3, .tail 3 3, .getField 7 6 0, .call 8 idSigSidEq [7, 1],
          .ifTrue 8 (seqList [.constBool 9 true, .ifTrue 2 (.setField 6 6 11 9) (.setField 6 6 12 9)]) .skip,
          .mkCons 4 6 4, .isNil 5 3, .boolNot 5 5])) env = pure (some (e', c)) ∧
        e' 4 = .list ((xs.map fun x => if sidOf x == target then enc (mark isTest x) else enc x).reverse ++ acc) ∧
        c.q = 0 ∧ c.bulk ≤ 13 * xs.length ∧ c.steps ≤ 44 * xs.length + 1 ∧ c.heap ≤ 56 * xs.length
  | [], acc, fuel, env, _, _, _, _, h4, h5 =>
      ⟨env, { steps := 1 }, by cases fuel <;> simp [evalFStmt, FunVM.Syntax.evalFStmtStep, h5],
        by simp [h4], rfl, Nat.zero_le _, Nat.le_refl 1, Nat.zero_le _⟩
  | _ :: _, _, 0, _, hFuel, _, _, _, _, _ => absurd hFuel (Nat.not_le_of_gt (Nat.succ_pos _))
  | _ :: _, _, 1, _, hFuel, _, _, _, _, _ => absurd (Nat.le_of_succ_le_succ hFuel) (Nat.not_le_of_gt (Nat.succ_pos _))
  | x :: rest, acc, fuel + 2, env, hFuel, h1, h2, h3, h4, h5 => by
      rcases hEnc x with ⟨vs, hLen, hxEnc, hvs0, hM11, hM12⟩
      have hA0 : EnvAgrees env [(1, sessionIdToFVal target), (2, .bool isTest), (3, .list (.tuple vs :: rest.map enc)), (4, .list acc)] :=
        .cons h1 (.cons h2 (.cons (by simpa only [List.map_cons, hxEnc] using h3) (.cons h4 .nil)))
      rcases SigEvalBase.runPrefix_sound (n := 2)
          (s := seqList [.head 6 3, .tail 3 3, .getField 7 6 0, .call 8 idSigSidEq [7, 1],
            .ifTrue 8 (seqList [.constBool 9 true, .ifTrue 2 (.setField 6 6 11 9) (.setField 6 6 12 9)]) .skip,
            .mkCons 4 6 4, .isNil 5 3, .boolNot 5 5])
          hA0 rfl with ⟨e0, hPre2, hA0', _⟩
      have hG : evalPureBlock (.getField 7 6 0) e0 =
          some (Function.update e0 7 (sessionIdToFVal (sidOf x)), { steps := 1 }) := by
        simp [evalPureBlock, FunVM.Syntax.evalPureAtom, hA0'.get 6 rfl, hvs0]
      have hA1 := hA0'.update 7 (sessionIdToFVal (sidOf x))
      rcases eval_sidEqFn (oracleSem := oracleSem) (p := p) (sidOf x) target fuel with
        ⟨eSid, cSid, hSidE, hSid0, hSidS, hSidB, hSidQ, hSidH⟩
      have hCall := evalFStmt_call_pure (dst := 8) (fnId := idSigSidEq) (args := [7, 1])
        (env := Function.update e0 7 (sessionIdToFVal (sidOf x)))
        hSid rfl (by rw [show [7, 1].map (Function.update e0 7 (sessionIdToFVal (sidOf x))) = [sessionIdToFVal (sidOf x), sessionIdToFVal target] by
          simp only [List.map_cons, List.map_nil, hA1.get 7 rfl, hA1.get 1 rfl]]; exact hSidE)
      have hA2 := (hA1.update 8 (eSid 0)).rebind 8 (.bool (sidOf x == target))
        (by rw [Function.update_self, hSid0, sid_decide_eq_beq])
      let ev := if sidOf x == target then enc (mark isTest x) else enc x
      have hTail : ∃ e3 c3, evalFStmt oracleSem p (fuel + 1)
          (seqList [.ifTrue 8 (seqList [.constBool 9 true, .ifTrue 2 (.setField 6 6 11 9) (.setField 6 6 12 9)]) .skip,
            .mkCons 4 6 4, .isNil 5 3, .boolNot 5 5]) (Function.update (Function.update e0 7 (sessionIdToFVal (sidOf x))) 8 (eSid 0)) = pure (some (e3, c3)) ∧
          e3 1 = sessionIdToFVal target ∧ e3 2 = .bool isTest ∧ e3 3 = .list (rest.map enc) ∧
          e3 4 = .list (ev :: acc) ∧ e3 5 = .bool (!rest.isEmpty) ∧
          c3.q = 0 ∧ c3.bulk ≤ 13 ∧ c3.steps ≤ 10 ∧ c3.heap ≤ 32 := by
        cases hEq : (sidOf x == target) with
        | false =>
          have hA2' := hA2.rebind_bool 8 rfl hEq
          refine evalFStmt_block_regs_ex hA2' rfl fun e3 hA3 _ =>
            ⟨hA3.get 1 rfl, hA3.get 2 rfl, hA3.get 3 rfl,
             by simp only [ev, hEq, Bool.false_eq_true, ↓reduceIte, hxEnc]; exact hA3.get 4 rfl,
             by rw [hA3.get 5 rfl, List.isEmpty_map],
             rfl, nat_le_ble rfl, nat_le_ble rfl, nat_le_ble rfl⟩
        | true =>
          have hA2' := hA2.rebind_bool 8 rfl hEq
          cases isTest with
          | true =>
            have hB1 : evalPureBlock (.ifTrue 8 (seqList [.constBool 9 true, .ifTrue 2 (.setField 6 6 11 9) (.setField 6 6 12 9)]) .skip)
                (Function.update (Function.update e0 7 (sessionIdToFVal (sidOf x))) 8 (eSid 0)) =
                some (Function.update (Function.update (Function.update (Function.update e0 7 (sessionIdToFVal (sidOf x))) 8 (eSid 0)) 9 (.bool true)) 6 (.tuple (vs.set 11 (.bool true))),
                  { steps := 4, bulk := 13, heap := 17 }) := by
              simp only [seqList, evalPureBlock, hA2'.get 8 rfl, hA2'.get 2 rfl, FunVM.Syntax.evalPureAtom,
                Function.update_of_ne (by decide : (2 : Nat) ≠ 9), Function.update_of_ne (by decide : (6 : Nat) ≠ 9),
                Function.update_self, hA2'.get 6 rfl, hLen, Nat.lt_succ_of_lt (Nat.lt_succ_self 11), ↓reduceIte]; rfl
            have hA2b := (hA2'.update 9 (.bool true)).update 6 (.tuple (vs.set 11 (.bool true)))
            rcases evalFStmt_of_runBlock (oracleSem := oracleSem) (p := p) (fuel + 1) hA2b
                (s := seqList [.mkCons 4 6 4, .isNil 5 3, .boolNot 5 5]) rfl with ⟨e3, hT, hA3, _⟩
            exact ⟨e3, _, evalFStmt_seq_pure (ShcrEvalBase.evalFStmt_of_evalPureBlock (fuel + 1) hB1) hT,
              hA3.get 1 rfl, hA3.get 2 rfl, hA3.get 3 rfl,
              by simp only [ev, hEq, ↓reduceIte, ← hM11]; exact hA3.get 4 rfl,
              by rw [hA3.get 5 rfl, List.isEmpty_map], rfl, nat_le_ble rfl, nat_le_ble rfl, nat_le_ble rfl⟩
          | false =>
            have hB1 : evalPureBlock (.ifTrue 8 (seqList [.constBool 9 true, .ifTrue 2 (.setField 6 6 11 9) (.setField 6 6 12 9)]) .skip)
                (Function.update (Function.update e0 7 (sessionIdToFVal (sidOf x))) 8 (eSid 0)) =
                some (Function.update (Function.update (Function.update (Function.update e0 7 (sessionIdToFVal (sidOf x))) 8 (eSid 0)) 9 (.bool true)) 6 (.tuple (vs.set 12 (.bool true))),
                  { steps := 4, bulk := 13, heap := 17 }) := by
              simp only [seqList, evalPureBlock, hA2'.get 8 rfl, hA2'.get 2 rfl, FunVM.Syntax.evalPureAtom,
                Function.update_of_ne (by decide : (2 : Nat) ≠ 9), Function.update_of_ne (by decide : (6 : Nat) ≠ 9),
                Function.update_self, hA2'.get 6 rfl, hLen, Nat.lt_succ_self 12, ↓reduceIte]; rfl
            have hA2b := (hA2'.update 9 (.bool true)).update 6 (.tuple (vs.set 12 (.bool true)))
            rcases evalFStmt_of_runBlock (oracleSem := oracleSem) (p := p) (fuel + 1) hA2b
                (s := seqList [.mkCons 4 6 4, .isNil 5 3, .boolNot 5 5]) rfl with ⟨e3, hT, hA3, _⟩
            exact ⟨e3, _, evalFStmt_seq_pure (ShcrEvalBase.evalFStmt_of_evalPureBlock (fuel + 1) hB1) hT,
              hA3.get 1 rfl, hA3.get 2 rfl, hA3.get 3 rfl,
              by simp only [ev, hEq, ↓reduceIte, ← hM12]; exact hA3.get 4 rfl,
              by rw [hA3.get 5 rfl, List.isEmpty_map], rfl, nat_le_ble rfl, nat_le_ble rfl, nat_le_ble rfl⟩
      rcases hTail with ⟨e3, c3, hT, h31, h32, h33, h34, h35, hQ3, hB3, hS3, hH3⟩
      have hBody := evalFStmt_peel_pure hPre2
        (evalFStmt_seq_pure (ShcrEvalBase.evalFStmt_of_evalPureBlock (fuel + 1) hG) (evalFStmt_seq_pure hCall hT))
      rcases eval_sigMapMarkSess_loop hSid sidOf enc mark hEnc target isTest rest (ev :: acc) (fuel + 1) e3
          (Nat.le_of_succ_le_succ hFuel) h31 h32 h33 h34 h35 with
        ⟨e', cR, hR, hR4, hQR, hBR, hSR, hHR⟩
      refine ⟨e', _, evalFStmt_whileTrue_pure_step (by simpa using h5) hBody hR,
        by simpa [List.reverse_cons, List.append_assoc, ev] using hR4,
        by simp [fcost_add_q_eq, hSidQ, hQ3, hQR],
        by simp only [fcost_add_bulk_eq, hSidB, Nat.zero_add, List.length_cons]; exact loop_lin_step (k2 := 0) hB3 hBR rfl,
        by simp only [fcost_add_steps_eq, List.length_cons, Nat.zero_add]; exact loop_lin_step (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_left hSidS 4) hS3) 1) 2) 1) hSR rfl,
        by simp only [fcost_add_heap_eq, Nat.zero_add, List.length_cons]; exact loop_lin_step (k2 := 0) (Nat.add_le_add hSidH hH3) hHR rfl⟩

theorem eval_sigMapMarkSessFn_gen {ι : Type} {W : OracleSpec ι}
    {oracleSem : OracleHandler W} {p : FProg} {S : Setup} {α : Type}
    (hSid : p[idSigSidEq]? = some sidEqFn) (hRev : p[idSigRevList]? = some revListFn)
    (sidOf : α → SessionId S) (enc : α → FVal) (mark : Bool → α → α)
    (hEnc : ∀ x, ∃ vs : List FVal, vs.length = 13 ∧ enc x = .tuple vs ∧
      vs[0]? = some (sessionIdToFVal (sidOf x)) ∧
      .tuple (vs.set 11 (.bool true)) = enc (mark true x) ∧
      .tuple (vs.set 12 (.bool true)) = enc (mark false x))
    (xs : List α) (target : SessionId S) (isTest : Bool) {fuel : Nat}
    (hFuel : xs.length + 1 ≤ fuel) :
    ∃ e' c, evalFStmt oracleSem p fuel sigMapMarkSessFn.body
        (mkCalleeEnv [.list (xs.map enc), sessionIdToFVal target, .bool isTest]) = pure (some (e', c)) ∧
      e' 0 = .list ((xs.map fun x => if sidOf x == target then mark isTest x else x).map enc) ∧
      c.q = 0 ∧ c.bulk ≤ 13 * xs.length ∧ c.steps ≤ 50 * xs.length + 16 ∧ c.heap ≤ 64 * xs.length + 8 := by
  cases fuel with
  | zero => exact absurd hFuel (Nat.not_le_of_gt (Nat.succ_pos _))
  | succ f =>
      refine evalFStmt_peel_regs_ex (n := 4) (envAgrees_mkCalleeEnv _) rfl fun e1 hA1 _ => ?_
      rcases eval_sigMapMarkSess_loop (oracleSem := oracleSem) hSid sidOf enc mark hEnc target isTest xs [] (f + 1) e1 hFuel
          (hA1.get 1 rfl) (hA1.get 2 rfl) (hA1.get 3 rfl) (hA1.get 4 rfl)
          (by rw [hA1.get 5 rfl, List.isEmpty_map]) with ⟨eL, cL, hL, hL4, hQL, hBL, hSL, hHL⟩
      let mapped := xs.map fun x => if sidOf x == target then enc (mark isTest x) else enc x
      rcases eval_revListFn (oracleSem := oracleSem) (p := p) (fuel := f) mapped.reverse
          (by rw [List.length_reverse, List.length_map]; exact Nat.le_of_succ_le_succ hFuel) with
        ⟨eR, cR, hR, hR0, hSR, hBR, hQR, hHR⟩
      have hCall := evalFStmt_call_pure (dst := 0) (fnId := idSigRevList) (args := [4]) (env := eL)
        hRev rfl (by simpa [hL4, mapped] using hR)
      refine ⟨_, _, evalFStmt_seq_pure hL hCall, ?_, by simp [fcost_add_q_eq, hQL, hQR],
        by simp [fcost_add_bulk_eq, hBR]; exact hBL, ?_, ?_⟩
      · simp only [Function.update_self, hR0, List.reverse_reverse, mapped, List.map_map]
        congr 1; exact List.map_congr_left (fun x _ => by dsimp only [Function.comp_apply]; split <;> rfl)
      · simp only [fcost_add_steps_eq]; rw [List.length_reverse, List.length_map] at hSR
        exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add hSL (Nat.add_le_add_left hSR 3)) 4)
          (linLe_sound [xs.length] (4 + (ls 44 0 + 1 + (3 + (ls 6 0 + 6)))) (ls 50 0 + 16) rfl)
      · simp only [fcost_add_heap_eq, Nat.zero_add]; rw [List.length_reverse, List.length_map] at hHR
        exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add hHL hHR) 4)
          (linLe_sound [xs.length] (4 + (ls 56 0 + (ls 7 0 + 4))) (ls 64 0 + 8) rfl)

private theorem eval_sigSpkMinted_loop {ι : Type} {W : OracleSpec ι}
    {oracleSem : OracleHandler W} {p : FProg} (u : Nat) (pk : Bytes) (isPq : Bool) :
    ∀ (spks : List ((Nat × Nat) × SpkBundleEntry)) (fuel : Nat) (env : FEnv),
      spks.length ≤ fuel → env 0 = .bool false → env 1 = .nat u → env 2 = .bytes pk →
      env 3 = .bool isPq → env 4 = .list (spks.map fun e => spkEntryToFVal e.1 e.2) →
      env 5 = .bool (!spks.isEmpty) →
      ∃ e' c, evalFStmt oracleSem p fuel
        (.whileTrue 5 (seqList [.head 6 4, .tail 4 4, .getField 7 6 0, .natOp 8 .eq 7 1,
          .ifTrue 8 (seqList [.ifTrue 3 (.getField 9 6 5) (.getField 9 6 3), .bytesEq 8 9 2]) .skip,
          .ifTrue 8 (seqList [.constBool 0 true, .constBool 5 false]) (seqList [.isNil 5 4, .boolNot 5 5])]))
        env = pure (some (e', c)) ∧
        e' 0 = .bool (spks.any fun e => e.1.1 == u && (if isPq then e.2.pqspkPk else e.2.spkPk) == pk) ∧
        c.q = 0 ∧ c.steps ≤ 18 * spks.length + 1 ∧ c.heap ≤ 8 * spks.length ∧
        (∀ {maxB : Nat}, pk.length ≤ maxB →
          (∀ e ∈ spks, e.2.spkPk.length ≤ maxB ∧ e.2.pqspkPk.length ≤ maxB) →
          c.bulk ≤ spks.length * maxB)
  | [], fuel, env, _, h0, _, _, _, _, h5 =>
      ⟨env, { steps := 1 }, by cases fuel <;> simp [evalFStmt, FunVM.Syntax.evalFStmtStep, h5],
        by simp [h0], rfl, Nat.le_refl 1, Nat.zero_le _, fun _ _ => Nat.zero_le _⟩
  | e :: rest, fuel + 1, env, hFuel, h0, h1, h2, h3, h4, h5 => by
      let fld := if isPq then e.2.pqspkPk else e.2.spkPk
      have hA0 : EnvAgrees env [(0, .bool false), (1, .nat u), (2, .bytes pk), (3, .bool isPq),
          (4, .list (spkEntryToFVal e.1 e.2 :: rest.map fun x => spkEntryToFVal x.1 x.2))] :=
        .cons h0 (.cons h1 (.cons h2 (.cons h3 (.cons h4 .nil))))
      have hStep : ∃ e1 c1, evalFStmt oracleSem p fuel
          (seqList [.head 6 4, .tail 4 4, .getField 7 6 0, .natOp 8 .eq 7 1,
            .ifTrue 8 (seqList [.ifTrue 3 (.getField 9 6 5) (.getField 9 6 3), .bytesEq 8 9 2]) .skip,
            .ifTrue 8 (seqList [.constBool 0 true, .constBool 5 false]) (seqList [.isNil 5 4, .boolNot 5 5])]) env = pure (some (e1, c1)) ∧
          e1 0 = .bool (e.1.1 == u && fld == pk) ∧ e1 1 = .nat u ∧ e1 2 = .bytes pk ∧
          e1 3 = .bool isPq ∧ e1 4 = .list (rest.map fun x => spkEntryToFVal x.1 x.2) ∧
          e1 5 = .bool (!(e.1.1 == u && fld == pk) && !rest.isEmpty) ∧
          c1.q = 0 ∧ c1.steps ≤ 16 ∧ c1.heap ≤ 8 ∧ c1.bulk ≤ max fld.length pk.length := by
        refine evalFStmt_peel_regs_ex (n := 4) hA0 rfl fun e1 hA1 _ => ?_
        cases hU : (e.1.1 == u) with
        | false =>
          have hA1' := hA1.rebind_bool 8 rfl hU
          refine evalFStmt_block_regs_ex hA1' rfl fun e2 hA2 _ =>
            ⟨by simpa only [hU, Bool.false_and] using hA2.get 0 rfl,
             hA2.get 1 rfl, hA2.get 2 rfl, hA2.get 3 rfl, hA2.get 4 rfl,
             by simpa only [hU, Bool.false_and, Bool.not_false, Bool.true_and, List.isEmpty_map] using hA2.get 5 rfl,
             rfl, nat_le_ble rfl, nat_le_ble rfl, Nat.zero_le _⟩
        | true =>
          have hA1' := hA1.rebind_bool 8 rfl hU
          cases isPq <;> (
            refine evalFStmt_peel_regs_ex (n := 1) hA1' rfl fun e2 hA2 _ => ?_
            cases hK : (fld == pk) <;> (
              have hA2' := hA2.rebind_bool 8 rfl hK
              refine evalFStmt_block_regs_ex hA2' rfl fun e3 hA3 _ =>
                ⟨by simpa only [hU, hK, Bool.true_and] using hA3.get 0 rfl,
                 hA3.get 1 rfl, hA3.get 2 rfl, hA3.get 3 rfl, hA3.get 4 rfl,
                 by simpa only [hU, hK, Bool.true_and, Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and, List.isEmpty_map] using hA3.get 5 rfl,
                 rfl, nat_le_ble rfl, nat_le_ble rfl,
                 by simp only [fcost_add_bulk_eq, Nat.zero_add, Nat.add_zero]; exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_max_right _ _)⟩))
      rcases hStep with ⟨e1, c1, hB, h0', h1', h2', h3', h4', h5', hQ1, hS1, hH1, hBk1⟩
      cases hHit : (e.1.1 == u && fld == pk) with
      | true =>
          have hDone : ∀ body, evalFStmt oracleSem p fuel (.whileTrue 5 body) e1 = pure (some (e1, { steps := 1 })) :=
            fun _ => FunVM.Syntax.evalFStmt_whileTrue_false _ _ _ _ _ _ (by simpa [hHit] using h5')
          refine ⟨e1, _, evalFStmt_whileTrue_pure_step (by simpa using h5) hB (hDone _),
            by simpa [List.any_cons, fld, hHit] using h0', by simp [fcost_add_q_eq, hQ1],
            by simp only [fcost_add_steps_eq, List.length_cons]; exact loop_lin_done (Nat.add_le_add_right (Nat.add_le_add_left hS1 1) 1) rfl,
            by simp only [fcost_add_heap_eq, Nat.zero_add, Nat.add_zero, List.length_cons]; exact loop_lin_done (a := 8) (k2 := 0) hH1 rfl, ?_⟩
          intro maxB hPk hSpk
          simp only [fcost_add_bulk_eq, Nat.zero_add, Nat.add_zero, List.length_cons, Nat.succ_mul]
          have hFld : fld.length ≤ maxB := by have hm := hSpk e List.mem_cons_self; cases isPq <;> [exact hm.1; exact hm.2]
          exact Nat.le_trans hBk1 (Nat.le_trans (Nat.max_le.mpr ⟨hFld, hPk⟩) (Nat.le_add_left maxB _))
      | false =>
          rcases eval_sigSpkMinted_loop u pk isPq rest fuel e1 (Nat.le_of_succ_le_succ hFuel)
              (by simpa [hHit] using h0') h1' h2' h3' h4' (by simpa [hHit] using h5') with
            ⟨e', cR, hR, hR0, hQR, hSR, hHR, hBkR⟩
          refine ⟨e', _, evalFStmt_whileTrue_pure_step (by simpa using h5) hB hR,
            by simpa [List.any_cons, fld, hHit] using hR0, by simp [fcost_add_q_eq, hQ1, hQR],
            by simp only [fcost_add_steps_eq, List.length_cons]; exact loop_lin_step (Nat.add_le_add_left hS1 1) hSR rfl,
            by simp only [fcost_add_heap_eq, Nat.zero_add, List.length_cons]; exact loop_lin_step (k2 := 0) hH1 hHR rfl, ?_⟩
          intro maxB hPk hSpk
          simp only [fcost_add_bulk_eq, Nat.zero_add, List.length_cons, Nat.succ_mul]
          have hFld : fld.length ≤ maxB := by have hm := hSpk e List.mem_cons_self; cases isPq <;> [exact hm.1; exact hm.2]
          rw [Nat.add_comm (rest.length * maxB) maxB]
          exact Nat.add_le_add (Nat.le_trans hBk1 (Nat.max_le.mpr ⟨hFld, hPk⟩))
            (hBkR hPk (fun x hx => hSpk x (List.mem_cons_of_mem _ hx)))

theorem eval_sigSpkMintedFn {ι : Type} {W : OracleSpec ι}
    {oracleSem : OracleHandler W} {p : FProg}
    (spks : List ((Nat × Nat) × SpkBundleEntry)) (u : Nat) (pk : Bytes) (isPq : Bool)
    {fuel : Nat} (hFuel : spks.length ≤ fuel) :
    ∃ e' c, evalFStmt oracleSem p fuel sigSpkMintedFn.body
        (mkCalleeEnv [.list (spks.map fun e => spkEntryToFVal e.1 e.2), .nat u, .bytes pk, .bool isPq]) = pure (some (e', c)) ∧
      e' 0 = .bool (spks.any fun e => e.1.1 == u && (if isPq then e.2.pqspkPk else e.2.spkPk) == pk) ∧
      c.q = 0 ∧ c.steps ≤ 18 * spks.length + 8 ∧ c.heap ≤ 8 * spks.length + 6 ∧
      (∀ {maxB : Nat}, pk.length ≤ maxB →
        (∀ e ∈ spks, e.2.spkPk.length ≤ maxB ∧ e.2.pqspkPk.length ≤ maxB) →
        c.bulk ≤ spks.length * maxB) := by
  refine evalFStmt_peel_regs_ex (n := 4) (envAgrees_mkCalleeEnv _) rfl fun e1 hA1 _ => ?_
  rcases eval_sigSpkMinted_loop (oracleSem := oracleSem) (p := p) u pk isPq spks fuel e1 hFuel
      (hA1.get 0 rfl) (hA1.get 1 rfl) (hA1.get 2 rfl) (hA1.get 3 rfl) (hA1.get 4 rfl)
      (by rw [hA1.get 5 rfl, List.isEmpty_map]) with ⟨e', cL, hL, h0, hQ, hS, hH, hBk⟩
  exact ⟨e', cL, hL, h0, by simp [fcost_add_q_eq, hQ],
    by simp only [fcost_add_steps_eq]; exact costLe_add_const (Nat.le_refl 4) hS rfl,
    by simp only [fcost_add_heap_eq]; exact costLe_add_const (k2 := 0) (Nat.le_refl 6) hH rfl,
    fun hPk hSpk => by simp only [fcost_add_bulk_eq, Nat.zero_add]; exact hBk hPk hSpk⟩

/-! ## 2. Oracle-Calling SPK Secret Lookup (`sigLookupSpkSkFn`) -/

@[expose] def sigLookupSpkSkSpkLoop {ι : Type} {W : OracleSpec ι}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (wSpk : Bytes) : List ((Nat × Nat) × SpkBundleEntry) → OracleComp (unifSpec + W) (Option Bytes)
  | [] => pure none
  | (_, b) :: rest => do
      let p1 ← emitPrim (.pow8 b.spkPk)
      if p1 == wSpk then pure (some b.spkSk) else sigLookupSpkSkSpkLoop emitPrim wSpk rest

@[expose] def sigLookupSpkSkSpec {ι : Type} {W : OracleSpec ι}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (spks : List ((Nat × Nat) × SpkBundleEntry)) (advKeyPows : List (Bytes × Bytes))
    (spkPk : Bytes) : OracleComp (unifSpec + W) Bytes := do
  let wSpk ← emitPrim (.pow8 spkPk)
  match ← sigLookupSpkSkSpkLoop emitPrim wSpk spks with
  | some sk => pure sk
  | none =>
      match advKeyPows.find? (fun p => p.2 == wSpk) with
      | some (sk, _) => pure sk
      | none => pure []

private theorem eval_lookupAdv_loop {ι : Type} {W : OracleSpec ι}
    {oracleSem : OracleHandler W} {p : FProg} (wSpk : Bytes) :
    ∀ (adv : List (Bytes × Bytes)) (fuel : Nat) (env : FEnv),
      adv.length ≤ fuel → env 0 = .bytes [] → env 3 = .bytes wSpk →
      env 4 = .list (adv.map advKeyPowToFVal) → env 6 = .bool (!adv.isEmpty) →
      ∃ e' c, evalFStmt oracleSem p fuel
        (.whileTrue 6 (seqList [.head 7 4, .tail 4 4, .getField 8 7 1, .bytesEq 10 8 3,
          .ifTrue 10 (seqList [.getField 0 7 0, .constBool 6 false]) (seqList [.isNil 6 4, .boolNot 6 6])]))
        env = pure (some (e', c)) ∧
        e' 0 = .bytes (match adv.find? (fun p => p.2 == wSpk) with | some (sk, _) => sk | none => []) ∧
        c.q = 0 ∧ c.steps ≤ 14 * adv.length + 1 ∧ c.heap ≤ 8 * adv.length ∧
        (∀ {maxB : Nat}, wSpk.length ≤ maxB → (∀ x ∈ adv, x.2.length ≤ maxB) → c.bulk ≤ adv.length * maxB)
  | [], fuel, env, _, h0, _, _, h6 =>
      ⟨env, { steps := 1 }, by cases fuel <;> simp [evalFStmt, FunVM.Syntax.evalFStmtStep, h6],
        by simp [h0], rfl, Nat.le_refl 1, Nat.zero_le _, fun _ _ => Nat.zero_le _⟩
  | x :: rest, fuel + 1, env, hFuel, h0, h3, h4, h6 => by
      have hA0 : EnvAgrees env [(0, .bytes []), (3, .bytes wSpk), (4, .list (advKeyPowToFVal x :: rest.map advKeyPowToFVal))] :=
        .cons h0 (.cons h3 (.cons h4 .nil))
      have hStep : ∃ e1 c1, evalFStmt oracleSem p fuel
          (seqList [.head 7 4, .tail 4 4, .getField 8 7 1, .bytesEq 10 8 3,
            .ifTrue 10 (seqList [.getField 0 7 0, .constBool 6 false]) (seqList [.isNil 6 4, .boolNot 6 6])]) env = pure (some (e1, c1)) ∧
          e1 0 = .bytes (if x.2 == wSpk then x.1 else []) ∧ e1 3 = .bytes wSpk ∧
          e1 4 = .list (rest.map advKeyPowToFVal) ∧ e1 6 = .bool (!(x.2 == wSpk) && !rest.isEmpty) ∧
          c1.q = 0 ∧ c1.steps ≤ 12 ∧ c1.heap ≤ 8 ∧ c1.bulk ≤ min x.2.length wSpk.length := by
        refine evalFStmt_peel_regs_ex (n := 4) hA0 rfl fun e1 hA1 _ => ?_
        cases hEq : (x.2 == wSpk) <;> (
          have hA1' := hA1.rebind_bool 10 rfl hEq
          refine evalFStmt_block_regs_ex hA1' rfl fun e2 hA2 _ =>
            ⟨by simp only [Bool.false_eq_true, ↓reduceIte]; exact hA2.get 0 rfl, hA2.get 3 rfl, hA2.get 4 rfl,
             by simpa only [Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and, List.isEmpty_map] using hA2.get 6 rfl,
             rfl, nat_le_ble rfl, nat_le_ble rfl, by simp only [fcost_add_bulk_eq, Nat.zero_add, Nat.add_zero]; exact Nat.le_refl _⟩)
      rcases hStep with ⟨e1, c1, hB, h0', h3', h4', h6', hQ1, hS1, hH1, hBk1⟩
      cases hEq : (x.2 == wSpk) with
      | true =>
          have hDone : ∀ body, evalFStmt oracleSem p fuel (.whileTrue 6 body) e1 = pure (some (e1, { steps := 1 })) :=
            fun _ => FunVM.Syntax.evalFStmt_whileTrue_false _ _ _ _ _ _ (by simpa [hEq] using h6')
          refine ⟨e1, _, evalFStmt_whileTrue_pure_step (by simpa using h6) hB (hDone _),
            by simpa [List.find?_cons, hEq] using h0', by simp [fcost_add_q_eq, hQ1],
            by simp only [fcost_add_steps_eq, List.length_cons]; exact loop_lin_done (Nat.add_le_add_right (Nat.add_le_add_left hS1 1) 1) rfl,
            by simp only [fcost_add_heap_eq, Nat.zero_add, Nat.add_zero, List.length_cons]; exact loop_lin_done (a := 8) (k2 := 0) hH1 rfl, ?_⟩
          intro maxB hW _; simp only [fcost_add_bulk_eq, Nat.zero_add, Nat.add_zero, List.length_cons, Nat.succ_mul]
          exact Nat.le_trans hBk1 (Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans hW (Nat.le_add_left maxB _)))
      | false =>
          rcases eval_lookupAdv_loop wSpk rest fuel e1 (Nat.le_of_succ_le_succ hFuel)
              (by simpa [hEq] using h0') h3' h4' (by simpa [hEq] using h6') with
            ⟨e', cR, hR, hR0, hQR, hSR, hHR, hBkR⟩
          refine ⟨e', _, evalFStmt_whileTrue_pure_step (by simpa using h6) hB hR,
            by simpa [List.find?_cons, hEq] using hR0, by simp [fcost_add_q_eq, hQ1, hQR],
            by simp only [fcost_add_steps_eq, List.length_cons]; exact loop_lin_step (Nat.add_le_add_left hS1 1) hSR rfl,
            by simp only [fcost_add_heap_eq, Nat.zero_add, List.length_cons]; exact loop_lin_step (k2 := 0) hH1 hHR rfl, ?_⟩
          intro maxB hW hAdv; simp only [fcost_add_bulk_eq, Nat.zero_add, List.length_cons, Nat.succ_mul]
          rw [Nat.add_comm (rest.length * maxB) maxB]
          exact Nat.add_le_add (Nat.le_trans hBk1 (Nat.le_trans (Nat.min_le_right _ _) hW))
            (hBkR hW (fun y hy => hAdv y (List.mem_cons_of_mem _ hy)))

theorem eval_call_pow8_sig {ι : Type} {W : OracleSpec ι}
    {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
    {emitSig : (q : SignalPqxdh.SigQuery) → OracleComp (unifSpec + W) Bytes}
    {emitDdh : (q : SignalPqxdh.DdhQuery) → OracleComp (unifSpec + W) Bool}
    {oracleSem : OracleHandler W}
    {qCostPrim : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost}
    {qCostSig : (q : SignalPqxdh.SigQuery) → Bytes → Nat → Nat → FCost}
    {qCostDdh : (q : SignalPqxdh.DdhQuery) → Bool → Nat → Nat → FCost}
    {cS cB cH : Nat}
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : PrimCostBounded qCostPrim cS cB cH) (tO : Nat) (S : Setup) (b : QueryBudget)
    {fuel : Nat} (dst arg : Nat) (env : FEnv) (pk : Bytes) (hArg : env arg = .bytes pk) :
    EvalOk oracleSem (sigFProg tO S b) (fuel + 1)
      (.call dst (cryptoBaseId + idPrimPow8) [arg]) env (emitPrim (.pow8 pk))
      (fun p1 e2 c => e2 = Function.update env dst (.bytes p1) ∧ p1 ∈ support (emitPrim (.pow8 pk)) ∧
        c.q ≤ 1 ∧
        (∀ {maxB : Nat}, 2 ^ 17 ≤ maxB → pk.length ≤ maxB →
          c.steps ≤ primUnitStep (cS + 2) maxB + 2 ∧ c.bulk ≤ primUnitBulk cB maxB ∧
          c.heap ≤ primUnitHeap (cH + 3) maxB + 2)) := by
  have hFn : (sigFProg tO S b)[cryptoBaseId + idPrimPow8]? = some (primSigDdhFnOf (.pow8 pk)) :=
    primSigDdhInstalled_primFn (sigFProg_primSigDdhInstalled tO S b) (.pow8 pk)
  have hEnv : mkCalleeEnv (List.map env [arg]) = mkCalleeEnv (FunVM.Lib.Crypto.primQueryArgs (.pow8 pk)) := by
    simp [hArg, FunVM.Lib.Crypto.primQueryArgs]
  refine EvalOk.call hFn rfl ?_
  rw [hEnv]
  refine (eval_primSigDdhFn_ok hO hC (sigFProg tO S b) fuel (.pow8 pk)).conseq rfl (fun p1 eP cP h => ?_)
  rcases h with ⟨hP0, hPsup, hPq, hPs, hPb, hPh⟩
  have hOvS : (primSigDdhOverhead (.pow8 pk)).steps ≤ 20 := nat_le_ble rfl
  have hOvH : (primSigDdhOverhead (.pow8 pk)).heap ≤ 32 := nat_le_ble rfl
  refine ⟨by rw [hP0]; rfl, hPsup, by simpa [fcost_add_q_eq] using hPq, fun {maxB} hB hPk => ?_⟩
  have hCap := primCap_pow8_le hPk
  refine ⟨?_, ?_, ?_⟩
  · simp only [fcost_add_steps_eq, primUnitStep]
    have h1 : cP.steps ≤ 20 + 64 * cS * maxB :=
      Nat.le_trans hPs (Nat.add_le_add hOvS (Nat.le_trans (Nat.mul_le_mul_left cS hCap) (ShcrKoskHelpers.mul_primCapBound_le hB)))
    refine Nat.le_trans (Nat.add_le_add_left h1 3) ?_
    rw [show 3 + (20 + 64 * cS * maxB) = 64 * cS * maxB + (3 + 20) by ac_rfl, Nat.add_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_right maxB (Nat.mul_le_mul_left 64 (Nat.le_add_right cS 2))) (Nat.le_of_ble_eq_true rfl)
  · simp only [fcost_add_bulk_eq, Nat.zero_add, primUnitBulk]
    exact Nat.le_trans hPb (Nat.le_trans (Nat.mul_le_mul_left cB hCap)
      (Nat.le_trans (ShcrKoskHelpers.mul_primCapBound_le hB) (Nat.le_add_right _ 64)))
  · simp only [fcost_add_heap_eq, Nat.zero_add, primUnitHeap]
    have h1 : cP.heap ≤ 32 + 64 * cH * maxB :=
      Nat.le_trans hPh (Nat.add_le_add hOvH (Nat.le_trans (Nat.mul_le_mul_left cH hCap) (ShcrKoskHelpers.mul_primCapBound_le hB)))
    refine Nat.le_trans h1 ?_; rw [Nat.add_comm 32, Nat.add_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_right maxB (Nat.mul_le_mul_left 64 (Nat.le_add_right cH 3))) (Nat.le_of_ble_eq_true rfl)

private structure LookupSpkLoopPost {ι : Type} {W : OracleSpec ι}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (cS cB cH : Nat) (adv : List (Bytes × Bytes)) (wSpk : Bytes)
    (spks : List ((Nat × Nat) × SpkBundleEntry)) (res : Option Bytes) (e' : FEnv) (c : FCost) : Prop where
  e0    : e' 0 = .bytes (res.getD [])
  e1    : e' 1 = .list (adv.map advKeyPowToFVal)
  e3    : e' 3 = .bytes wSpk
  e5    : e' 5 = .bool res.isSome
  mem   : ∀ sk, res = some sk → ∃ e ∈ spks, e.2.spkSk = sk
  qLe   : c.q ≤ spks.length
  costs : ∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → wSpk.length ≤ maxB →
    (∀ e ∈ spks, e.2.spkPk.length ≤ maxB) →
    c.steps ≤ spks.length * (primUnitStep (cS + 2) maxB + 24) + 1 ∧
    c.bulk ≤ spks.length * (primUnitBulk cB maxB + maxB) ∧
    c.heap ≤ spks.length * (primUnitHeap (cH + 3) maxB + 24)

private theorem eval_lookupSpk_loop {ι : Type} {W : OracleSpec ι}
    {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
    {emitSig : (q : SignalPqxdh.SigQuery) → OracleComp (unifSpec + W) Bytes}
    {emitDdh : (q : SignalPqxdh.DdhQuery) → OracleComp (unifSpec + W) Bool}
    {oracleSem : OracleHandler W}
    {qCostPrim : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost}
    {qCostSig : (q : SignalPqxdh.SigQuery) → Bytes → Nat → Nat → FCost}
    {qCostDdh : (q : SignalPqxdh.DdhQuery) → Bool → Nat → Nat → FCost}
    {cS cB cH : Nat}
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : PrimCostBounded qCostPrim cS cB cH) (tO : Nat) (S : Setup) (b : QueryBudget)
    (adv : List (Bytes × Bytes)) (wSpk : Bytes) :
    ∀ (spks : List ((Nat × Nat) × SpkBundleEntry)) (fuel : Nat) (env : FEnv),
      spks.length + 1 ≤ fuel → env 0 = .bytes [] → env 1 = .list (adv.map advKeyPowToFVal) →
      env 3 = .bytes wSpk → env 4 = .list (spks.map fun e => spkEntryToFVal e.1 e.2) →
      env 5 = .bool false → env 6 = .bool (!spks.isEmpty) →
      EvalOk oracleSem (sigFProg tO S b) fuel
        (.whileTrue 6 (seqList [.head 7 4, .tail 4 4, .getField 8 7 3,
          .call 9 (cryptoBaseId + idPrimPow8) [8], .bytesEq 10 9 3,
          .ifTrue 10 (seqList [.getField 0 7 2, .constBool 5 true, .constBool 6 false])
            (seqList [.isNil 6 4, .boolNot 6 6])]))
        env (sigLookupSpkSkSpkLoop emitPrim wSpk spks)
        (LookupSpkLoopPost emitPrim cS cB cH adv wSpk spks)
  | [], fuel, env, _, h0, h1, h3, _, h5, h6 =>
      EvalOk.whileTrue_false (by simpa using h6)
        ⟨by simp [h0], h1, h3, by simp [h5], (fun _ h => by cases h), Nat.zero_le _,
          fun _ _ _ _ => ⟨Nat.le_add_left 1 _, Nat.zero_le _, Nat.zero_le _⟩⟩
  | _ :: _, 0, _, hFuel, _, _, _, _, _, _ => absurd hFuel (Nat.not_le_of_gt (Nat.succ_pos _))
  | _ :: _, 1, _, hFuel, _, _, _, _, _, _ => absurd (Nat.le_of_succ_le_succ hFuel) (Nat.not_le_of_gt (Nat.succ_pos _))
  | e :: rest, fuel + 2, env, hFuel, h0, h1, h3, h4, h5, h6 => by
      have hA0 : EnvAgrees env [(0, .bytes []), (1, .list (adv.map advKeyPowToFVal)), (3, .bytes wSpk),
          (4, .list (spkEntryToFVal e.1 e.2 :: rest.map fun x => spkEntryToFVal x.1 x.2)), (5, .bool false)] :=
        .cons h0 (.cons h1 (.cons h3 (.cons h4 (.cons h5 .nil))))
      have hBody : EvalOk oracleSem (sigFProg tO S b) (fuel + 1)
          (seqList [.head 7 4, .tail 4 4, .getField 8 7 3,
            .call 9 (cryptoBaseId + idPrimPow8) [8], .bytesEq 10 9 3,
            .ifTrue 10 (seqList [.getField 0 7 2, .constBool 5 true, .constBool 6 false])
              (seqList [.isNil 6 4, .boolNot 6 6])])
          env (emitPrim (.pow8 e.2.spkPk))
          (fun p1 e3 cBody =>
            e3 0 = .bytes (if p1 == wSpk then e.2.spkSk else []) ∧
            e3 1 = .list (adv.map advKeyPowToFVal) ∧ e3 3 = .bytes wSpk ∧
            e3 4 = .list (rest.map fun x => spkEntryToFVal x.1 x.2) ∧
            e3 5 = .bool (p1 == wSpk) ∧ e3 6 = .bool (!(p1 == wSpk) && !rest.isEmpty) ∧
            cBody.q ≤ 1 ∧
            (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → wSpk.length ≤ maxB → e.2.spkPk.length ≤ maxB →
              cBody.steps ≤ primUnitStep (cS + 2) maxB + 22 ∧
              cBody.bulk ≤ primUnitBulk cB maxB + maxB ∧
              cBody.heap ≤ primUnitHeap (cH + 3) maxB + 22)) := by
        refine evalOk_peel_regs (n := 3) hA0 rfl fun e1 hA1 _ => ?_
        have hCall := eval_call_pow8_sig hO hC tO S b (fuel := fuel) 9 8 e1 e.2.spkPk (hA1.get 8 rfl)
        have hPostTail : ∀ p1 e2 (c1 : FCost),
            (e2 = Function.update e1 9 (.bytes p1) ∧ p1 ∈ support (emitPrim (.pow8 e.2.spkPk)) ∧ c1.q ≤ 1 ∧
              ∀ {maxB : Nat}, 2 ^ 17 ≤ maxB → e.2.spkPk.length ≤ maxB →
                c1.steps ≤ primUnitStep (cS + 2) maxB + 2 ∧ c1.bulk ≤ primUnitBulk cB maxB ∧
                c1.heap ≤ primUnitHeap (cH + 3) maxB + 2) →
            EvalOk oracleSem (sigFProg tO S b) (fuel + 1)
              (seqList [.bytesEq 10 9 3,
                .ifTrue 10 (seqList [.getField 0 7 2, .constBool 5 true, .constBool 6 false])
                  (seqList [.isNil 6 4, .boolNot 6 6])]) e2 (pure p1)
              (fun p' e3 c3 => p' = p1 ∧
                e3 0 = .bytes (if p1 == wSpk then e.2.spkSk else []) ∧
                e3 1 = .list (adv.map advKeyPowToFVal) ∧ e3 3 = .bytes wSpk ∧
                e3 4 = .list (rest.map fun x => spkEntryToFVal x.1 x.2) ∧
                e3 5 = .bool (p1 == wSpk) ∧ e3 6 = .bool (!(p1 == wSpk) && !rest.isEmpty) ∧
                c3.q = 0 ∧ c3.steps ≤ 12 ∧ c3.heap ≤ 10 ∧ c3.bulk ≤ min p1.length wSpk.length) := by
          intro p1 e2 _ ⟨he2, _, _, _⟩
          have hA2 := he2 ▸ hA1.update 9 (.bytes p1)
          refine evalOk_peel_regs (n := 1) hA2 rfl fun e2' hA2' _ => ?_
          cases hEq : (p1 == wSpk) with
          | false =>
            have hA2'' := hA2'.rebind_bool 10 rfl hEq
            refine evalOk_of_runBlock hA2'' rfl rfl fun e3 hA3 _ =>
              ⟨rfl, by simp only [Bool.false_eq_true, ↓reduceIte]; exact hA3.get 0 rfl,
               hA3.get 1 rfl, hA3.get 3 rfl, hA3.get 4 rfl, hA3.get 5 rfl,
               by simpa only [Bool.not_false, Bool.true_and, List.isEmpty_map] using hA3.get 6 rfl,
               rfl, nat_le_ble rfl, nat_le_ble rfl,
               by simp only [fcost_add_bulk_eq, Nat.zero_add, Nat.add_zero]; exact Nat.le_refl _⟩
          | true =>
            have hA2'' := hA2'.rebind_bool 10 rfl hEq
            refine evalOk_of_runBlock hA2'' rfl rfl fun e3 hA3 _ =>
              ⟨rfl, by simp only [↓reduceIte]; exact hA3.get 0 rfl,
               hA3.get 1 rfl, hA3.get 3 rfl, hA3.get 4 rfl, hA3.get 5 rfl,
               by simpa only [Bool.not_true, Bool.false_and] using hA3.get 6 rfl,
               rfl, nat_le_ble rfl, nat_le_ble rfl,
               by simp only [fcost_add_bulk_eq, Nat.zero_add, Nat.add_zero]; exact Nat.le_refl _⟩
        refine (EvalOk.seq hCall hPostTail).conseq (by simp) ?_
        rintro _ _ _ ⟨p1, _, c1, c3, ⟨_, _, hq1, hc1⟩, ⟨rfl, h30, h31, h33, h34, h35, h36, hq3, hs3, hh3, hbk3⟩, rfl⟩
        refine ⟨h30, h31, h33, h34, h35, h36, by simpa [fcost_add_q_eq, hq3] using hq1, fun {maxB} _ hB hW hPk => ?_⟩
        rcases hc1 hB hPk with ⟨hs1, hb1, hh1⟩
        exact ⟨by simp only [fcost_add_steps_eq]
                  exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add hs1 hs3) 3)
                    (linLe_sound [primUnitStep (cS + 2) maxB] (3 + (lv 0 + 2 + 12)) (lv 0 + 22) rfl),
          by simp only [fcost_add_bulk_eq, Nat.zero_add]; exact Nat.add_le_add hb1 (Nat.le_trans hbk3 (Nat.le_trans (Nat.min_le_right _ _) hW)),
          by simp only [fcost_add_heap_eq, Nat.zero_add]
             exact Nat.le_trans (Nat.add_le_add hh1 hh3)
               (linLe_sound [primUnitHeap (cH + 3) maxB] (lv 0 + 2 + 10) (lv 0 + 22) rfl)⟩
      have hLoopCont : ∀ p1 e3 (cBody : FCost),
          (e3 0 = .bytes (if p1 == wSpk then e.2.spkSk else []) ∧
           e3 1 = .list (adv.map advKeyPowToFVal) ∧ e3 3 = .bytes wSpk ∧
           e3 4 = .list (rest.map fun x => spkEntryToFVal x.1 x.2) ∧
           e3 5 = .bool (p1 == wSpk) ∧ e3 6 = .bool (!(p1 == wSpk) && !rest.isEmpty) ∧ cBody.q ≤ 1 ∧
           ∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → wSpk.length ≤ maxB → e.2.spkPk.length ≤ maxB →
             cBody.steps ≤ primUnitStep (cS + 2) maxB + 22 ∧ cBody.bulk ≤ primUnitBulk cB maxB + maxB ∧
             cBody.heap ≤ primUnitHeap (cH + 3) maxB + 22) →
          EvalOk oracleSem (sigFProg tO S b) (fuel + 1)
            (.whileTrue 6 (seqList [.head 7 4, .tail 4 4, .getField 8 7 3,
              .call 9 (cryptoBaseId + idPrimPow8) [8], .bytesEq 10 9 3,
              .ifTrue 10 (seqList [.getField 0 7 2, .constBool 5 true, .constBool 6 false])
                (seqList [.isNil 6 4, .boolNot 6 6])])) e3
            (if p1 == wSpk then pure (some e.2.spkSk) else sigLookupSpkSkSpkLoop emitPrim wSpk rest)
            (fun res e' cR =>
              e' 0 = .bytes (res.getD []) ∧ e' 1 = .list (adv.map advKeyPowToFVal) ∧
              e' 3 = .bytes wSpk ∧ e' 5 = .bool res.isSome ∧
              (∀ sk, res = some sk → ∃ e0 ∈ (e :: rest), e0.2.spkSk = sk) ∧
              cR.q ≤ rest.length ∧
              (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → wSpk.length ≤ maxB →
                (∀ x ∈ rest, x.2.spkPk.length ≤ maxB) →
                cR.steps ≤ rest.length * (primUnitStep (cS + 2) maxB + 24) + 1 ∧
                cR.bulk ≤ rest.length * (primUnitBulk cB maxB + maxB) ∧
                cR.heap ≤ rest.length * (primUnitHeap (cH + 3) maxB + 24))) := by
        intro p1 e3 _ hp1
        cases hEq : (p1 == wSpk) with
        | true =>
            exact EvalOk.whileTrue_false (by simpa [hEq] using hp1.2.2.2.2.2.1)
              ⟨by simpa [hEq] using hp1.1, hp1.2.1, hp1.2.2.1, by simpa [hEq] using hp1.2.2.2.2.1,
                fun sk hsk => ⟨e, List.mem_cons_self, Option.some.inj hsk⟩, Nat.zero_le _,
                fun _ _ _ _ => ⟨Nat.le_add_left 1 _, Nat.zero_le _, Nat.zero_le _⟩⟩
        | false =>
            exact (eval_lookupSpk_loop hO hC tO S b adv wSpk rest (fuel + 1) e3 (Nat.le_of_succ_le_succ hFuel)
              (by simpa [hEq] using hp1.1) hp1.2.1 hp1.2.2.1 hp1.2.2.2.1
              (by simpa [hEq] using hp1.2.2.2.2.1) (by simpa [hEq] using hp1.2.2.2.2.2.1)).conseq rfl
              (fun res e' cR hR => ⟨hR.e0, hR.e1, hR.e3, hR.e5,
                fun sk hsk => let ⟨e0, hm, heq⟩ := hR.mem sk hsk; ⟨e0, List.mem_cons_of_mem _ hm, heq⟩,
                hR.qLe, hR.costs⟩)
      refine (EvalOk.whileTrue_step (by simpa using h6) hBody hLoopCont).conseq rfl ?_
      rintro res e' _ ⟨_, _, _, _, hp1, hR, rfl⟩
      refine ⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2.1,
        by simp only [fcost_add_q_eq, Nat.zero_add, List.length_cons]; rw [Nat.add_comm rest.length 1]; exact Nat.add_le_add hp1.2.2.2.2.2.2.1 hR.2.2.2.2.2.1,
        fun {maxB} hES hB hW hSpks => ?_⟩
      rcases hp1.2.2.2.2.2.2.2 hES hB hW (hSpks e List.mem_cons_self) with ⟨hsB, hbB, hhB⟩
      rcases hR.2.2.2.2.2.2 hES hB hW (fun x hx => hSpks x (List.mem_cons_of_mem _ hx)) with ⟨hsR, hbR, hhR⟩
      refine ⟨?_, ?_, ?_⟩
      · simp only [fcost_add_steps_eq, List.length_cons, Nat.succ_mul]
        exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add_left hsB 1) hsR)
          (linLe_sound [primUnitStep (cS + 2) maxB, rest.length * (primUnitStep (cS + 2) maxB + 24)]
            (1 + (lv 0 + 22) + (lv 1 + 1)) (lv 1 + (lv 0 + 24) + 1) rfl)
      · simp only [fcost_add_bulk_eq, Nat.zero_add, List.length_cons, Nat.succ_mul]
        rw [Nat.add_comm (rest.length * _)]; exact Nat.add_le_add hbB hbR
      · simp only [fcost_add_heap_eq, Nat.zero_add, List.length_cons, Nat.succ_mul]
        rw [Nat.add_comm (rest.length * _)]
        exact Nat.add_le_add (Nat.le_trans hhB (Nat.add_le_add_left (nat_le_ble rfl) _)) hhR

theorem eval_sigLookupSpkSkFn {ι : Type} {W : OracleSpec ι}
    {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
    {emitSig : (q : SignalPqxdh.SigQuery) → OracleComp (unifSpec + W) Bytes}
    {emitDdh : (q : SignalPqxdh.DdhQuery) → OracleComp (unifSpec + W) Bool}
    {oracleSem : OracleHandler W}
    {qCostPrim : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost}
    {qCostSig : (q : SignalPqxdh.SigQuery) → Bytes → Nat → Nat → FCost}
    {qCostDdh : (q : SignalPqxdh.DdhQuery) → Bool → Nat → Nat → FCost}
    {cS cB cH : Nat}
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : PrimCostBounded qCostPrim cS cB cH) (tO : Nat) (S : Setup) (b : QueryBudget)
    (spks : List ((Nat × Nat) × SpkBundleEntry)) (adv : List (Bytes × Bytes)) (spkPk : Bytes)
    {fuel : Nat} (hFuel : max spks.length adv.length + 2 ≤ fuel) :
    EvalOk oracleSem (sigFProg tO S b) fuel sigLookupSpkSkFn.body
      (mkCalleeEnv [.list (spks.map fun e => spkEntryToFVal e.1 e.2),
        .list (adv.map advKeyPowToFVal), .bytes spkPk])
      (sigLookupSpkSkSpec emitPrim spks adv spkPk)
      (fun sk e' c => e' 0 = .bytes sk ∧
        (sk = [] ∨ (∃ e ∈ spks, e.2.spkSk = sk) ∨ (∃ p ∈ adv, p.1 = sk)) ∧
        c.q ≤ spks.length + 1 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → spkPk.length ≤ maxB →
          (∀ e ∈ spks, e.2.spkPk.length ≤ maxB) → (∀ p ∈ adv, p.2.length ≤ maxB) →
          let L := spks.length + adv.length + 1
          c.steps ≤ L * (primUnitStep (cS + 2) maxB + 28) + 24 ∧
          c.bulk ≤ L * (primUnitBulk cB maxB + maxB) ∧
          c.heap ≤ L * (primUnitHeap (cH + 3) maxB + 28) + 24)) := by
  cases fuel with
  | zero => exact absurd hFuel (Nat.not_le_of_gt (Nat.succ_pos _))
  | succ f =>
      let env0 := mkCalleeEnv [.list (spks.map fun e => spkEntryToFVal e.1 e.2),
        .list (adv.map advKeyPowToFVal), .bytes spkPk]
      have hPow := eval_call_pow8_sig hO hC tO S b (fuel := f) 3 2 env0 spkPk (by simp [env0, mkCalleeEnv])
      unfold sigLookupSpkSkFn sigLookupSpkSkSpec; dsimp only [seqList]
      have hStep2 : ∀ wSpk e1 (c1 : FCost),
          (e1 = Function.update env0 3 (.bytes wSpk) ∧ wSpk ∈ support (emitPrim (.pow8 spkPk)) ∧ c1.q ≤ 1 ∧
            ∀ {maxB : Nat}, 2 ^ 17 ≤ maxB → spkPk.length ≤ maxB →
              c1.steps ≤ primUnitStep (cS + 2) maxB + 2 ∧ c1.bulk ≤ primUnitBulk cB maxB ∧
              c1.heap ≤ primUnitHeap (cH + 3) maxB + 2) →
          EvalOk oracleSem (sigFProg tO S b) (f + 1)
            (seqList [.mov 4 0, .constBytesLit 0 [], .constBool 5 false, .isNil 6 4, .boolNot 6 6,
              .whileTrue 6 (seqList [.head 7 4, .tail 4 4, .getField 8 7 3,
                .call 9 (cryptoBaseId + idPrimPow8) [8], .bytesEq 10 9 3,
                .ifTrue 10 (seqList [.getField 0 7 2, .constBool 5 true, .constBool 6 false])
                  (seqList [.isNil 6 4, .boolNot 6 6])]),
              .boolNot 5 5,
              .ifTrue 5 (seqList [.mov 4 1, .isNil 6 4, .boolNot 6 6,
                .whileTrue 6 (seqList [.head 7 4, .tail 4 4, .getField 8 7 1, .bytesEq 10 8 3,
                  .ifTrue 10 (seqList [.getField 0 7 0, .constBool 6 false]) (seqList [.isNil 6 4, .boolNot 6 6])])]) .skip])
            e1
            (sigLookupSpkSkSpkLoop emitPrim wSpk spks >>= fun r =>
              match r with
              | some sk => pure sk
              | none => match adv.find? (fun p => p.2 == wSpk) with | some (sk, _) => pure sk | none => pure [])
            (fun sk e' c23 =>
              e' 0 = .bytes sk ∧
              (sk = [] ∨ (∃ e ∈ spks, e.2.spkSk = sk) ∨ (∃ p ∈ adv, p.1 = sk)) ∧
              c23.q ≤ spks.length ∧
              (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → wSpk.length ≤ maxB →
                (∀ e ∈ spks, e.2.spkPk.length ≤ maxB) → (∀ p ∈ adv, p.2.length ≤ maxB) →
                c23.steps ≤ spks.length * (primUnitStep (cS + 2) maxB + 24) + 14 * adv.length + 20 ∧
                c23.bulk ≤ spks.length * (primUnitBulk cB maxB + maxB) + adv.length * maxB ∧
                c23.heap ≤ spks.length * (primUnitHeap (cH + 3) maxB + 24) + 8 * adv.length + 16)) := by
        rintro wSpk e1 _ ⟨rfl, _, _, _⟩
        have hA1 : EnvAgrees (Function.update env0 3 (.bytes wSpk))
            [(0, .list (spks.map fun e => spkEntryToFVal e.1 e.2)), (1, .list (adv.map advKeyPowToFVal)), (3, .bytes wSpk)] :=
          .cons (by rfl) (.cons (by rfl) (.cons (Function.update_self 3 _ env0) .nil))
        refine evalOk_peel_regs (n := 5) hA1 rfl fun e1' hA1' _ => ?_
        have hSpkF : spks.length + 1 ≤ f + 1 :=
          Nat.le_trans (Nat.add_le_add_right (Nat.le_max_left _ _) 1) (Nat.le_trans (Nat.le_succ _) hFuel)
        have hSpkLoop := eval_lookupSpk_loop hO hC tO S b adv wSpk spks (f + 1) e1' hSpkF
          (hA1'.get 0 rfl) (hA1'.get 1 rfl) (hA1'.get 3 rfl) (hA1'.get 4 rfl) (hA1'.get 5 rfl) (by rw [hA1'.get 6 rfl, List.isEmpty_map])
        have hTail : ∀ res e2 c2, LookupSpkLoopPost emitPrim cS cB cH adv wSpk spks res e2 c2 →
            EvalOk oracleSem (sigFProg tO S b) (f + 1)
              (.seq (.boolNot 5 5) (.ifTrue 5 (seqList [.mov 4 1, .isNil 6 4, .boolNot 6 6,
                .whileTrue 6 (seqList [.head 7 4, .tail 4 4, .getField 8 7 1, .bytesEq 10 8 3,
                  .ifTrue 10 (seqList [.getField 0 7 0, .constBool 6 false]) (seqList [.isNil 6 4, .boolNot 6 6])])]) .skip))
              e2
              (match res with
               | some sk => pure sk
               | none => match adv.find? (fun p => p.2 == wSpk) with | some (sk, _) => pure sk | none => pure [])
              (fun sk e' c3 => e' 0 = .bytes sk ∧
                (sk = [] ∨ (∃ e ∈ spks, e.2.spkSk = sk) ∨ (∃ p ∈ adv, p.1 = sk)) ∧
                c3.q = 0 ∧
                (∀ {maxB : Nat}, wSpk.length ≤ maxB → (∀ p ∈ adv, p.2.length ≤ maxB) →
                  c3.steps ≤ 14 * adv.length + 10 ∧ c3.bulk ≤ adv.length * maxB ∧ c3.heap ≤ 8 * adv.length + 8)) := by
          intro res e2 _ hr2
          cases res with
          | some sk =>
              have hA2 : EnvAgrees e2 [(0, .bytes sk), (5, .bool true)] := .cons hr2.e0 (.cons hr2.e5 .nil)
              refine evalOk_of_runBlock hA2 rfl rfl fun e' hA' _ =>
                ⟨hA'.get 0 rfl, Or.inr (Or.inl (hr2.mem sk rfl)), rfl,
                 fun _ _ => ⟨Nat.le_trans (nat_le_ble rfl) (Nat.le_add_left 10 _), Nat.zero_le _, Nat.le_trans (nat_le_ble rfl) (Nat.le_add_left 8 _)⟩⟩
          | none =>
              have hA2 : EnvAgrees e2 [(0, .bytes []), (1, .list (adv.map advKeyPowToFVal)), (3, .bytes wSpk), (5, .bool false)] :=
                .cons hr2.e0 (.cons hr2.e1 (.cons hr2.e3 (.cons hr2.e5 .nil)))
              have hComp : (match adv.find? (fun p => p.2 == wSpk) with | some (sk, _) => pure sk | none => pure []) =
                  (pure (match adv.find? (fun p => p.2 == wSpk) with | some (sk, _) => sk | none => []) : OracleComp (unifSpec + W) Bytes) := by
                cases adv.find? (fun p => p.2 == wSpk) <;> rfl
              rw [hComp]
              refine evalOk_peel_regs (n := 1) hA2 rfl fun e2' hA2' _ => ?_
              refine EvalOk.ifTrue_true (hA2'.get 5 rfl) ?_
              refine evalOk_peel_regs (n := 3) hA2' rfl fun e3 hA3 _ => ?_
              have hAdvF : adv.length ≤ f + 1 := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_add_right _ 2) hFuel)
              rcases eval_lookupAdv_loop (oracleSem := oracleSem) (p := sigFProg tO S b) wSpk adv (f + 1) e3 hAdvF
                  (hA3.get 0 rfl) (hA3.get 3 rfl) (hA3.get 4 rfl) (by rw [hA3.get 6 rfl, List.isEmpty_map]) with
                ⟨e4, c4, h4, h40, h4Q, h4S, h4H, h4Bk⟩
              refine EvalOk.of_evalFStmt_pure h4 ⟨h40, ?_, by simp [fcost_add_q_eq, h4Q], fun hW hAdv => ?_⟩
              · cases hF : adv.find? (fun p => p.2 == wSpk) with
                | none => exact Or.inl rfl
                | some p => exact Or.inr (Or.inr ⟨p, List.mem_of_find?_eq_some hF, rfl⟩)
              · exact ⟨by simp only [fcost_add_steps_eq, Nat.zero_add, ← Nat.add_assoc]
                          exact costLe_add_const (Nat.le_refl 5) h4S rfl,
                  by simp only [fcost_add_bulk_eq, Nat.zero_add]; exact h4Bk hW hAdv,
                  by simp only [fcost_add_heap_eq, Nat.zero_add, ← Nat.add_assoc]
                     exact costLe_add_const (k2 := 0) (Nat.le_refl 6) h4H rfl⟩
        refine (EvalOk.seq hSpkLoop hTail).conseq rfl ?_
        rintro sk e' _ ⟨res, _, c2, c3, hr2, hr3, rfl⟩
        refine ⟨hr3.1, hr3.2.1, by simp [fcost_add_q_eq, hr3.2.2.1]; exact hr2.qLe, fun {maxB} hES hB hW hSpks hAdv => ?_⟩
        rcases hr2.costs hES hB hW hSpks with ⟨hs2, hb2, hh2⟩
        rcases hr3.2.2.2 hW hAdv with ⟨hs3, hb3, hh3⟩
        exact ⟨by simp only [fcost_add_steps_eq]
                  exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add hs2 hs3) 5)
                    (linLe_sound [spks.length * (primUnitStep (cS + 2) maxB + 24), adv.length]
                      (5 + (lv 0 + 1 + (ls 14 1 + 10))) (lv 0 + ls 14 1 + 20) rfl),
          by simp only [fcost_add_bulk_eq, Nat.zero_add]; exact Nat.add_le_add hb2 hb3,
          by simp only [fcost_add_heap_eq]
             exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add hh2 hh3) 8)
               (linLe_sound [spks.length * (primUnitHeap (cH + 3) maxB + 24), adv.length]
                 (8 + (lv 0 + (ls 8 1 + 8))) (lv 0 + ls 8 1 + 16) rfl)⟩
      refine (EvalOk.seq hPow hStep2).conseq rfl ?_
      rintro sk e' _ ⟨wSpk, _, c1, c23, ⟨_, hWsup, hq1, hc1⟩, ⟨h0, hMem, hq23, hc23⟩, rfl⟩
      refine ⟨h0, hMem, by simp [fcost_add_q_eq]; rw [Nat.add_comm spks.length 1]; exact Nat.add_le_add hq1 hq23,
        fun {maxB} hES hB hPk hSpks hAdv => ?_⟩
      have hWlen : wSpk.length ≤ maxB :=
        Nat.le_trans (ShcrEvalBase.shortAns_pow8_len (hES (.pow8 spkPk) wSpk hWsup)) (Nat.le_trans (nat_le_ble rfl) hB)
      rcases hc1 hB hPk with ⟨hs1, hb1, hh1⟩
      rcases hc23 hES hB hWlen hSpks hAdv with ⟨hs23, hb23, hh23⟩
      refine ⟨?_, ?_, ?_⟩
      · simp only [fcost_add_steps_eq]
        have hSp := Nat.mul_le_mul_left spks.length (Nat.add_le_add_left (nat_le_ble rfl : 24 ≤ 28) (primUnitStep (cS + 2) maxB))
        have hAd : 14 * adv.length ≤ adv.length * (primUnitStep (cS + 2) maxB + 28) := by
          rw [Nat.mul_comm 14]; exact Nat.mul_le_mul_left _ (Nat.le_trans (nat_le_ble rfl) (Nat.le_add_left 28 _))
        refine Nat.le_trans (Nat.add_le_add hs1 hs23) ?_
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
        exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add hSp hAd) 20) _)
          (linLe_sound [primUnitStep (cS + 2) maxB, spks.length * (primUnitStep (cS + 2) maxB + 28), adv.length * (primUnitStep (cS + 2) maxB + 28)]
            ((lv 0 + 2) + (lv 1 + lv 2 + 20)) (lv 1 + lv 2 + (lv 0 + 28) + 24) rfl)
      · simp only [fcost_add_bulk_eq]
        refine Nat.le_trans (Nat.add_le_add hb1 hb23) ?_
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
        exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_left adv.length (Nat.le_add_left maxB _)) _) _)
          (linLe_sound [primUnitBulk cB maxB, maxB, spks.length * (primUnitBulk cB maxB + maxB), adv.length * (primUnitBulk cB maxB + maxB)]
            (lv 0 + (lv 2 + lv 3)) (lv 2 + lv 3 + (lv 0 + lv 1)) rfl)
      · simp only [fcost_add_heap_eq]
        have hSp := Nat.mul_le_mul_left spks.length (Nat.add_le_add_left (nat_le_ble rfl : 24 ≤ 28) (primUnitHeap (cH + 3) maxB))
        have hAd : 8 * adv.length ≤ adv.length * (primUnitHeap (cH + 3) maxB + 28) := by
          rw [Nat.mul_comm 8]; exact Nat.mul_le_mul_left _ (Nat.le_trans (nat_le_ble rfl) (Nat.le_add_left 28 _))
        refine Nat.le_trans (Nat.add_le_add hh1 hh23) ?_
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
        exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add hSp hAd) 16) _)
          (linLe_sound [primUnitHeap (cH + 3) maxB, spks.length * (primUnitHeap (cH + 3) maxB + 28), adv.length * (primUnitHeap (cH + 3) maxB + 28)]
            ((lv 0 + 2) + (lv 1 + lv 2 + 16)) (lv 1 + lv 2 + (lv 0 + 28) + 24) rfl)

/-! ## 3. Entry Functions `sigInitFn` & `sigFinishFn` -/

@[expose] def sigInitSpec {ι : Type} {W : OracleSpec ι} (targetOrd : Nat) (S : Setup) (b : QueryBudget)
    (targetPk : Bytes) : OracleComp (unifSpec + W) (SigVMState S) := do
  let secb ← sampleBoolVM
  return {
    st := {
      resolvedPrin? := none
      inner := {
        Sig1KeySimState.empty S secb (effTargetOrd targetOrd b) targetPk with
        signBudget := activeSigBudget S b } }
    roTree := .empty
    fgSess := []
    fgCtr := 0 }

theorem sigInitSpec_inv {S : Setup} {targetOrd maxB : Nat} {b : QueryBudget} {targetPk : Bytes}
    (hPk : targetPk.length ≤ maxB) {secb : Bool} :
    SigVMInv S 0 0 maxB {
      st := { resolvedPrin? := none
              inner := { Sig1KeySimState.empty S secb (effTargetOrd targetOrd b) targetPk with
                signBudget := activeSigBudget S b } }
      roTree := .empty, fgSess := [], fgCtr := 0 } :=
  ⟨sigShadowInv_empty, Nat.le_refl 0, trivial, trivial, Nat.le_refl 0, Nat.le_refl 0,
    (fun _ h => by cases h), List.nodup_nil, (fun _ h => by cases h), Nat.le_refl 0,
    (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
    List.nodup_nil, (fun _ h => by cases h), Nat.le_refl 0, (fun _ h => by cases h),
    List.nodup_nil, (fun _ h => by cases h), Nat.le_refl 0, (fun _ h => by cases h),
    List.nodup_nil, Nat.le_refl 0, (fun _ h => by cases h),
    List.nodup_nil, Nat.le_refl 0, (fun _ h => by cases h),
    Nat.le_refl 0, (fun _ h => by cases h), Nat.le_refl 0, (fun _ h => by cases h),
    Nat.le_refl 0, (fun _ h => by cases h), Nat.le_refl 0, (fun _ h => by cases h),
    hPk, (fun _ h => by cases h)⟩

theorem eval_sigInitFn {ι : Type} {W : OracleSpec ι}
    {oracleSem : OracleHandler W} (targetOrd : Nat) (S : Setup) (b : QueryBudget)
    (targetPk : Bytes) (fuel : Nat) :
    EvalOk oracleSem (sigFProg targetOrd S b) fuel (sigInitFn (activeSigBudget S b)).body
      (mkCalleeEnv [.bytes targetPk]) (sigInitSpec targetOrd S b targetPk)
      (fun vs e' c =>
        e' 0 = sigVMStateToFVal vs ∧
        vs.st.inner.targetParty = effTargetOrd targetOrd b ∧
        vs.st.inner.signBudget = activeSigBudget S b ∧
        (∀ {maxB : Nat}, targetPk.length ≤ maxB → SigVMInv S 0 0 maxB vs) ∧
        SigVMStructInv S 0 0 vs ∧
        c.q = 0 ∧ c.bulk = 0 ∧ c.steps ≤ 36 ∧ c.heap ≤ 46) := by
  unfold sigInitFn sigInitSpec sampleBoolVM; dsimp only [seqList]
  have hRand : EvalOk oracleSem (sigFProg targetOrd S b) fuel (.randBytes 1 1)
      (mkCalleeEnv [.bytes targetPk]) (sampleBytes 1)
      (fun bs e1 c1 => bs.length = 1 ∧ e1 = Function.update (mkCalleeEnv [.bytes targetPk]) 1 (.bytes bs) ∧
        c1 = { steps := 2, heap := 3 }) :=
    EvalOk.randBytes (fun bs hLen => ⟨hLen, rfl, rfl⟩)
  have hCont : ∀ bs e1 (c1 : FCost),
      (bs.length = 1 ∧ e1 = Function.update (mkCalleeEnv [.bytes targetPk]) 1 (.bytes bs) ∧
        c1 = { steps := 2, heap := 3 }) →
      EvalOk oracleSem (sigFProg targetOrd S b) fuel
        (seqList [.constNat 2 0, .bytesAt 3 1 2, .constNat 4 2, .natOp 3 .mod 3 4,
          .constNat 4 1, .natOp 5 .eq 3 4, .mkNil 6, .constUnit 7, .mkTag 8 0 7,
          .constNat 9 (activeSigBudget S b),
          .mkTuple 0 [5, 6, 6, 6, 6, 6, 6, 6, 6, 8, 6, 6, 6, 6, 2, 2, 8, 0, 9, 8]])
        e1
        (pure {
          st := {
            resolvedPrin? := none
            inner := {
              Sig1KeySimState.empty S (decide ((bs.getD 0 0).toNat % 2 = 1)) (effTargetOrd targetOrd b) targetPk with
              signBudget := activeSigBudget S b } }
          roTree := .empty
          fgSess := []
          fgCtr := 0 })
        (fun vs e2 c2 =>
          e2 0 = sigVMStateToFVal vs ∧
          vs.st.inner.targetParty = effTargetOrd targetOrd b ∧
          vs.st.inner.signBudget = activeSigBudget S b ∧
          (∀ {maxB : Nat}, targetPk.length ≤ maxB → SigVMInv S 0 0 maxB vs) ∧
          SigVMStructInv S 0 0 vs ∧
          c2.q = 0 ∧ c2.bulk = 0 ∧ c2.steps ≤ 34 ∧ c2.heap ≤ 42) := by
    rintro bs e1 _ ⟨hLen, rfl, _⟩
    rcases List.length_eq_one_iff.mp hLen with ⟨b0, rfl⟩
    have hA1 : EnvAgrees (Function.update (mkCalleeEnv [.bytes targetPk]) 1 (.bytes [b0]))
        [(0, .bytes targetPk), (1, .bytes [b0])] :=
      .cons (by rfl) (.cons (Function.update_self 1 _ _) .nil)
    refine evalOk_of_runBlock hA1 rfl rfl fun e2 hA2 _ =>
      ⟨by rw [SigEvalBase.decide_eq_beq_nat]; exact hA2.get 0 rfl, rfl, rfl,
       fun hPk => sigInitSpec_inv hPk, (sigInitSpec_inv (Nat.le_refl _)).toStruct,
       rfl, rfl, nat_le_ble rfl, nat_le_ble rfl⟩
  refine (EvalOk.seq hRand hCont).conseq (by simp) ?_
  rintro vs e' c ⟨_, _, _, c2, ⟨_, _, rfl⟩, ⟨h0, hTP, hSB, hInv, hSt, hQ, hBk, hS, hH⟩, rfl⟩
  exact ⟨h0, hTP, hSB, hInv, hSt, by simp [fcost_add_q_eq, hQ], by simp [fcost_add_bulk_eq, hBk],
    by simp only [fcost_add_steps_eq]; exact Nat.le_trans (Nat.add_le_add_left hS 2) (nat_le_ble rfl),
    by simp only [fcost_add_heap_eq]; exact Nat.le_trans (Nat.add_le_add_left hH 3) (nat_le_ble rfl)⟩

@[expose] def sigFinishSpec {ι : Type} {W : OracleSpec ι} {S : Setup}
    (vs : SigVMState S) (_advOut : Bool) : OracleComp (unifSpec + W) (Bytes × Bytes) :=
  pure (vs.st.inner.forgery.getD ([], []))

theorem eval_sigFinishFn {ι : Type} {W : OracleSpec ι}
    {oracleSem : OracleHandler W} {S : Setup} (targetOrd : Nat) (b : QueryBudget)
    (vs : SigVMState S) (advOut : Bool) (fuel : Nat) :
    EvalOk oracleSem (sigFProg targetOrd S b) fuel sigFinishFn.body
      (mkCalleeEnv [sigVMStateToFVal vs, .bool advOut]) (sigFinishSpec vs advOut)
      (fun out e' c => e' 0 = bytesPairToFVal out ∧
        c.q = 0 ∧ c.bulk = 0 ∧ c.steps ≤ 12 ∧ c.heap ≤ 16) := by
  refine evalOk_peel_regs (n := 1) (envAgrees_mkCalleeEnv _) rfl fun e1 hA1 _ => ?_
  cases hFg : vs.st.inner.forgery with
  | none =>
      have hA1' := hA1.rebind 2 (.tagged 0 .unit) (by rw [hA1.get 2 rfl, hFg]; rfl)
      exact evalOk_of_runBlock (a := ([], [])) hA1' rfl (by simp [sigFinishSpec, hFg]) fun _ hA _ =>
        ⟨hA.get 0 rfl, rfl, rfl, nat_le_ble rfl, nat_le_ble rfl⟩
  | some fg =>
      have hA1' := hA1.rebind 2 (.tagged 1 (bytesPairToFVal fg)) (by rw [hA1.get 2 rfl, hFg]; rfl)
      exact evalOk_of_runBlock (a := fg) hA1' rfl (by simp [sigFinishSpec, hFg]) fun _ hA _ =>
        ⟨hA.get 0 rfl, rfl, rfl, nat_le_ble rfl, nat_le_ble rfl⟩

end

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigListEval
