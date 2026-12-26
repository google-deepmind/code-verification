/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase -- proof-setup: allow-public-import

/-!
# Pure List and Lookup Helper Evaluation Proofs for SH-CR `FunVM`

Exact big-step operational semantics and `FCost` bounds for the 12 pure (oracle-free, coin-free)
helper functions of `shcrFProg`:
* `revListFn` (`33`), `sidEqFn` (`34`), `findPrinByIdFn` (`35`), `findSpkByKeyFn` (`36`),
  `findOpkByKeyFn` (`37`), `hasTripleFn` (`38`), `hasSeenKyberFn` (`39`), `hasBytesFn` (`40`),
  `findSessBySidFn` (`48`, generic + initiator/responder), `mapCorruptPrinFn` (`49`),
  `mapConsumeOpkFn` (`50`), and `mapMarkSessFn` (`51`, generic + initiator/responder).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPureHelpers

open OracleComp OracleSpec
open _root_.SignalPqxdh (Bytes KeyIndInitiatorEntry KeyIndRespEntry OpkEntry PrincipalEntry
  QueryBudget SessionId Setup SpkBundleEntry)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FCost FEnv FFunc FProg FStmt FVal FVar
  OracleHandler evalFStmt fOptBind fOptMap mkCalleeEnv)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (optToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg (findOpkByKeyFn findPrinByIdFn
  findSessBySidFn findSpkByKeyFn hasBytesFn hasSeenKyberFn hasTripleFn idFindOpkByKey
  idFindPrinById idFindSessBySid idFindSpkByKey idHasBytes idHasSeenKyber idHasTriple
  idMapConsumeOpk idMapCorruptPrin idMapMarkSess idRevList idSidEq mapConsumeOpkFn
  mapCorruptPrinFn mapMarkSessFn revListFn sessionIdToFVal shcrFProg shcrFProg_getElem_tail
  shcrTailFns sidEqFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase (EvalOk EnvAgrees RegMap
  evalFStmt_block_regs_ex evalFStmt_of_evalPureAtom evalFStmt_of_evalPureBlock evalFStmt_peel_regs_ex
  evalPureBlock evalPurePrefix envAgrees_mkCalleeEnv fuel_succ_of_add_le initSessToFVal
  nat_const_add_lin nat_lin_add nat_lin_add_const nat_lin_step nat_zero_add_eq opkEntryToFVal
  prinEntryToFVal respSessToFVal rmGet rmSet runBlock_sound runPrefix_sound seenKyberToFVal
  spkEntryToFVal tripleToFVal)

/-! ## 1. Pure Big-Step Combinators & Program Index Getters -/

theorem evalFStmt_seq_pure {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W} {p : FProg}
    {fuel : Nat} {s1 s2 : FStmt} {env env1 env2 : FEnv} {c1 c2 : FCost}
    (h1 : evalFStmt oracleSem p fuel s1 env = pure (some (env1, c1)))
    (h2 : evalFStmt oracleSem p fuel s2 env1 = pure (some (env2, c2))) :
    evalFStmt oracleSem p fuel (.seq s1 s2) env = pure (some (env2, c1 + c2)) := by
  rw [FunVM.Syntax.evalFStmt_seq, h1, fOptBind, pure_bind]
  dsimp only; rw [h2, fOptMap, pure_bind]

theorem evalFStmt_ifTrue_pure_true {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {fuel : Nat} {cond : FVar} {sT sE : FStmt} {env env' : FEnv} {c : FCost}
    (hc : env cond = .bool true)
    (hT : evalFStmt oracleSem p fuel sT env = pure (some (env', c))) :
    evalFStmt oracleSem p fuel (.ifTrue cond sT sE) env = pure (some (env', { steps := 1 } + c)) := by
  rw [FunVM.Syntax.evalFStmt_ifTrue_true (oracleSem := oracleSem) (p := p) fuel cond sT sE env hc,
    hT, fOptMap, pure_bind]

theorem evalFStmt_ifTrue_pure_false {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {fuel : Nat} {cond : FVar} {sT sE : FStmt} {env env' : FEnv} {c : FCost}
    (hc : env cond = .bool false)
    (hE : evalFStmt oracleSem p fuel sE env = pure (some (env', c))) :
    evalFStmt oracleSem p fuel (.ifTrue cond sT sE) env = pure (some (env', { steps := 1 } + c)) := by
  rw [FunVM.Syntax.evalFStmt_ifTrue_false (oracleSem := oracleSem) (p := p) fuel cond sT sE env hc,
    hE, fOptMap, pure_bind]

theorem evalFStmt_whileTrue_pure_step {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {fuel : Nat} {cond : FVar} {body : FStmt} {env env1 env2 : FEnv} {c1 c2 : FCost}
    (hc : env cond = .bool true)
    (h1 : evalFStmt oracleSem p fuel body env = pure (some (env1, c1)))
    (h2 : evalFStmt oracleSem p fuel (.whileTrue cond body) env1 = pure (some (env2, c2))) :
    evalFStmt oracleSem p (fuel + 1) (.whileTrue cond body) env =
      pure (some (env2, { steps := 1 } + c1 + c2)) := by
  rw [FunVM.Syntax.evalFStmt_whileTrue_true (oracleSem := oracleSem) (p := p) fuel cond body env hc,
    h1, fOptBind, pure_bind]
  dsimp only; rw [h2, fOptMap, pure_bind]

theorem evalFStmt_call_pure {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W} {p : FProg}
    {fuel dst fnId : Nat} {args : List FVar} {env e0 : FEnv} {c0 : FCost} {fn : FFunc}
    (hfn : p[fnId]? = some fn) (harity : args.length = fn.arity)
    (hB : evalFStmt oracleSem p fuel fn.body (mkCalleeEnv (args.map env)) = pure (some (e0, c0))) :
    evalFStmt oracleSem p (fuel + 1) (.call dst fnId args) env =
      pure (some (Function.update env dst (e0 0), { steps := args.length + 2 } + c0)) := by
  rw [FunVM.Syntax.evalFStmt_call (oracleSem := oracleSem) (p := p) fuel dst fnId args env hfn harity,
    hB, fOptMap, pure_bind]

theorem evalFStmt_peel_pure_aux {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W} {p : FProg}
    {fuel : Nat} :
    ∀ (n : Nat) {s sRest : FStmt} {env env1 env2 : FEnv} {c0 c1 c2 : FCost},
      evalPurePrefix n s env c0 = some (sRest, env1, c1) →
      evalFStmt oracleSem p fuel sRest env1 = pure (some (env2, c2)) →
      ∃ c, evalFStmt oracleSem p fuel s env = pure (some (env2, c)) ∧ c0 + c = c1 + c2
  | 0, _, _, _, _, _, _, _, _, hPre, hRest => by
      simp only [evalPurePrefix, Option.some.injEq, Prod.mk.injEq] at hPre
      rcases hPre with ⟨rfl, rfl, rfl⟩; exact ⟨_, hRest, rfl⟩
  | n + 1, s, sRest, env, env1, env2, c0, c1, c2, hPre, hRest => by
      cases s with
      | seq s1 s2 =>
          simp only [evalPurePrefix] at hPre
          cases h1 : evalPureBlock s1 env with
          | none => simp [h1] at hPre
          | some p1 =>
              rcases p1 with ⟨e1, cp1⟩; simp only [h1] at hPre
              rcases evalFStmt_peel_pure_aux n hPre hRest with ⟨cRest, hE2, hEq⟩
              refine ⟨cp1 + cRest, evalFStmt_seq_pure (evalFStmt_of_evalPureBlock fuel h1) hE2, ?_⟩
              rw [← FCost.add_assoc, hEq]
      | _ => simp [evalPurePrefix] at hPre

theorem evalFStmt_peel_pure {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W} {p : FProg}
    {fuel n : Nat} {s sRest : FStmt} {env env1 env2 : FEnv} {c1 c2 : FCost}
    (hPre : evalPurePrefix n s env {} = some (sRest, env1, c1))
    (hRest : evalFStmt oracleSem p fuel sRest env1 = pure (some (env2, c2))) :
    evalFStmt oracleSem p fuel s env = pure (some (env2, c1 + c2)) := by
  rcases evalFStmt_peel_pure_aux n hPre hRest with ⟨c, hE, hEq⟩
  rw [FCost.add_zero_left] at hEq; rwa [hEq] at hE

theorem EvalOk.call_pure {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W} {p : FProg}
    {fuel dst fnId : Nat} {args : List FVar} {env e0 : FEnv} {c0 : FCost} {fn : FFunc}
    {α : Type} {a : α} {post : α → FEnv → FCost → Prop}
    (hfn : p[fnId]? = some fn) (harity : args.length = fn.arity)
    (hB : evalFStmt oracleSem p fuel fn.body (mkCalleeEnv (args.map env)) = pure (some (e0, c0)))
    (hp : post a (Function.update env dst (e0 0)) ({ steps := args.length + 2 } + c0)) :
    EvalOk oracleSem p (fuel + 1) (.call dst fnId args) env (pure a) post :=
  EvalOk.of_evalFStmt_pure (evalFStmt_call_pure hfn harity hB) hp

theorem shcrFProg_get_revList (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) :
    (shcrFProg tb? sIdx S b)[idRevList]? = some revListFn := by
  simpa [idRevList, shcrTailFns] using shcrFProg_getElem_tail tb? sIdx S b (k := 0) (by decide)
theorem shcrFProg_get_sidEq (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) :
    (shcrFProg tb? sIdx S b)[idSidEq]? = some sidEqFn := by
  simpa [idSidEq, shcrTailFns] using shcrFProg_getElem_tail tb? sIdx S b (k := 1) (by decide)
theorem shcrFProg_get_findPrinById (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) :
    (shcrFProg tb? sIdx S b)[idFindPrinById]? = some findPrinByIdFn := by
  simpa [idFindPrinById, shcrTailFns] using shcrFProg_getElem_tail tb? sIdx S b (k := 2) (by decide)
theorem shcrFProg_get_findSpkByKey (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) :
    (shcrFProg tb? sIdx S b)[idFindSpkByKey]? = some findSpkByKeyFn := by
  simpa [idFindSpkByKey, shcrTailFns] using shcrFProg_getElem_tail tb? sIdx S b (k := 3) (by decide)
theorem shcrFProg_get_findOpkByKey (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) :
    (shcrFProg tb? sIdx S b)[idFindOpkByKey]? = some findOpkByKeyFn := by
  simpa [idFindOpkByKey, shcrTailFns] using shcrFProg_getElem_tail tb? sIdx S b (k := 4) (by decide)
theorem shcrFProg_get_hasTriple (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) :
    (shcrFProg tb? sIdx S b)[idHasTriple]? = some hasTripleFn := by
  simpa [idHasTriple, shcrTailFns] using shcrFProg_getElem_tail tb? sIdx S b (k := 5) (by decide)
theorem shcrFProg_get_hasSeenKyber (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) :
    (shcrFProg tb? sIdx S b)[idHasSeenKyber]? = some hasSeenKyberFn := by
  simpa [idHasSeenKyber, shcrTailFns] using shcrFProg_getElem_tail tb? sIdx S b (k := 6) (by decide)
theorem shcrFProg_get_hasBytes (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) :
    (shcrFProg tb? sIdx S b)[idHasBytes]? = some hasBytesFn := by
  simpa [idHasBytes, shcrTailFns] using shcrFProg_getElem_tail tb? sIdx S b (k := 7) (by decide)
theorem shcrFProg_get_findSessBySid (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) :
    (shcrFProg tb? sIdx S b)[idFindSessBySid]? = some findSessBySidFn := by
  simpa [idFindSessBySid, shcrTailFns] using shcrFProg_getElem_tail tb? sIdx S b (k := 15) (by decide)
theorem shcrFProg_get_mapCorruptPrin (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) :
    (shcrFProg tb? sIdx S b)[idMapCorruptPrin]? = some mapCorruptPrinFn := by
  simpa [idMapCorruptPrin, shcrTailFns] using shcrFProg_getElem_tail tb? sIdx S b (k := 16) (by decide)
theorem shcrFProg_get_mapConsumeOpk (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) :
    (shcrFProg tb? sIdx S b)[idMapConsumeOpk]? = some mapConsumeOpkFn := by
  simpa [idMapConsumeOpk, shcrTailFns] using shcrFProg_getElem_tail tb? sIdx S b (k := 17) (by decide)
theorem shcrFProg_get_mapMarkSess (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) :
    (shcrFProg tb? sIdx S b)[idMapMarkSess]? = some mapMarkSessFn := by
  simpa [idMapMarkSess, shcrTailFns] using shcrFProg_getElem_tail tb? sIdx S b (k := 18) (by decide)

private theorem fcost_add_steps (a b : FCost) : (a + b).steps = a.steps + b.steps := rfl
private theorem fcost_add_bulk (a b : FCost) : (a + b).bulk = a.bulk + b.bulk := rfl
private theorem fcost_add_q (a b : FCost) : (a + b).q = a.q + b.q := rfl
private theorem fcost_add_heap (a b : FCost) : (a + b).heap = a.heap + b.heap := rfl
private theorem reverseAux_nil {α : Type} (xs : List α) : xs.reverseAux [] = xs.reverse := rfl

private theorem nat_lin_step0 {x y k a n : Nat} (hx : x ≤ k) (hy : y ≤ a * n)
    (hk : Nat.ble k a = true) : x + y ≤ a * (n + 1) := by
  simpa only [Nat.add_zero] using nat_lin_step (b := 0) hx (by simpa only [Nat.add_zero] using hy) hk

private theorem nat_le_mul_succ {x k a n : Nat} (hx : x ≤ k) (hk : Nat.ble k a = true) :
    x ≤ a * (n + 1) :=
  Nat.le_trans (Nat.le_trans hx (Nat.le_of_ble_eq_true hk)) (Nat.le_mul_of_pos_right a (Nat.succ_pos n))

private theorem cost_early0 {c1 : FCost} {s1 h1 A H n : Nat}
    (hs1 : c1.steps ≤ s1) (hb1 : c1.bulk = 0) (hq1 : c1.q = 0) (hh1 : c1.heap ≤ h1)
    (hS : Nat.ble (1 + s1 + 1) (A + 1) = true) (hH : Nat.ble h1 H = true) :
    ({ steps := 1 } + c1 + { steps := 1 }).steps ≤ A * (n + 1) + 1 ∧
    ({ steps := 1 } + c1 + { steps := 1 }).bulk = 0 ∧
    ({ steps := 1 } + c1 + { steps := 1 }).q = 0 ∧
    ({ steps := 1 } + c1 + { steps := 1 }).heap ≤ H * (n + 1) :=
  ⟨Nat.le_trans (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left hs1 1) 1)
      (Nat.le_of_ble_eq_true hS))
      (Nat.add_le_add_right (Nat.le_mul_of_pos_right A (Nat.succ_pos n)) 1),
   by simp [fcost_add_bulk, hb1], by simp [fcost_add_q, hq1],
   by simp only [fcost_add_heap, Nat.zero_add, Nat.add_zero]; exact nat_le_mul_succ hh1 hH⟩

private theorem cost_rec0 {c1 c2 : FCost} {s1 h1 A H n : Nat}
    (hs1 : c1.steps ≤ s1) (hb1 : c1.bulk = 0) (hq1 : c1.q = 0) (hh1 : c1.heap ≤ h1)
    (hs2 : c2.steps ≤ A * n + 1) (hb2 : c2.bulk = 0) (hq2 : c2.q = 0) (hh2 : c2.heap ≤ H * n)
    (hS : Nat.ble (1 + s1) A = true) (hH : Nat.ble h1 H = true) :
    ({ steps := 1 } + c1 + c2).steps ≤ A * (n + 1) + 1 ∧
    ({ steps := 1 } + c1 + c2).bulk = 0 ∧
    ({ steps := 1 } + c1 + c2).q = 0 ∧
    ({ steps := 1 } + c1 + c2).heap ≤ H * (n + 1) :=
  ⟨nat_lin_step (Nat.add_le_add_left hs1 1) hs2 hS,
   by simp [fcost_add_bulk, hb1, hb2], by simp [fcost_add_q, hq1, hq2],
   by simp only [fcost_add_heap, Nat.zero_add]; exact nat_lin_step0 hh1 hh2 hH⟩

private theorem cost_earlyB {c1 : FCost} {s1 h1 A H L n : Nat}
    (hs1 : c1.steps ≤ s1) (hb1 : c1.bulk ≤ L) (hq1 : c1.q = 0) (hh1 : c1.heap ≤ h1)
    (hS : Nat.ble (1 + s1 + 1) (A + 1) = true) (hH : Nat.ble h1 H = true) :
    ({ steps := 1 } + c1 + { steps := 1 }).steps ≤ A * (n + 1) + 1 ∧
    ({ steps := 1 } + c1 + { steps := 1 }).bulk ≤ (n + 1) * L ∧
    ({ steps := 1 } + c1 + { steps := 1 }).q = 0 ∧
    ({ steps := 1 } + c1 + { steps := 1 }).heap ≤ H * (n + 1) :=
  ⟨Nat.le_trans (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left hs1 1) 1)
      (Nat.le_of_ble_eq_true hS))
      (Nat.add_le_add_right (Nat.le_mul_of_pos_right A (Nat.succ_pos n)) 1),
   by simp only [fcost_add_bulk, Nat.zero_add, Nat.add_zero]
      exact Nat.le_trans hb1 (Nat.le_mul_of_pos_left L (Nat.succ_pos n)),
   by simp [fcost_add_q, hq1],
   by simp only [fcost_add_heap, Nat.zero_add, Nat.add_zero]; exact nat_le_mul_succ hh1 hH⟩

private theorem cost_recB {c1 c2 : FCost} {s1 h1 A H L n : Nat}
    (hs1 : c1.steps ≤ s1) (hb1 : c1.bulk ≤ L) (hq1 : c1.q = 0) (hh1 : c1.heap ≤ h1)
    (hs2 : c2.steps ≤ A * n + 1) (hb2 : c2.bulk ≤ n * L) (hq2 : c2.q = 0) (hh2 : c2.heap ≤ H * n)
    (hS : Nat.ble (1 + s1) A = true) (hH : Nat.ble h1 H = true) :
    ({ steps := 1 } + c1 + c2).steps ≤ A * (n + 1) + 1 ∧
    ({ steps := 1 } + c1 + c2).bulk ≤ (n + 1) * L ∧
    ({ steps := 1 } + c1 + c2).q = 0 ∧
    ({ steps := 1 } + c1 + c2).heap ≤ H * (n + 1) :=
  ⟨nat_lin_step (Nat.add_le_add_left hs1 1) hs2 hS,
   by simp only [fcost_add_bulk, Nat.zero_add, Nat.add_mul, Nat.one_mul, Nat.add_comm (n * L) L]
      exact Nat.add_le_add hb1 hb2,
   by simp [fcost_add_q, hq1, hq2],
   by simp only [fcost_add_heap, Nat.zero_add]; exact nat_lin_step0 hh1 hh2 hH⟩

private theorem cost_recLinB {c1 c2 : FCost} {s1 b1 h1 A B H n : Nat}
    (hs1 : c1.steps ≤ s1) (hb1 : c1.bulk ≤ b1) (hq1 : c1.q = 0) (hh1 : c1.heap ≤ h1)
    (hs2 : c2.steps ≤ A * n + 1) (hb2 : c2.bulk ≤ B * n) (hq2 : c2.q = 0) (hh2 : c2.heap ≤ H * n)
    (hS : Nat.ble (1 + s1) A = true) (hB : Nat.ble b1 B = true) (hH : Nat.ble h1 H = true) :
    ({ steps := 1 } + c1 + c2).steps ≤ A * (n + 1) + 1 ∧
    ({ steps := 1 } + c1 + c2).bulk ≤ B * (n + 1) ∧
    ({ steps := 1 } + c1 + c2).q = 0 ∧
    ({ steps := 1 } + c1 + c2).heap ≤ H * (n + 1) :=
  ⟨nat_lin_step (Nat.add_le_add_left hs1 1) hs2 hS,
   by simp only [fcost_add_bulk, Nat.zero_add]; exact nat_lin_step0 hb1 hb2 hB,
   by simp [fcost_add_q, hq1, hq2],
   by simp only [fcost_add_heap, Nat.zero_add]; exact nat_lin_step0 hh1 hh2 hH⟩

private theorem cost_pre0 {c0 c1 : FCost} {s0 h0 A H S' H' n : Nat}
    (hs0 : c0.steps ≤ s0) (hb0 : c0.bulk = 0) (hq0 : c0.q = 0) (hh0 : c0.heap ≤ h0)
    (hs1 : c1.steps ≤ A * n + 1) (hb1 : c1.bulk = 0) (hq1 : c1.q = 0) (hh1 : c1.heap ≤ H * n)
    (hS : Nat.ble (s0 + 1) S' = true) (hH : Nat.ble h0 H' = true) :
    (c0 + c1).steps ≤ A * n + S' ∧ (c0 + c1).bulk = 0 ∧
    (c0 + c1).q = 0 ∧ (c0 + c1).heap ≤ H * n + H' :=
  ⟨Nat.le_trans (Nat.add_le_add hs0 hs1)
      (by rw [Nat.add_left_comm]; exact Nat.add_le_add_left (Nat.le_of_ble_eq_true hS) _),
   nat_zero_add_eq hb0 hb1, nat_zero_add_eq hq0 hq1,
   Nat.le_trans (Nat.add_le_add hh0 hh1)
     (by rw [Nat.add_comm]; exact Nat.add_le_add_left (Nat.le_of_ble_eq_true hH) _)⟩

private theorem cost_preB {c0 c1 : FCost} {s0 h0 A H S' H' L n : Nat}
    (hs0 : c0.steps ≤ s0) (hb0 : c0.bulk = 0) (hq0 : c0.q = 0) (hh0 : c0.heap ≤ h0)
    (hs1 : c1.steps ≤ A * n + 1) (hb1 : c1.bulk ≤ L) (hq1 : c1.q = 0) (hh1 : c1.heap ≤ H * n)
    (hS : Nat.ble (s0 + 1) S' = true) (hH : Nat.ble h0 H' = true) :
    (c0 + c1).steps ≤ A * n + S' ∧ (c0 + c1).bulk ≤ L ∧
    (c0 + c1).q = 0 ∧ (c0 + c1).heap ≤ H * n + H' :=
  ⟨Nat.le_trans (Nat.add_le_add hs0 hs1)
      (by rw [Nat.add_left_comm]; exact Nat.add_le_add_left (Nat.le_of_ble_eq_true hS) _),
   by simp only [fcost_add_bulk, hb0, Nat.zero_add]; exact hb1,
   nat_zero_add_eq hq0 hq1,
   Nat.le_trans (Nat.add_le_add hh0 hh1)
     (by rw [Nat.add_comm]; exact Nat.add_le_add_left (Nat.le_of_ble_eq_true hH) _)⟩

private theorem cost_mapRev {c0 c1 c2 : FCost} {v : FVar} {s0 h0 A1 B1 H1 A2 H2 S' H' n : Nat}
    (hs0 : c0.steps ≤ s0) (hb0 : c0.bulk = 0) (hq0 : c0.q = 0) (hh0 : c0.heap ≤ h0)
    (hs1 : c1.steps ≤ A1 * n + 1) (hb1 : c1.bulk ≤ B1 * n) (hq1 : c1.q = 0) (hh1 : c1.heap ≤ H1 * n)
    (hs2 : c2.steps ≤ 6 * n + 6) (hb2 : c2.bulk = 0) (hq2 : c2.q = 0) (hh2 : c2.heap ≤ 7 * n + 4)
    (hS : Nat.ble (A1 + 6) A2 = true) (hSc : Nat.ble (s0 + 10) S' = true)
    (hH : Nat.ble (H1 + 7) H2 = true) (hHc : Nat.ble (h0 + 4) H' = true) :
    (c0 + (c1 + ({ steps := [v].length + 2 } + c2))).steps ≤ A2 * n + S' ∧
    (c0 + (c1 + ({ steps := [v].length + 2 } + c2))).bulk ≤ B1 * n ∧
    (c0 + (c1 + ({ steps := [v].length + 2 } + c2))).q = 0 ∧
    (c0 + (c1 + ({ steps := [v].length + 2 } + c2))).heap ≤ H2 * n + H' := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [fcost_add_steps, List.length_cons, List.length_nil]
    have h2' : 3 + c2.steps ≤ 6 * n + 9 := nat_const_add_lin hs2 (rfl)
    have h12 : c1.steps + (3 + c2.steps) ≤ A2 * n + 10 := nat_lin_add hs1 h2' hS (rfl)
    exact Nat.le_trans (Nat.add_le_add hs0 h12)
      (by rw [Nat.add_left_comm]; exact Nat.add_le_add_left (Nat.le_of_ble_eq_true hSc) _)
  · simp only [fcost_add_bulk, hb0, hb2, Nat.zero_add, Nat.add_zero]; exact hb1
  · simp only [fcost_add_q, hq0, hq1, hq2]
  · simp only [fcost_add_heap, Nat.zero_add]
    have h12 : c1.heap + c2.heap ≤ H2 * n + 4 :=
      nat_lin_add (b1 := 0) (by simpa only [Nat.add_zero] using hh1) hh2 hH (rfl)
    exact Nat.le_trans (Nat.add_le_add hh0 h12)
      (by rw [Nat.add_left_comm]; exact Nat.add_le_add_left (Nat.le_of_ble_eq_true hHc) _)

private theorem get_not_isEmpty_map {e : FEnv} {m : RegMap} {α : Type} {f : α → FVal} {xs : List α}
    (hA : EnvAgrees e m) (r : FVar) (hr : rmGet m r = some (.bool !(xs.map f).isEmpty) := by rfl) :
    e r = .bool !xs.isEmpty := by
  simpa only [List.isEmpty_map] using hA.get r hr

private theorem mkA3 {e : FEnv} {k1 k2 k3 : FVar} {v1 v2 v3 : FVal}
    (h1 : e k1 = v1) (h2 : e k2 = v2) (h3 : e k3 = v3) :
    EnvAgrees e [(k1, v1), (k2, v2), (k3, v3)] :=
  .cons h1 (.cons h2 (.cons h3 .nil))

private theorem mkA4 {e : FEnv} {k1 k2 k3 k4 : FVar} {v1 v2 v3 v4 : FVal}
    (h1 : e k1 = v1) (h2 : e k2 = v2) (h3 : e k3 = v3) (h4 : e k4 = v4) :
    EnvAgrees e [(k1, v1), (k2, v2), (k3, v3), (k4, v4)] :=
  .cons h1 (mkA3 h2 h3 h4)

private theorem mkA5 {e : FEnv} {k1 k2 k3 k4 k5 : FVar} {v1 v2 v3 v4 v5 : FVal}
    (h1 : e k1 = v1) (h2 : e k2 = v2) (h3 : e k3 = v3) (h4 : e k4 = v4) (h5 : e k5 = v5) :
    EnvAgrees e [(k1, v1), (k2, v2), (k3, v3), (k4, v4), (k5, v5)] :=
  .cons h1 (mkA4 h2 h3 h4 h5)

private theorem mkA6 {e : FEnv} {k1 k2 k3 k4 k5 k6 : FVar} {v1 v2 v3 v4 v5 v6 : FVal}
    (h1 : e k1 = v1) (h2 : e k2 = v2) (h3 : e k3 = v3) (h4 : e k4 = v4) (h5 : e k5 = v5) (h6 : e k6 = v6) :
    EnvAgrees e [(k1, v1), (k2, v2), (k3, v3), (k4, v4), (k5, v5), (k6, v6)] :=
  .cons h1 (mkA5 h2 h3 h4 h5 h6)

private theorem mkA7 {e : FEnv} {k1 k2 k3 k4 k5 k6 k7 : FVar} {v1 v2 v3 v4 v5 v6 v7 : FVal}
    (h1 : e k1 = v1) (h2 : e k2 = v2) (h3 : e k3 = v3) (h4 : e k4 = v4) (h5 : e k5 = v5)
    (h6 : e k6 = v6) (h7 : e k7 = v7) :
    EnvAgrees e [(k1, v1), (k2, v2), (k3, v3), (k4, v4), (k5, v5), (k6, v6), (k7, v7)] :=
  .cons h1 (mkA6 h2 h3 h4 h5 h6 h7)

private theorem pure_if_true_ex {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W} {p : FProg}
    {fuel : Nat} {cond : FVar} {sT sE : FStmt} {env : FEnv} {m : RegMap} {b : Bool}
    {P : FEnv → FCost → Prop}
    (hA : EnvAgrees env m) (hc : rmGet m cond = some (.bool b) := by rfl) (hb : b = true)
    (hT : ∃ e' c, evalFStmt oracleSem p fuel sT env = pure (some (e', c)) ∧ P e' ({ steps := 1 } + c)) :
    ∃ e' c, evalFStmt oracleSem p fuel (.ifTrue cond sT sE) env = pure (some (e', c)) ∧ P e' c := by
  rcases hT with ⟨e', c, h, hp⟩
  exact ⟨e', { steps := 1 } + c, evalFStmt_ifTrue_pure_true (hA.get_bool cond hc hb) h, hp⟩

private theorem pure_if_false_ex {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W} {p : FProg}
    {fuel : Nat} {cond : FVar} {sT sE : FStmt} {env : FEnv} {m : RegMap} {b : Bool}
    {P : FEnv → FCost → Prop}
    (hA : EnvAgrees env m) (hc : rmGet m cond = some (.bool b) := by rfl) (hb : b = false)
    (hE : ∃ e' c, evalFStmt oracleSem p fuel sE env = pure (some (e', c)) ∧ P e' ({ steps := 1 } + c)) :
    ∃ e' c, evalFStmt oracleSem p fuel (.ifTrue cond sT sE) env = pure (some (e', c)) ∧ P e' c := by
  rcases hE with ⟨e', c, h, hp⟩
  exact ⟨e', { steps := 1 } + c, evalFStmt_ifTrue_pure_false (hA.get_bool cond hc hb) h, hp⟩

private theorem pure_while_stop_ex {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W} {p : FProg}
    {fuel : Nat} {cond : FVar} {body : FStmt} {env : FEnv} {m : RegMap} {P : FEnv → FCost → Prop}
    (hA : EnvAgrees env m) (hc : rmGet m cond = some (.bool false) := by rfl)
    (hp : P env { steps := 1 }) :
    ∃ e' c, evalFStmt oracleSem p fuel (.whileTrue cond body) env = pure (some (e', c)) ∧ P e' c :=
  ⟨env, { steps := 1 }, FunVM.Syntax.evalFStmt_whileTrue_false (oracleSem := oracleSem) (p := p) fuel _ _ env (hA.get cond hc), hp⟩

private theorem nat_beq_eq_decide (a b : Nat) : Nat.beq a b = decide (a = b) := by
  rw [Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_eq]

private theorem nat_beq_of_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  rw [nat_beq_eq_decide]; exact decide_eq_false h

private theorem nat_beq_self_true (a : Nat) : Nat.beq a a = true := by
  rw [Nat.beq_eq]

/-! ## 2. `revListFn` (`33`) and `sidEqFn` (`34`) -/

private def revListBody : FStmt :=
  FunVM.Lib.Crypto.seqList [.head 4 1, .tail 1 1, .mkCons 2 4 2, .isNil 3 1, .boolNot 3 3]

private theorem eval_revList_loop {ι : Type} {W : OracleSpec ι}
    {oracleSem : OracleHandler W} {p : FProg} :
    ∀ (xs acc : List FVal) (fuel : Nat) (env : FEnv),
      xs.length ≤ fuel →
      EnvAgrees env [(1, .list xs), (2, .list acc), (3, .bool (!xs.isEmpty))] →
      ∃ e' c, evalFStmt oracleSem p fuel (.whileTrue 3 revListBody) env = pure (some (e', c)) ∧
        e' 2 = .list (xs.reverseAux acc) ∧
        c.steps ≤ 6 * xs.length + 1 ∧ c.bulk = 0 ∧ c.q = 0 ∧ c.heap ≤ 7 * xs.length
  | [], acc, fuel, env, _, hA =>
      pure_while_stop_ex hA rfl ⟨hA.get 2 rfl, Nat.le_refl _, rfl, rfl, Nat.le_refl _⟩
  | x :: tl, acc, fuel + 1, env, hFuel, hA => by
      rcases runBlock_sound hA (s := revListBody) rfl with ⟨e1, hB, hA1⟩
      rcases eval_revList_loop tl (x :: acc) fuel e1 (Nat.le_of_succ_le_succ hFuel)
        (mkA3 (hA1.get 1 rfl) (hA1.get 2 rfl) (hA1.get 3 rfl)) with
        ⟨e2, c2, hRest, hR, hs2, hb2, hq2, hh2⟩
      exact ⟨e2, _, evalFStmt_whileTrue_pure_step (hA.get 3 rfl) (evalFStmt_of_evalPureBlock fuel hB) hRest,
        hR, cost_rec0 (Nat.le_refl 5) rfl rfl (Nat.le_refl 7) hs2 hb2 hq2 hh2 rfl rfl⟩

theorem eval_revListFn {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W} {p : FProg}
    (xs : List FVal) {fuel : Nat} (hFuel : xs.length ≤ fuel) :
    ∃ e' c,
      evalFStmt oracleSem p fuel revListFn.body (mkCalleeEnv [.list xs]) = pure (some (e', c)) ∧
      e' 0 = .list xs.reverse ∧
      c.steps ≤ 6 * xs.length + 6 ∧ c.bulk = 0 ∧ c.q = 0 ∧ c.heap ≤ 7 * xs.length + 4 := by
  refine evalFStmt_peel_regs_ex (n := 4) (s := revListFn.body) (envAgrees_mkCalleeEnv _) rfl ?_
  intro e0 hA0
  rcases eval_revList_loop (oracleSem := oracleSem) (p := p) xs [] fuel e0 hFuel
    (mkA3 (hA0.get 1 rfl) (hA0.get 2 rfl) (hA0.get 3 rfl)) with ⟨e1, c1, hLoop, hr2, hs1, hb1, hq1, hh1⟩
  rcases runBlock_sound (.cons hr2 .nil) (s := FunVM.Lib.Crypto.seqList [.mov 0 2]) rfl with ⟨e2, hB, hA2⟩
  exact ⟨e2, c1 + { steps := 1 }, evalFStmt_seq_pure hLoop (evalFStmt_of_evalPureBlock fuel hB),
    hA2.get 0 rfl,
    by simpa only [fcost_add_steps] using Nat.le_trans (Nat.add_le_add_left (nat_lin_add_const hs1 rfl) 4)
         (Nat.le_of_eq (Nat.add_left_comm 4 (6 * xs.length) 2)),
    by simp [fcost_add_bulk, hb1], by simp [fcost_add_q, hq1],
    by simp only [fcost_add_heap, Nat.add_zero]; rw [Nat.add_comm]; exact Nat.add_le_add hh1 (Nat.le_refl 4)⟩

private theorem eval_sidEqFn_tag_ne {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {fuel t1 t2 : Nat} {v1 v2 : FVal} (hne : t1 ≠ t2) :
    ∃ e' c,
      evalFStmt oracleSem p fuel sidEqFn.body (mkCalleeEnv [.tagged t1 v1, .tagged t2 v2]) =
        pure (some (e', c)) ∧
      e' 0 = .bool false ∧ c.steps ≤ 24 ∧ c.bulk = 0 ∧ c.q = 0 ∧ c.heap ≤ 20 := by
  refine evalFStmt_peel_regs_ex (n := 3) (s := sidEqFn.body) (envAgrees_mkCalleeEnv _) rfl ?_
  intro _ hA; refine pure_if_false_ex hA rfl (nat_beq_of_ne hne) ?_
  refine evalFStmt_block_regs_ex hA rfl ?_
  intro _ hA'; exact ⟨hA'.get 0 rfl, by decide, rfl, rfl, by decide⟩

private theorem eval_sidEqFn_pair2 {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {fuel t a1 b1 a2 b2 : Nat} (ht : t < 2) :
    ∃ e' c,
      evalFStmt oracleSem p fuel sidEqFn.body
        (mkCalleeEnv [.tagged t (.tuple [.nat a1, .nat b1]), .tagged t (.tuple [.nat a2, .nat b2])]) =
        pure (some (e', c)) ∧
      e' 0 = .bool (decide (a1 = a2 ∧ b1 = b2)) ∧
      c.steps ≤ 24 ∧ c.bulk = 0 ∧ c.q = 0 ∧ c.heap ≤ 20 := by
  refine evalFStmt_peel_regs_ex (n := 3) (s := sidEqFn.body) (envAgrees_mkCalleeEnv _) rfl ?_
  intro _ hA; refine pure_if_true_ex hA rfl (nat_beq_self_true t) ?_
  refine evalFStmt_peel_regs_ex (n := 5) hA rfl ?_; intro _ hA1
  cases ha : Nat.beq a1 a2 with
  | false =>
      have hne : a1 ≠ a2 := fun h => by rw [h, Nat.beq_refl] at ha; cases ha
      refine pure_if_false_ex hA1 rfl ha ?_; refine evalFStmt_block_regs_ex hA1 rfl ?_
      intro _ hA'; exact ⟨by rw [hA'.get 0 rfl]; simp [hne], by decide, rfl, rfl, by decide⟩
  | true =>
      have heq : a1 = a2 := Nat.eq_of_beq_eq_true ha
      refine pure_if_true_ex hA1 rfl ha ?_; refine evalFStmt_peel_regs_ex (n := 2) hA1 rfl ?_; intro _ hA2
      refine pure_if_true_ex hA2 rfl (Nat.blt_eq.mpr ht) ?_; refine evalFStmt_block_regs_ex hA2 rfl ?_
      intro _ hA'; exact ⟨by rw [hA'.get (v := .bool (Nat.beq b1 b2)) 0 rfl, nat_beq_eq_decide]; simp [heq], by decide, rfl, rfl, by decide⟩

private theorem eval_sidEqFn_pair3 {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {fuel t a1 b1 c1 a2 b2 c2 : Nat} (ht : ¬(t < 2)) :
    ∃ e' c,
      evalFStmt oracleSem p fuel sidEqFn.body
        (mkCalleeEnv [.tagged t (.tuple [.nat a1, .tuple [.nat b1, .nat c1]]),
                      .tagged t (.tuple [.nat a2, .tuple [.nat b2, .nat c2]])]) =
        pure (some (e', c)) ∧
      e' 0 = .bool (decide (a1 = a2 ∧ b1 = b2 ∧ c1 = c2)) ∧
      c.steps ≤ 24 ∧ c.bulk = 0 ∧ c.q = 0 ∧ c.heap ≤ 20 := by
  refine evalFStmt_peel_regs_ex (n := 3) (s := sidEqFn.body) (envAgrees_mkCalleeEnv _) rfl ?_
  intro _ hA; refine pure_if_true_ex hA rfl (nat_beq_self_true t) ?_
  refine evalFStmt_peel_regs_ex (n := 5) hA rfl ?_; intro _ hA1
  cases ha : Nat.beq a1 a2 with
  | false =>
      have hne : a1 ≠ a2 := fun h => by rw [h, Nat.beq_refl] at ha; cases ha
      refine pure_if_false_ex hA1 rfl ha ?_; refine evalFStmt_block_regs_ex hA1 rfl ?_
      intro _ hA'; exact ⟨by rw [hA'.get 0 rfl]; simp [hne], by decide, rfl, rfl, by decide⟩
  | true =>
      have heqa : a1 = a2 := Nat.eq_of_beq_eq_true ha
      have hblt : Nat.blt t 2 = false := by
        cases h : Nat.blt t 2 with | false => rfl | true => exact absurd (Nat.blt_eq.mp h) ht
      refine pure_if_true_ex hA1 rfl ha ?_; refine evalFStmt_peel_regs_ex (n := 2) hA1 rfl ?_; intro _ hA2
      refine pure_if_false_ex hA2 rfl hblt ?_; refine evalFStmt_peel_regs_ex (n := 5) hA2 rfl ?_; intro _ hA3
      cases hb : Nat.beq b1 b2 with
      | false =>
          have hneb : b1 ≠ b2 := fun h => by rw [h, Nat.beq_refl] at hb; cases hb
          refine pure_if_false_ex hA3 rfl hb ?_; refine evalFStmt_block_regs_ex hA3 rfl ?_
          intro _ hA'; exact ⟨by rw [hA'.get 0 rfl]; simp [hneb], by decide, rfl, rfl, by decide⟩
      | true =>
          have heqb : b1 = b2 := Nat.eq_of_beq_eq_true hb
          refine pure_if_true_ex hA3 rfl hb ?_; refine evalFStmt_block_regs_ex hA3 rfl ?_
          intro _ hA'; exact ⟨by rw [hA'.get (v := .bool (Nat.beq c1 c2)) 0 rfl, nat_beq_eq_decide]; simp [heqa, heqb], by decide, rfl, rfl, by decide⟩

theorem eval_sidEqFn {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W} {p : FProg}
    {S : Setup} (s1 s2 : SessionId S) (fuel : Nat) :
    ∃ e' c,
      evalFStmt oracleSem p fuel sidEqFn.body
        (mkCalleeEnv [sessionIdToFVal s1, sessionIdToFVal s2]) = pure (some (e', c)) ∧
      e' 0 = .bool (decide (s1 = s2)) ∧
      c.steps ≤ 24 ∧ c.bulk = 0 ∧ c.q = 0 ∧ c.heap ≤ 20 := by
  cases s1 <;> cases s2 <;> simp only [sessionIdToFVal]
  · rcases eval_sidEqFn_pair2 (oracleSem := oracleSem) (p := p) (fuel := fuel) (t := 0) (by decide) with ⟨e, c, h1, h2, h3⟩
    exact ⟨e, c, h1, by rw [h2]; congr 1; apply decide_eq_decide.mpr; simp [Fin.ext_iff], h3⟩
  · simpa using eval_sidEqFn_tag_ne (oracleSem := oracleSem) (p := p) (fuel := fuel) (by decide : (0 : Nat) ≠ 1)
  · simpa using eval_sidEqFn_tag_ne (oracleSem := oracleSem) (p := p) (fuel := fuel) (by decide : (0 : Nat) ≠ 2)
  · simpa using eval_sidEqFn_tag_ne (oracleSem := oracleSem) (p := p) (fuel := fuel) (by decide : (0 : Nat) ≠ 3)
  · simpa using eval_sidEqFn_tag_ne (oracleSem := oracleSem) (p := p) (fuel := fuel) (by decide : (1 : Nat) ≠ 0)
  · rcases eval_sidEqFn_pair2 (oracleSem := oracleSem) (p := p) (fuel := fuel) (t := 1) (by decide) with ⟨e, c, h1, h2, h3⟩
    exact ⟨e, c, h1, by rw [h2]; congr 1; apply decide_eq_decide.mpr; simp [Fin.ext_iff], h3⟩
  · simpa using eval_sidEqFn_tag_ne (oracleSem := oracleSem) (p := p) (fuel := fuel) (by decide : (1 : Nat) ≠ 2)
  · simpa using eval_sidEqFn_tag_ne (oracleSem := oracleSem) (p := p) (fuel := fuel) (by decide : (1 : Nat) ≠ 3)
  · simpa using eval_sidEqFn_tag_ne (oracleSem := oracleSem) (p := p) (fuel := fuel) (by decide : (2 : Nat) ≠ 0)
  · simpa using eval_sidEqFn_tag_ne (oracleSem := oracleSem) (p := p) (fuel := fuel) (by decide : (2 : Nat) ≠ 1)
  · rcases eval_sidEqFn_pair3 (oracleSem := oracleSem) (p := p) (fuel := fuel) (t := 2) (by decide) with ⟨e, c, h1, h2, h3⟩
    exact ⟨e, c, h1, by rw [h2]; congr 1; apply decide_eq_decide.mpr; simp [Fin.ext_iff], h3⟩
  · simpa using eval_sidEqFn_tag_ne (oracleSem := oracleSem) (p := p) (fuel := fuel) (by decide : (2 : Nat) ≠ 3)
  · simpa using eval_sidEqFn_tag_ne (oracleSem := oracleSem) (p := p) (fuel := fuel) (by decide : (3 : Nat) ≠ 0)
  · simpa using eval_sidEqFn_tag_ne (oracleSem := oracleSem) (p := p) (fuel := fuel) (by decide : (3 : Nat) ≠ 1)
  · simpa using eval_sidEqFn_tag_ne (oracleSem := oracleSem) (p := p) (fuel := fuel) (by decide : (3 : Nat) ≠ 2)
  · rcases eval_sidEqFn_pair3 (oracleSem := oracleSem) (p := p) (fuel := fuel) (t := 3) (by decide) with ⟨e, c, h1, h2, h3⟩
    exact ⟨e, c, h1, by rw [h2]; congr 1; apply decide_eq_decide.mpr; simp [Fin.ext_iff], h3⟩

/-! ## 3. Pure Search Helpers (`35..40`, `48`) -/

private def findPrinBody : FStmt :=
  FunVM.Lib.Crypto.seqList [
    .head 4 2, .tail 2 2, .getField 5 4 0, .natOp 6 .eq 5 1,
    .ifTrue 6 (FunVM.Lib.Crypto.seqList [.mkTag 0 1 4, .constBool 3 false])
      (FunVM.Lib.Crypto.seqList [.isNil 3 2, .boolNot 3 3]) ]

private theorem eval_findPrinById_loop {ι : Type} {W : OracleSpec ι}
    {oracleSem : OracleHandler W} {p : FProg} (target : Nat) :
    ∀ (ps : List (Nat × PrincipalEntry)) (fuel : Nat) (env : FEnv),
      ps.length ≤ fuel →
      EnvAgrees env [(0, .tagged 0 .unit), (1, .nat target),
        (2, .list (ps.map fun e => prinEntryToFVal e.1 e.2)), (3, .bool (!ps.isEmpty))] →
      ∃ e' c, evalFStmt oracleSem p fuel (.whileTrue 3 findPrinBody) env = pure (some (e', c)) ∧
        e' 0 = optToFVal (fun e => prinEntryToFVal e.1 e.2) (ps.find? fun e => e.1 == target) ∧
        c.steps ≤ 10 * ps.length + 1 ∧ c.bulk = 0 ∧ c.q = 0 ∧ c.heap ≤ 12 * ps.length
  | [], fuel, env, _, hA =>
      pure_while_stop_ex hA rfl ⟨by simpa [optToFVal] using hA.get 0 rfl, Nat.le_refl _, rfl, rfl, Nat.le_refl _⟩
  | hd :: tl, fuel + 1, env, hFuel, hA => by
      rcases runPrefix_sound (n := 4) (s := findPrinBody) (c0 := {}) hA rfl with ⟨e1, hPre, hA1⟩
      cases hEq : (hd.1 == target) with
      | true =>
          rcases runBlock_sound hA1 (s := FunVM.Lib.Crypto.seqList [.mkTag 0 1 4, .constBool 3 false]) rfl with ⟨e2, hB, hA2⟩
          exact ⟨e2, _, evalFStmt_whileTrue_pure_step (hA.get 3 rfl)
              (evalFStmt_peel_pure hPre (evalFStmt_ifTrue_pure_true (hA1.get_bool 6 rfl hEq) (evalFStmt_of_evalPureBlock fuel hB)))
              (FunVM.Syntax.evalFStmt_whileTrue_false (oracleSem := oracleSem) (p := p) fuel _ _ e2 (hA2.get 3 rfl)),
            by simp only [List.find?_cons, hEq, optToFVal, hA2.get 0 rfl],
            cost_early0 (s1 := 7) (h1 := 7) (by decide) rfl rfl (by decide) rfl rfl⟩
      | false =>
          rcases runBlock_sound hA1 (s := FunVM.Lib.Crypto.seqList [.isNil 3 2, .boolNot 3 3]) rfl with ⟨e2, hB, hA2⟩
          rcases eval_findPrinById_loop target tl fuel e2 (Nat.le_of_succ_le_succ hFuel)
            (mkA4 (hA2.get 0 rfl) (hA2.get 1 rfl) (hA2.get 2 rfl) (get_not_isEmpty_map hA2 3 rfl)) with
            ⟨e3, c2, hRest, hR, hs2, hb2, hq2, hh2⟩
          exact ⟨e3, _, evalFStmt_whileTrue_pure_step (hA.get 3 rfl)
              (evalFStmt_peel_pure hPre (evalFStmt_ifTrue_pure_false (hA1.get_bool 6 rfl hEq) (evalFStmt_of_evalPureBlock fuel hB))) hRest,
            by simp only [List.find?_cons, hEq, hR],
            cost_rec0 (s1 := 7) (h1 := 6) (by decide) rfl rfl (by decide) hs2 hb2 hq2 hh2 rfl rfl⟩

theorem eval_findPrinByIdFn {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W} {p : FProg}
    (ps : List (Nat × PrincipalEntry)) (target : Nat) {fuel : Nat} (hFuel : ps.length ≤ fuel) :
    ∃ e' c,
      evalFStmt oracleSem p fuel findPrinByIdFn.body
        (mkCalleeEnv [.list (ps.map fun e => prinEntryToFVal e.1 e.2), .nat target]) =
        pure (some (e', c)) ∧
      e' 0 = optToFVal (fun e => prinEntryToFVal e.1 e.2) (ps.find? fun e => e.1 == target) ∧
      c.steps ≤ 10 * ps.length + 10 ∧ c.bulk = 0 ∧ c.q = 0 ∧ c.heap ≤ 12 * ps.length + 12 := by
  refine evalFStmt_peel_regs_ex (n := 5) (s := findPrinByIdFn.body) (envAgrees_mkCalleeEnv _) rfl ?_
  intro e0 hA0
  rcases eval_findPrinById_loop (oracleSem := oracleSem) (p := p) target ps fuel e0 hFuel
    (mkA4 (hA0.get 0 rfl) (hA0.get 1 rfl) (hA0.get 2 rfl) (get_not_isEmpty_map hA0 3 rfl)) with
    ⟨e', c1, hLoop, hR, hs1, hb1, hq1, hh1⟩
  exact ⟨e', c1, hLoop, hR, cost_pre0 (Nat.le_refl 5) rfl rfl (Nat.le_refl 8) hs1 hb1 hq1 hh1 rfl rfl⟩

private def findSpkBody : FStmt :=
  FunVM.Lib.Crypto.seqList [
    .head 5 3, .tail 3 3, .getField 6 5 0, .natOp 7 .eq 6 1,
    .ifTrue 7 (FunVM.Lib.Crypto.seqList [.getField 6 5 1, .natOp 7 .eq 6 2,
      .ifTrue 7 (FunVM.Lib.Crypto.seqList [.mkTag 0 1 5, .constBool 4 false])
        (FunVM.Lib.Crypto.seqList [.isNil 4 3, .boolNot 4 4]) ])
      (FunVM.Lib.Crypto.seqList [.isNil 4 3, .boolNot 4 4]) ]

private theorem eval_findSpkByKey_loop {ι : Type} {W : OracleSpec ι}
    {oracleSem : OracleHandler W} {p : FProg} (u j : Nat) :
    ∀ (spks : List ((Nat × Nat) × SpkBundleEntry)) (fuel : Nat) (env : FEnv),
      spks.length ≤ fuel →
      EnvAgrees env [(0, .tagged 0 .unit), (1, .nat u), (2, .nat j),
        (3, .list (spks.map fun e => spkEntryToFVal e.1 e.2)), (4, .bool (!spks.isEmpty))] →
      ∃ e' c, evalFStmt oracleSem p fuel (.whileTrue 4 findSpkBody) env = pure (some (e', c)) ∧
        e' 0 = optToFVal (fun e => spkEntryToFVal e.1 e.2) (spks.find? fun e => e.1 == (u, j)) ∧
        c.steps ≤ 14 * spks.length + 1 ∧ c.bulk = 0 ∧ c.q = 0 ∧ c.heap ≤ 16 * spks.length
  | [], fuel, env, _, hA =>
      pure_while_stop_ex hA rfl ⟨by simpa [optToFVal] using hA.get 0 rfl, Nat.le_refl _, rfl, rfl, Nat.le_refl _⟩
  | hd :: tl, fuel + 1, env, hFuel, hA => by
      have hStep : ∃ e1 c1, evalFStmt oracleSem p fuel findSpkBody env = pure (some (e1, c1)) ∧
          (((hd.1 == (u, j)) = true ∧ e1 0 = .tagged 1 (spkEntryToFVal hd.1 hd.2) ∧ e1 4 = .bool false) ∨
           ((hd.1 == (u, j)) = false ∧ EnvAgrees e1 [(0, .tagged 0 .unit), (1, .nat u), (2, .nat j),
             (3, .list (tl.map fun e => spkEntryToFVal e.1 e.2)), (4, .bool (!tl.isEmpty))])) ∧
          c1.steps ≤ 12 ∧ c1.bulk = 0 ∧ c1.q = 0 ∧ c1.heap ≤ 12 := by
        refine evalFStmt_peel_regs_ex (n := 4) (s := findSpkBody) hA rfl ?_; intro _ hA1
        cases hu : (hd.1.1 == u) with
        | false =>
            refine pure_if_false_ex hA1 rfl hu ?_; refine evalFStmt_block_regs_ex hA1 rfl ?_; intro _ hA2
            exact ⟨Or.inr ⟨by change (hd.1.1 == u && hd.1.2 == j) = false; simp [hu], mkA5 (hA2.get 0 rfl) (hA2.get 1 rfl) (hA2.get 2 rfl) (hA2.get 3 rfl) (get_not_isEmpty_map hA2 4 rfl)⟩,
              Nat.le_of_ble_eq_true rfl, rfl, rfl, Nat.le_of_ble_eq_true rfl⟩
        | true =>
            refine pure_if_true_ex hA1 rfl hu ?_; refine evalFStmt_peel_regs_ex (n := 2) hA1 rfl ?_; intro _ hA2
            cases hj : (hd.1.2 == j) with
            | false =>
                refine pure_if_false_ex hA2 rfl hj ?_; refine evalFStmt_block_regs_ex hA2 rfl ?_; intro _ hA3
                exact ⟨Or.inr ⟨by change (hd.1.1 == u && hd.1.2 == j) = false; simp [hj], mkA5 (hA3.get 0 rfl) (hA3.get 1 rfl) (hA3.get 2 rfl) (hA3.get 3 rfl) (get_not_isEmpty_map hA3 4 rfl)⟩,
                  Nat.le_of_ble_eq_true rfl, rfl, rfl, Nat.le_of_ble_eq_true rfl⟩
            | true =>
                refine pure_if_true_ex hA2 rfl hj ?_; refine evalFStmt_block_regs_ex hA2 rfl ?_; intro _ hA3
                exact ⟨Or.inl ⟨by change (hd.1.1 == u && hd.1.2 == j) = true; simp [hu, hj], hA3.get 0 rfl, hA3.get 4 rfl⟩,
                  Nat.le_of_ble_eq_true rfl, rfl, rfl, Nat.le_of_ble_eq_true rfl⟩
      rcases hStep with ⟨e1, c1, hB, hRes, hs1, hb1, hq1, hh1⟩
      rcases hRes with ⟨hM, he0, he4⟩ | ⟨hM, hA1⟩
      · exact ⟨e1, _, evalFStmt_whileTrue_pure_step (hA.get 4 rfl) hB
            (FunVM.Syntax.evalFStmt_whileTrue_false (oracleSem := oracleSem) (p := p) fuel _ _ e1 he4),
          by simp only [List.find?_cons, hM, optToFVal, he0], cost_early0 hs1 hb1 hq1 hh1 rfl rfl⟩
      · rcases eval_findSpkByKey_loop u j tl fuel e1 (Nat.le_of_succ_le_succ hFuel) hA1 with
          ⟨e2, c2, hRest, hR, hs2, hb2, hq2, hh2⟩
        exact ⟨e2, _, evalFStmt_whileTrue_pure_step (hA.get 4 rfl) hB hRest,
          by simp only [List.find?_cons, hM, hR], cost_rec0 hs1 hb1 hq1 hh1 hs2 hb2 hq2 hh2 rfl rfl⟩

theorem eval_findSpkByKeyFn {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W} {p : FProg}
    (spks : List ((Nat × Nat) × SpkBundleEntry)) (u j : Nat) {fuel : Nat} (hFuel : spks.length ≤ fuel) :
    ∃ e' c,
      evalFStmt oracleSem p fuel findSpkByKeyFn.body
        (mkCalleeEnv [.list (spks.map fun e => spkEntryToFVal e.1 e.2), .nat u, .nat j]) =
        pure (some (e', c)) ∧
      e' 0 = optToFVal (fun e => spkEntryToFVal e.1 e.2) (spks.find? fun e => e.1 == (u, j)) ∧
      c.steps ≤ 14 * spks.length + 10 ∧ c.bulk = 0 ∧ c.q = 0 ∧ c.heap ≤ 16 * spks.length + 12 := by
  refine evalFStmt_peel_regs_ex (n := 5) (s := findSpkByKeyFn.body) (envAgrees_mkCalleeEnv _) rfl ?_
  intro e0 hA0
  rcases eval_findSpkByKey_loop (oracleSem := oracleSem) (p := p) u j spks fuel e0 hFuel
    (mkA5 (hA0.get 0 rfl) (hA0.get 1 rfl) (hA0.get 2 rfl) (hA0.get 3 rfl) (get_not_isEmpty_map hA0 4 rfl)) with
    ⟨e', c1, hLoop, hR, hs1, hb1, hq1, hh1⟩
  exact ⟨e', c1, hLoop, hR, cost_pre0 (Nat.le_refl 5) rfl rfl (Nat.le_refl 8) hs1 hb1 hq1 hh1 rfl rfl⟩

private def findOpkBody : FStmt :=
  FunVM.Lib.Crypto.seqList [
    .head 6 4, .tail 4 4, .getField 7 6 0, .natOp 8 .eq 7 1,
    .ifTrue 8 (FunVM.Lib.Crypto.seqList [.getField 7 6 1, .natOp 8 .eq 7 2,
      .ifTrue 8 (FunVM.Lib.Crypto.seqList [.getField 7 6 2, .natOp 8 .eq 7 3,
        .ifTrue 8 (FunVM.Lib.Crypto.seqList [.mkTag 0 1 6, .constBool 5 false])
          (FunVM.Lib.Crypto.seqList [.isNil 5 4, .boolNot 5 5]) ])
        (FunVM.Lib.Crypto.seqList [.isNil 5 4, .boolNot 5 5]) ])
      (FunVM.Lib.Crypto.seqList [.isNil 5 4, .boolNot 5 5]) ]

private theorem eval_findOpkByKey_loop {ι : Type} {W : OracleSpec ι}
    {oracleSem : OracleHandler W} {p : FProg} (u j o : Nat) :
    ∀ (opks : List ((Nat × Nat × Nat) × OpkEntry)) (fuel : Nat) (env : FEnv),
      opks.length ≤ fuel →
      EnvAgrees env [(0, .tagged 0 .unit), (1, .nat u), (2, .nat j), (3, .nat o),
        (4, .list (opks.map fun e => opkEntryToFVal e.1 e.2)), (5, .bool (!opks.isEmpty))] →
      ∃ e' c, evalFStmt oracleSem p fuel (.whileTrue 5 findOpkBody) env = pure (some (e', c)) ∧
        e' 0 = optToFVal (fun e => opkEntryToFVal e.1 e.2) (opks.find? fun e => e.1 == (u, j, o)) ∧
        c.steps ≤ 18 * opks.length + 1 ∧ c.bulk = 0 ∧ c.q = 0 ∧ c.heap ≤ 20 * opks.length
  | [], fuel, env, _, hA =>
      pure_while_stop_ex hA rfl ⟨by simpa [optToFVal] using hA.get 0 rfl, Nat.le_refl _, rfl, rfl, Nat.le_refl _⟩
  | hd :: tl, fuel + 1, env, hFuel, hA => by
      have hStep : ∃ e1 c1, evalFStmt oracleSem p fuel findOpkBody env = pure (some (e1, c1)) ∧
          (((hd.1 == (u, j, o)) = true ∧ e1 0 = .tagged 1 (opkEntryToFVal hd.1 hd.2) ∧ e1 5 = .bool false) ∨
           ((hd.1 == (u, j, o)) = false ∧ EnvAgrees e1 [(0, .tagged 0 .unit), (1, .nat u), (2, .nat j), (3, .nat o),
             (4, .list (tl.map fun e => opkEntryToFVal e.1 e.2)), (5, .bool (!tl.isEmpty))])) ∧
          c1.steps ≤ 16 ∧ c1.bulk = 0 ∧ c1.q = 0 ∧ c1.heap ≤ 16 := by
        refine evalFStmt_peel_regs_ex (n := 4) (s := findOpkBody) hA rfl ?_; intro _ hA1
        cases hu : (hd.1.1 == u) with
        | false =>
            refine pure_if_false_ex hA1 rfl hu ?_; refine evalFStmt_block_regs_ex hA1 rfl ?_; intro _ hA2
            exact ⟨Or.inr ⟨by change (hd.1.1 == u && (hd.1.2.1 == j && hd.1.2.2 == o)) = false; simp [hu], mkA6 (hA2.get 0 rfl) (hA2.get 1 rfl) (hA2.get 2 rfl) (hA2.get 3 rfl) (hA2.get 4 rfl) (get_not_isEmpty_map hA2 5 rfl)⟩,
              Nat.le_of_ble_eq_true rfl, rfl, rfl, Nat.le_of_ble_eq_true rfl⟩
        | true =>
            refine pure_if_true_ex hA1 rfl hu ?_; refine evalFStmt_peel_regs_ex (n := 2) hA1 rfl ?_; intro _ hA2
            cases hj : (hd.1.2.1 == j) with
            | false =>
                refine pure_if_false_ex hA2 rfl hj ?_; refine evalFStmt_block_regs_ex hA2 rfl ?_; intro _ hA3
                exact ⟨Or.inr ⟨by change (hd.1.1 == u && (hd.1.2.1 == j && hd.1.2.2 == o)) = false; simp [hj], mkA6 (hA3.get 0 rfl) (hA3.get 1 rfl) (hA3.get 2 rfl) (hA3.get 3 rfl) (hA3.get 4 rfl) (get_not_isEmpty_map hA3 5 rfl)⟩,
                  Nat.le_of_ble_eq_true rfl, rfl, rfl, Nat.le_of_ble_eq_true rfl⟩
            | true =>
                refine pure_if_true_ex hA2 rfl hj ?_; refine evalFStmt_peel_regs_ex (n := 2) hA2 rfl ?_; intro _ hA3
                cases ho : (hd.1.2.2 == o) with
                | false =>
                    refine pure_if_false_ex hA3 rfl ho ?_; refine evalFStmt_block_regs_ex hA3 rfl ?_; intro _ hA4
                    exact ⟨Or.inr ⟨by change (hd.1.1 == u && (hd.1.2.1 == j && hd.1.2.2 == o)) = false; simp [ho], mkA6 (hA4.get 0 rfl) (hA4.get 1 rfl) (hA4.get 2 rfl) (hA4.get 3 rfl) (hA4.get 4 rfl) (get_not_isEmpty_map hA4 5 rfl)⟩,
                      Nat.le_of_ble_eq_true rfl, rfl, rfl, Nat.le_of_ble_eq_true rfl⟩
                | true =>
                    refine pure_if_true_ex hA3 rfl ho ?_; refine evalFStmt_block_regs_ex hA3 rfl ?_; intro _ hA4
                    exact ⟨Or.inl ⟨by change (hd.1.1 == u && (hd.1.2.1 == j && hd.1.2.2 == o)) = true; simp [hu, hj, ho], hA4.get 0 rfl, hA4.get 5 rfl⟩,
                      Nat.le_of_ble_eq_true rfl, rfl, rfl, Nat.le_of_ble_eq_true rfl⟩
      rcases hStep with ⟨e1, c1, hB, hRes, hs1, hb1, hq1, hh1⟩
      rcases hRes with ⟨hM, he0, he5⟩ | ⟨hM, hA1⟩
      · exact ⟨e1, _, evalFStmt_whileTrue_pure_step (hA.get 5 rfl) hB
            (FunVM.Syntax.evalFStmt_whileTrue_false (oracleSem := oracleSem) (p := p) fuel _ _ e1 he5),
          by simp only [List.find?_cons, hM, optToFVal, he0], cost_early0 hs1 hb1 hq1 hh1 rfl rfl⟩
      · rcases eval_findOpkByKey_loop u j o tl fuel e1 (Nat.le_of_succ_le_succ hFuel) hA1 with
          ⟨e2, c2, hRest, hR, hs2, hb2, hq2, hh2⟩
        exact ⟨e2, _, evalFStmt_whileTrue_pure_step (hA.get 5 rfl) hB hRest,
          by simp only [List.find?_cons, hM, hR], cost_rec0 hs1 hb1 hq1 hh1 hs2 hb2 hq2 hh2 rfl rfl⟩

theorem eval_findOpkByKeyFn {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W} {p : FProg}
    (opks : List ((Nat × Nat × Nat) × OpkEntry)) (u j o : Nat) {fuel : Nat}
    (hFuel : opks.length ≤ fuel) :
    ∃ e' c,
      evalFStmt oracleSem p fuel findOpkByKeyFn.body
        (mkCalleeEnv [.list (opks.map fun e => opkEntryToFVal e.1 e.2), .nat u, .nat j, .nat o]) =
        pure (some (e', c)) ∧
      e' 0 = optToFVal (fun e => opkEntryToFVal e.1 e.2) (opks.find? fun e => e.1 == (u, j, o)) ∧
      c.steps ≤ 18 * opks.length + 10 ∧ c.bulk = 0 ∧ c.q = 0 ∧ c.heap ≤ 20 * opks.length + 12 := by
  refine evalFStmt_peel_regs_ex (n := 5) (s := findOpkByKeyFn.body) (envAgrees_mkCalleeEnv _) rfl ?_
  intro e0 hA0
  rcases eval_findOpkByKey_loop (oracleSem := oracleSem) (p := p) u j o opks fuel e0 hFuel
    (mkA6 (hA0.get 0 rfl) (hA0.get 1 rfl) (hA0.get 2 rfl) (hA0.get 3 rfl) (hA0.get 4 rfl) (get_not_isEmpty_map hA0 5 rfl)) with
    ⟨e', c1, hLoop, hR, hs1, hb1, hq1, hh1⟩
  exact ⟨e', c1, hLoop, hR, cost_pre0 (Nat.le_refl 5) rfl rfl (Nat.le_refl 8) hs1 hb1 hq1 hh1 rfl rfl⟩

private def hasTripleBody : FStmt :=
  FunVM.Lib.Crypto.seqList [
    .head 6 4, .tail 4 4, .getField 7 6 0, .natOp 8 .eq 7 1,
    .ifTrue 8 (FunVM.Lib.Crypto.seqList [.getField 7 6 1, .natOp 8 .eq 7 2,
      .ifTrue 8 (FunVM.Lib.Crypto.seqList [.getField 7 6 2, .natOp 8 .eq 7 3,
        .ifTrue 8 (FunVM.Lib.Crypto.seqList [.constBool 0 true, .constBool 5 false])
          (FunVM.Lib.Crypto.seqList [.isNil 5 4, .boolNot 5 5]) ])
        (FunVM.Lib.Crypto.seqList [.isNil 5 4, .boolNot 5 5]) ])
      (FunVM.Lib.Crypto.seqList [.isNil 5 4, .boolNot 5 5]) ]

private theorem eval_hasTriple_loop {ι : Type} {W : OracleSpec ι}
    {oracleSem : OracleHandler W} {p : FProg} (a b c0 : Nat) :
    ∀ (ts : List (Nat × Nat × Nat)) (fuel : Nat) (env : FEnv),
      ts.length ≤ fuel →
      EnvAgrees env [(0, .bool false), (1, .nat a), (2, .nat b), (3, .nat c0),
        (4, .list (ts.map tripleToFVal)), (5, .bool (!ts.isEmpty))] →
      ∃ e' c, evalFStmt oracleSem p fuel (.whileTrue 5 hasTripleBody) env = pure (some (e', c)) ∧
        e' 0 = .bool (decide ((a, b, c0) ∈ ts)) ∧
        c.steps ≤ 18 * ts.length + 1 ∧ c.bulk = 0 ∧ c.q = 0 ∧ c.heap ≤ 20 * ts.length
  | [], fuel, env, _, hA =>
      pure_while_stop_ex hA rfl ⟨by simpa using hA.get 0 rfl, Nat.le_refl _, rfl, rfl, Nat.le_refl _⟩
  | hd :: tl, fuel + 1, env, hFuel, hA => by
      have hStep : ∃ e1 c1, evalFStmt oracleSem p fuel hasTripleBody env = pure (some (e1, c1)) ∧
          (((a, b, c0) = hd ∧ e1 0 = .bool true ∧ e1 5 = .bool false) ∨
           ((a, b, c0) ≠ hd ∧ EnvAgrees e1 [(0, .bool false), (1, .nat a), (2, .nat b), (3, .nat c0),
             (4, .list (tl.map tripleToFVal)), (5, .bool (!tl.isEmpty))])) ∧
          c1.steps ≤ 16 ∧ c1.bulk = 0 ∧ c1.q = 0 ∧ c1.heap ≤ 16 := by
        refine evalFStmt_peel_regs_ex (n := 4) (s := hasTripleBody) hA rfl ?_; intro _ hA1
        cases ha : Nat.beq hd.1 a with
        | false =>
            have hne : (a, b, c0) ≠ hd := fun h => by rw [← h, Nat.beq_refl] at ha; cases ha
            refine pure_if_false_ex hA1 rfl ha ?_; refine evalFStmt_block_regs_ex hA1 rfl ?_; intro _ hA2
            exact ⟨Or.inr ⟨hne, mkA6 (hA2.get 0 rfl) (hA2.get 1 rfl) (hA2.get 2 rfl) (hA2.get 3 rfl) (hA2.get 4 rfl) (get_not_isEmpty_map hA2 5 rfl)⟩,
              by decide, rfl, rfl, by decide⟩
        | true =>
            refine pure_if_true_ex hA1 rfl ha ?_; refine evalFStmt_peel_regs_ex (n := 2) hA1 rfl ?_; intro _ hA2
            cases hb : Nat.beq hd.2.1 b with
            | false =>
                have hne : (a, b, c0) ≠ hd := fun h => by rw [← h, Nat.beq_refl] at hb; cases hb
                refine pure_if_false_ex hA2 rfl hb ?_; refine evalFStmt_block_regs_ex hA2 rfl ?_; intro _ hA3
                exact ⟨Or.inr ⟨hne, mkA6 (hA3.get 0 rfl) (hA3.get 1 rfl) (hA3.get 2 rfl) (hA3.get 3 rfl) (hA3.get 4 rfl) (get_not_isEmpty_map hA3 5 rfl)⟩,
                  by decide, rfl, rfl, by decide⟩
            | true =>
                refine pure_if_true_ex hA2 rfl hb ?_; refine evalFStmt_peel_regs_ex (n := 2) hA2 rfl ?_; intro _ hA3
                cases hc : Nat.beq hd.2.2 c0 with
                | false =>
                    have hne : (a, b, c0) ≠ hd := fun h => by rw [← h, Nat.beq_refl] at hc; cases hc
                    refine pure_if_false_ex hA3 rfl hc ?_; refine evalFStmt_block_regs_ex hA3 rfl ?_; intro _ hA4
                    exact ⟨Or.inr ⟨hne, mkA6 (hA4.get 0 rfl) (hA4.get 1 rfl) (hA4.get 2 rfl) (hA4.get 3 rfl) (hA4.get 4 rfl) (get_not_isEmpty_map hA4 5 rfl)⟩,
                      by decide, rfl, rfl, by decide⟩
                | true =>
                    have heq : (a, b, c0) = hd := Prod.ext (Nat.eq_of_beq_eq_true ha).symm
                      (Prod.ext (Nat.eq_of_beq_eq_true hb).symm (Nat.eq_of_beq_eq_true hc).symm)
                    refine pure_if_true_ex hA3 rfl hc ?_; refine evalFStmt_block_regs_ex hA3 rfl ?_; intro _ hA4
                    exact ⟨Or.inl ⟨heq, hA4.get 0 rfl, hA4.get 5 rfl⟩, by decide, rfl, rfl, by decide⟩
      rcases hStep with ⟨e1, c1, hB, hRes, hs1, hb1, hq1, hh1⟩
      rcases hRes with ⟨hEq, he0, he5⟩ | ⟨hNe, hA1⟩
      · exact ⟨e1, _, evalFStmt_whileTrue_pure_step (hA.get 5 rfl) hB
            (FunVM.Syntax.evalFStmt_whileTrue_false (oracleSem := oracleSem) (p := p) fuel _ _ e1 he5),
          by simp [hEq, he0], cost_early0 hs1 hb1 hq1 hh1 rfl rfl⟩
      · rcases eval_hasTriple_loop a b c0 tl fuel e1 (Nat.le_of_succ_le_succ hFuel) hA1 with
          ⟨e2, c2, hRest, hR, hs2, hb2, hq2, hh2⟩
        exact ⟨e2, _, evalFStmt_whileTrue_pure_step (hA.get 5 rfl) hB hRest,
          by simp [hNe, hR], cost_rec0 hs1 hb1 hq1 hh1 hs2 hb2 hq2 hh2 rfl rfl⟩

theorem eval_hasTripleFn {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W} {p : FProg}
    (ts : List (Nat × Nat × Nat)) (a b c0 : Nat) {fuel : Nat} (hFuel : ts.length ≤ fuel) :
    ∃ e' c,
      evalFStmt oracleSem p fuel hasTripleFn.body
        (mkCalleeEnv [.list (ts.map tripleToFVal), .nat a, .nat b, .nat c0]) = pure (some (e', c)) ∧
      e' 0 = .bool (decide ((a, b, c0) ∈ ts)) ∧
      c.steps ≤ 18 * ts.length + 10 ∧ c.bulk = 0 ∧ c.q = 0 ∧ c.heap ≤ 20 * ts.length + 12 := by
  refine evalFStmt_peel_regs_ex (n := 4) (s := hasTripleFn.body) (envAgrees_mkCalleeEnv _) rfl ?_
  intro e0 hA0
  rcases eval_hasTriple_loop (oracleSem := oracleSem) (p := p) a b c0 ts fuel e0 hFuel
    (mkA6 (hA0.get 0 rfl) (hA0.get 1 rfl) (hA0.get 2 rfl) (hA0.get 3 rfl) (hA0.get 4 rfl) (get_not_isEmpty_map hA0 5 rfl)) with
    ⟨e', c1, hLoop, hR, hs1, hb1, hq1, hh1⟩
  exact ⟨e', c1, hLoop, hR, cost_pre0 (Nat.le_refl 4) rfl rfl (Nat.le_refl 6) hs1 hb1 hq1 hh1 rfl rfl⟩

private def hasSeenKyberBody : FStmt :=
  FunVM.Lib.Crypto.seqList [
    .head 7 5, .tail 5 5, .getField 8 7 0, .natOp 9 .eq 8 1,
    .ifTrue 9 (FunVM.Lib.Crypto.seqList [.getField 8 7 1, .natOp 9 .eq 8 2,
      .ifTrue 9 (FunVM.Lib.Crypto.seqList [.getField 8 7 2, .natOp 9 .eq 8 3,
        .ifTrue 9 (FunVM.Lib.Crypto.seqList [.getField 8 7 3, .bytesEq 9 8 4,
          .ifTrue 9 (FunVM.Lib.Crypto.seqList [.constBool 0 true, .constBool 6 false])
            (FunVM.Lib.Crypto.seqList [.isNil 6 5, .boolNot 6 6]) ])
          (FunVM.Lib.Crypto.seqList [.isNil 6 5, .boolNot 6 6]) ])
        (FunVM.Lib.Crypto.seqList [.isNil 6 5, .boolNot 6 6]) ])
      (FunVM.Lib.Crypto.seqList [.isNil 6 5, .boolNot 6 6]) ]

private theorem eval_hasSeenKyber_loop {ι : Type} {W : OracleSpec ι}
    {oracleSem : OracleHandler W} {p : FProg} (u : Nat) (s o : UInt32) (ct : Bytes) :
    ∀ (ks : List (Nat × UInt32 × UInt32 × Bytes)) (fuel : Nat) (env : FEnv),
      ks.length ≤ fuel →
      EnvAgrees env [(0, .bool false), (1, .nat u), (2, .nat s.toNat), (3, .nat o.toNat),
        (4, .bytes ct), (5, .list (ks.map seenKyberToFVal)), (6, .bool (!ks.isEmpty))] →
      ∃ e' c, evalFStmt oracleSem p fuel (.whileTrue 6 hasSeenKyberBody) env = pure (some (e', c)) ∧
        e' 0 = .bool (decide ((u, s, o, ct) ∈ ks)) ∧
        c.steps ≤ 22 * ks.length + 1 ∧ c.bulk ≤ ks.length * ct.length ∧ c.q = 0 ∧ c.heap ≤ 24 * ks.length
  | [], fuel, env, _, hA =>
      pure_while_stop_ex hA rfl ⟨by simpa using hA.get 0 rfl, Nat.le_refl _, Nat.zero_le _, rfl, Nat.le_refl _⟩
  | hd :: tl, fuel + 1, env, hFuel, hA => by
      have hStep : ∃ e1 c1, evalFStmt oracleSem p fuel hasSeenKyberBody env = pure (some (e1, c1)) ∧
          (((u, s, o, ct) = hd ∧ e1 0 = .bool true ∧ e1 6 = .bool false) ∨
           ((u, s, o, ct) ≠ hd ∧ EnvAgrees e1 [(0, .bool false), (1, .nat u), (2, .nat s.toNat), (3, .nat o.toNat),
             (4, .bytes ct), (5, .list (tl.map seenKyberToFVal)), (6, .bool (!tl.isEmpty))])) ∧
          c1.steps ≤ 20 ∧ c1.bulk ≤ ct.length ∧ c1.q = 0 ∧ c1.heap ≤ 20 := by
        refine evalFStmt_peel_regs_ex (n := 4) (s := hasSeenKyberBody) hA rfl ?_; intro _ hA1
        cases hu : Nat.beq hd.1 u with
        | false =>
            have hne : (u, s, o, ct) ≠ hd := fun h => by rw [← h, Nat.beq_refl] at hu; cases hu
            refine pure_if_false_ex hA1 rfl hu ?_; refine evalFStmt_block_regs_ex hA1 rfl ?_; intro _ hA2
            exact ⟨Or.inr ⟨hne, mkA7 (hA2.get 0 rfl) (hA2.get 1 rfl) (hA2.get 2 rfl) (hA2.get 3 rfl) (hA2.get 4 rfl) (hA2.get 5 rfl) (get_not_isEmpty_map hA2 6 rfl)⟩,
              by decide, Nat.zero_le _, rfl, by decide⟩
        | true =>
            refine pure_if_true_ex hA1 rfl hu ?_; refine evalFStmt_peel_regs_ex (n := 2) hA1 rfl ?_; intro _ hA2
            cases hs : Nat.beq hd.2.1.toNat s.toNat with
            | false =>
                have hne : (u, s, o, ct) ≠ hd := fun h => by rw [← h, Nat.beq_refl] at hs; cases hs
                refine pure_if_false_ex hA2 rfl hs ?_; refine evalFStmt_block_regs_ex hA2 rfl ?_; intro _ hA3
                exact ⟨Or.inr ⟨hne, mkA7 (hA3.get 0 rfl) (hA3.get 1 rfl) (hA3.get 2 rfl) (hA3.get 3 rfl) (hA3.get 4 rfl) (hA3.get 5 rfl) (get_not_isEmpty_map hA3 6 rfl)⟩,
                  by decide, Nat.zero_le _, rfl, by decide⟩
            | true =>
                refine pure_if_true_ex hA2 rfl hs ?_; refine evalFStmt_peel_regs_ex (n := 2) hA2 rfl ?_; intro _ hA3
                cases ho : Nat.beq hd.2.2.1.toNat o.toNat with
                | false =>
                    have hne : (u, s, o, ct) ≠ hd := fun h => by rw [← h, Nat.beq_refl] at ho; cases ho
                    refine pure_if_false_ex hA3 rfl ho ?_; refine evalFStmt_block_regs_ex hA3 rfl ?_; intro _ hA4
                    exact ⟨Or.inr ⟨hne, mkA7 (hA4.get 0 rfl) (hA4.get 1 rfl) (hA4.get 2 rfl) (hA4.get 3 rfl) (hA4.get 4 rfl) (hA4.get 5 rfl) (get_not_isEmpty_map hA4 6 rfl)⟩,
                      by decide, Nat.zero_le _, rfl, by decide⟩
                | true =>
                    refine pure_if_true_ex hA3 rfl ho ?_; refine evalFStmt_peel_regs_ex (n := 2) hA3 rfl ?_; intro _ hA4
                    cases hct : (hd.2.2.2 == ct) with
                    | false =>
                        have hne : (u, s, o, ct) ≠ hd := fun h => by rw [← h, beq_self_eq_true] at hct; cases hct
                        refine pure_if_false_ex hA4 rfl hct ?_; refine evalFStmt_block_regs_ex hA4 rfl ?_; intro _ hA5
                        exact ⟨Or.inr ⟨hne, mkA7 (hA5.get 0 rfl) (hA5.get 1 rfl) (hA5.get 2 rfl) (hA5.get 3 rfl) (hA5.get 4 rfl) (hA5.get 5 rfl) (get_not_isEmpty_map hA5 6 rfl)⟩,
                          Nat.le_of_ble_eq_true rfl, by simpa only [fcost_add_bulk, Nat.zero_add, Nat.add_zero] using Nat.min_le_right hd.2.2.2.length ct.length,
                          rfl, Nat.le_of_ble_eq_true rfl⟩
                    | true =>
                        have heq : (u, s, o, ct) = hd := Prod.ext (Nat.eq_of_beq_eq_true hu).symm
                          (Prod.ext (UInt32.toNat_inj.mp (Nat.eq_of_beq_eq_true hs)).symm
                            (Prod.ext (UInt32.toNat_inj.mp (Nat.eq_of_beq_eq_true ho)).symm (beq_iff_eq.mp hct).symm))
                        refine pure_if_true_ex hA4 rfl hct ?_; refine evalFStmt_block_regs_ex hA4 rfl ?_; intro _ hA5
                        exact ⟨Or.inl ⟨heq, hA5.get 0 rfl, hA5.get 6 rfl⟩,
                          Nat.le_of_ble_eq_true rfl, by simpa only [fcost_add_bulk, Nat.zero_add, Nat.add_zero] using Nat.min_le_right hd.2.2.2.length ct.length,
                          rfl, Nat.le_of_ble_eq_true rfl⟩
      rcases hStep with ⟨e1, c1, hB, hRes, hs1, hb1, hq1, hh1⟩
      rcases hRes with ⟨hEq, he0, he6⟩ | ⟨hNe, hA1⟩
      · exact ⟨e1, _, evalFStmt_whileTrue_pure_step (hA.get 6 rfl) hB
            (FunVM.Syntax.evalFStmt_whileTrue_false (oracleSem := oracleSem) (p := p) fuel _ _ e1 he6),
          by simp [hEq, he0], cost_earlyB hs1 hb1 hq1 hh1 rfl rfl⟩
      · rcases eval_hasSeenKyber_loop u s o ct tl fuel e1 (Nat.le_of_succ_le_succ hFuel) hA1 with
          ⟨e2, c2, hRest, hR, hs2, hb2, hq2, hh2⟩
        exact ⟨e2, _, evalFStmt_whileTrue_pure_step (hA.get 6 rfl) hB hRest,
          by simp [hNe, hR], cost_recB hs1 hb1 hq1 hh1 hs2 hb2 hq2 hh2 rfl rfl⟩

theorem eval_hasSeenKyberFn {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W} {p : FProg}
    (ks : List (Nat × UInt32 × UInt32 × Bytes)) (u : Nat) (s o : UInt32) (ct : Bytes)
    {fuel : Nat} (hFuel : ks.length ≤ fuel) :
    ∃ e' c,
      evalFStmt oracleSem p fuel hasSeenKyberFn.body
        (mkCalleeEnv [.list (ks.map seenKyberToFVal), .nat u, .nat s.toNat, .nat o.toNat, .bytes ct]) =
        pure (some (e', c)) ∧
      e' 0 = .bool (decide ((u, s, o, ct) ∈ ks)) ∧
      c.steps ≤ 22 * ks.length + 10 ∧ c.bulk ≤ ks.length * ct.length ∧ c.q = 0 ∧
      c.heap ≤ 24 * ks.length + 12 := by
  refine evalFStmt_peel_regs_ex (n := 4) (s := hasSeenKyberFn.body) (envAgrees_mkCalleeEnv _) rfl ?_
  intro e0 hA0
  rcases eval_hasSeenKyber_loop (oracleSem := oracleSem) (p := p) u s o ct ks fuel e0 hFuel
    (mkA7 (hA0.get 0 rfl) (hA0.get 1 rfl) (hA0.get 2 rfl) (hA0.get 3 rfl) (hA0.get 4 rfl) (hA0.get 5 rfl) (get_not_isEmpty_map hA0 6 rfl)) with
    ⟨e', c1, hLoop, hR, hs1, hb1, hq1, hh1⟩
  exact ⟨e', c1, hLoop, hR, cost_preB (Nat.le_refl 4) rfl rfl (Nat.le_refl 6) hs1 hb1 hq1 hh1 rfl rfl⟩

private def hasBytesBody : FStmt :=
  FunVM.Lib.Crypto.seqList [
    .head 4 2, .tail 2 2, .bytesEq 5 4 1,
    .ifTrue 5 (FunVM.Lib.Crypto.seqList [.constBool 0 true, .constBool 3 false])
      (FunVM.Lib.Crypto.seqList [.isNil 3 2, .boolNot 3 3]) ]

private theorem eval_hasBytes_loop {ι : Type} {W : OracleSpec ι}
    {oracleSem : OracleHandler W} {p : FProg} (x : Bytes) :
    ∀ (bs : List Bytes) (fuel : Nat) (env : FEnv),
      bs.length ≤ fuel →
      EnvAgrees env [(0, .bool false), (1, .bytes x), (2, .list (bs.map .bytes)), (3, .bool (!bs.isEmpty))] →
      ∃ e' c, evalFStmt oracleSem p fuel (.whileTrue 3 hasBytesBody) env = pure (some (e', c)) ∧
        e' 0 = .bool (decide (x ∈ bs)) ∧
        c.steps ≤ 10 * bs.length + 1 ∧ c.bulk ≤ bs.length * x.length ∧ c.q = 0 ∧ c.heap ≤ 12 * bs.length
  | [], fuel, env, _, hA =>
      pure_while_stop_ex hA rfl ⟨by simpa using hA.get 0 rfl, Nat.le_refl _, Nat.zero_le _, rfl, Nat.le_refl _⟩
  | hd :: tl, fuel + 1, env, hFuel, hA => by
      rcases runPrefix_sound (n := 3) (s := hasBytesBody) (c0 := {}) hA rfl with ⟨e1, hPre, hA1⟩
      cases hEq : (hd == x) with
      | true =>
          rcases runBlock_sound hA1 (s := FunVM.Lib.Crypto.seqList [.constBool 0 true, .constBool 3 false]) rfl with ⟨e2, hB, hA2⟩
          exact ⟨e2, _, evalFStmt_whileTrue_pure_step (hA.get 3 rfl)
              (evalFStmt_peel_pure hPre (evalFStmt_ifTrue_pure_true (hA1.get_bool 5 rfl hEq) (evalFStmt_of_evalPureBlock fuel hB)))
              (FunVM.Syntax.evalFStmt_whileTrue_false (oracleSem := oracleSem) (p := p) fuel _ _ e2 (hA2.get 3 rfl)),
            by simp [(beq_iff_eq.mp hEq).symm, hA2.get 0 rfl],
            cost_earlyB (s1 := 6) (h1 := 6) (Nat.le_of_ble_eq_true rfl)
              (by simpa only [fcost_add_bulk, Nat.zero_add, Nat.add_zero] using Nat.min_le_right hd.length x.length)
              rfl (Nat.le_of_ble_eq_true rfl) rfl rfl⟩
      | false =>
          have hne : x ≠ hd := fun h => by rw [← h, beq_self_eq_true] at hEq; cases hEq
          rcases runBlock_sound hA1 (s := FunVM.Lib.Crypto.seqList [.isNil 3 2, .boolNot 3 3]) rfl with ⟨e2, hB, hA2⟩
          rcases eval_hasBytes_loop x tl fuel e2 (Nat.le_of_succ_le_succ hFuel)
            (mkA4 (hA2.get 0 rfl) (hA2.get 1 rfl) (hA2.get 2 rfl) (get_not_isEmpty_map hA2 3 rfl)) with
            ⟨e3, c2, hRest, hR, hs2, hb2, hq2, hh2⟩
          exact ⟨e3, _, evalFStmt_whileTrue_pure_step (hA.get 3 rfl)
              (evalFStmt_peel_pure hPre (evalFStmt_ifTrue_pure_false (hA1.get_bool 5 rfl hEq) (evalFStmt_of_evalPureBlock fuel hB))) hRest,
            by simp [hne, hR],
            cost_recB (s1 := 6) (h1 := 6) (Nat.le_of_ble_eq_true rfl)
              (by simpa only [fcost_add_bulk, Nat.zero_add, Nat.add_zero] using Nat.min_le_right hd.length x.length)
              rfl (Nat.le_of_ble_eq_true rfl) hs2 hb2 hq2 hh2 rfl rfl⟩

theorem eval_hasBytesFn {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W} {p : FProg}
    (bs : List Bytes) (x : Bytes) {fuel : Nat} (hFuel : bs.length ≤ fuel) :
    ∃ e' c,
      evalFStmt oracleSem p fuel hasBytesFn.body (mkCalleeEnv [.list (bs.map .bytes), .bytes x]) =
        pure (some (e', c)) ∧
      e' 0 = .bool (decide (x ∈ bs)) ∧
      c.steps ≤ 10 * bs.length + 10 ∧ c.bulk ≤ bs.length * x.length ∧ c.q = 0 ∧
      c.heap ≤ 12 * bs.length + 12 := by
  refine evalFStmt_peel_regs_ex (n := 4) (s := hasBytesFn.body) (envAgrees_mkCalleeEnv _) rfl ?_
  intro e0 hA0
  rcases eval_hasBytes_loop (oracleSem := oracleSem) (p := p) x bs fuel e0 hFuel
    (mkA4 (hA0.get 0 rfl) (hA0.get 1 rfl) (hA0.get 2 rfl) (get_not_isEmpty_map hA0 3 rfl)) with
    ⟨e', c1, hLoop, hR, hs1, hb1, hq1, hh1⟩
  exact ⟨e', c1, hLoop, hR, cost_preB (Nat.le_refl 4) rfl rfl (Nat.le_refl 6) hs1 hb1 hq1 hh1 rfl rfl⟩

private def findSessBody : FStmt :=
  FunVM.Lib.Crypto.seqList [
    .head 4 2, .tail 2 2, .getField 5 4 0, .call 6 idSidEq [5, 1],
    .ifTrue 6 (FunVM.Lib.Crypto.seqList [.mkTag 0 1 4, .constBool 3 false])
      (FunVM.Lib.Crypto.seqList [.isNil 3 2, .boolNot 3 3]) ]

private theorem eval_findSessBySid_loop {ι : Type} {W : OracleSpec ι}
    {oracleSem : OracleHandler W} {p : FProg} {S : Setup} {α : Type}
    (hSid : p[idSidEq]? = some sidEqFn) (sidOf : α → SessionId S) (enc : α → FVal)
    (hEnc : ∀ x, ∃ fs, enc x = .tuple (sessionIdToFVal (sidOf x) :: fs)) (target : SessionId S) :
    ∀ (xs : List α) (fuel : Nat) (env : FEnv),
      xs.length + 1 ≤ fuel →
      EnvAgrees env [(0, .tagged 0 .unit), (1, sessionIdToFVal target),
        (2, .list (xs.map enc)), (3, .bool (!xs.isEmpty))] →
      ∃ e' c, evalFStmt oracleSem p fuel (.whileTrue 3 findSessBody) env = pure (some (e', c)) ∧
        e' 0 = optToFVal enc (xs.find? fun x => sidOf x == target) ∧
        c.steps ≤ 40 * xs.length + 1 ∧ c.bulk = 0 ∧ c.q = 0 ∧ c.heap ≤ 32 * xs.length
  | [], fuel, env, _, hA =>
      pure_while_stop_ex hA rfl ⟨by simpa [optToFVal] using hA.get 0 rfl, Nat.le_refl _, rfl, rfl, Nat.le_refl _⟩
  | hd :: tl, fuel + 1, env, hFuel, hA => by
      rcases hEnc hd with ⟨fs, hEncHd⟩
      rcases fuel_succ_of_add_le (Nat.le_of_succ_le_succ hFuel) with ⟨fuel0, rfl, hFuel0⟩
      rcases runPrefix_sound (n := 2) (s := findSessBody) (c0 := {}) hA rfl with ⟨eP, hP1, hAP⟩
      have hAP' := hAP.rebind 4 (.tuple (sessionIdToFVal (sidOf hd) :: fs)) (hEncHd ▸ hAP.get 4 rfl)
      rcases runPrefix_sound (n := 1) (s := FunVM.Lib.Crypto.seqList [
          .getField 5 4 0, .call 6 idSidEq [5, 1],
          .ifTrue 6 (FunVM.Lib.Crypto.seqList [.mkTag 0 1 4, .constBool 3 false])
            (FunVM.Lib.Crypto.seqList [.isNil 3 2, .boolNot 3 3])]) (c0 := {}) hAP' rfl with ⟨ePre, hP2, hAPre⟩
      rcases eval_sidEqFn (oracleSem := oracleSem) (p := p) (sidOf hd) target fuel0 with
        ⟨eSid, cSid, hSidEval, hSid0, hsSid, hbSid, hqSid, hhSid⟩
      have hCall := evalFStmt_call_pure (dst := 6) (args := [5, 1]) (env := ePre) hSid rfl
        (by simp only [List.map_cons, List.map_nil, hAPre.get 5 rfl, hAPre.get 1 rfl]; exact hSidEval)
      rw [hSid0] at hCall
      have hAC := hAPre.update 6 (.bool (decide (sidOf hd = target)))
      by_cases hEq : sidOf hd = target
      · rcases runBlock_sound hAC (s := FunVM.Lib.Crypto.seqList [.mkTag 0 1 4, .constBool 3 false]) rfl with ⟨e2, hB, hA2⟩
        exact ⟨e2, _, evalFStmt_whileTrue_pure_step (hA.get 3 rfl)
            (evalFStmt_peel_pure hP1 (evalFStmt_peel_pure hP2 (evalFStmt_seq_pure hCall
              (evalFStmt_ifTrue_pure_true (hAC.get_bool 6 rfl (decide_eq_true hEq)) (evalFStmt_of_evalPureBlock (fuel0 + 1) hB)))))
            (FunVM.Syntax.evalFStmt_whileTrue_false (oracleSem := oracleSem) (p := p) (fuel0 + 1) _ _ e2 (hA2.get 3 rfl)),
          by rw [hA2.get 0 rfl, ← hEncHd]; simp [hEq, optToFVal],
          cost_early0 (s1 := 34) (h1 := 25)
            (by simpa only [fcost_add_steps, List.length_cons, List.length_nil] using Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left hsSid 4) 3) 1) 2)
            (by simp [fcost_add_bulk, hbSid]) (by simp [fcost_add_q, hqSid])
            (by simpa only [fcost_add_heap, Nat.zero_add] using Nat.add_le_add_right hhSid 5) rfl rfl⟩
      · rcases runBlock_sound hAC (s := FunVM.Lib.Crypto.seqList [.isNil 3 2, .boolNot 3 3]) rfl with ⟨e2, hB, hA2⟩
        rcases eval_findSessBySid_loop hSid sidOf enc hEnc target tl (fuel0 + 1) e2 (Nat.succ_le_succ hFuel0)
          (mkA4 (hA2.get 0 rfl) (hA2.get 1 rfl) (hA2.get 2 rfl) (get_not_isEmpty_map hA2 3 rfl)) with
          ⟨e3, c2, hRest, hR, hs2, hb2, hq2, hh2⟩
        exact ⟨e3, _, evalFStmt_whileTrue_pure_step (hA.get 3 rfl)
            (evalFStmt_peel_pure hP1 (evalFStmt_peel_pure hP2 (evalFStmt_seq_pure hCall
              (evalFStmt_ifTrue_pure_false (hAC.get_bool 6 rfl (decide_eq_false hEq)) (evalFStmt_of_evalPureBlock (fuel0 + 1) hB))))) hRest,
          by simp [hEq, hR],
          cost_rec0 (s1 := 34) (h1 := 24)
            (by simpa only [fcost_add_steps, List.length_cons, List.length_nil] using Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left hsSid 4) 3) 1) 2)
            (by simp [fcost_add_bulk, hbSid]) (by simp [fcost_add_q, hqSid])
            (by simpa only [fcost_add_heap, Nat.zero_add] using Nat.add_le_add_right hhSid 4) hs2 hb2 hq2 hh2 rfl rfl⟩

theorem eval_findSessBySidFn_gen {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {S : Setup} {α : Type}
    (hSid : p[idSidEq]? = some sidEqFn) (sidOf : α → SessionId S) (enc : α → FVal)
    (hEnc : ∀ x, ∃ fs, enc x = .tuple (sessionIdToFVal (sidOf x) :: fs))
    (xs : List α) (target : SessionId S) {fuel : Nat} (hFuel : xs.length + 1 ≤ fuel) :
    ∃ e' c,
      evalFStmt oracleSem p fuel findSessBySidFn.body
        (mkCalleeEnv [.list (xs.map enc), sessionIdToFVal target]) = pure (some (e', c)) ∧
      e' 0 = optToFVal enc (xs.find? fun x => sidOf x == target) ∧
      c.steps ≤ 40 * xs.length + 10 ∧ c.bulk = 0 ∧ c.q = 0 ∧ c.heap ≤ 32 * xs.length + 12 := by
  refine evalFStmt_peel_regs_ex (n := 5) (s := findSessBySidFn.body) (envAgrees_mkCalleeEnv _) rfl ?_
  intro e0 hA0
  rcases eval_findSessBySid_loop (oracleSem := oracleSem) hSid sidOf enc hEnc target xs fuel e0 hFuel
    (mkA4 (hA0.get 0 rfl) (hA0.get 1 rfl) (hA0.get 2 rfl) (get_not_isEmpty_map hA0 3 rfl)) with
    ⟨e', c1, hLoop, hR, hs1, hb1, hq1, hh1⟩
  exact ⟨e', c1, hLoop, hR, cost_pre0 (Nat.le_refl 5) rfl rfl (Nat.le_refl 8) hs1 hb1 hq1 hh1 rfl rfl⟩

theorem eval_findInitSessFn {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W} {p : FProg}
    {S : Setup} (hSid : p[idSidEq]? = some sidEqFn)
    (xs : List (KeyIndInitiatorEntry S)) (target : SessionId S) {fuel : Nat}
    (hFuel : xs.length + 1 ≤ fuel) :
    ∃ e' c,
      evalFStmt oracleSem p fuel findSessBySidFn.body
        (mkCalleeEnv [.list (xs.map initSessToFVal), sessionIdToFVal target]) = pure (some (e', c)) ∧
      e' 0 = optToFVal initSessToFVal (xs.find? fun s => s.sid == target) ∧
      c.steps ≤ 40 * xs.length + 10 ∧ c.bulk = 0 ∧ c.q = 0 ∧ c.heap ≤ 32 * xs.length + 12 :=
  eval_findSessBySidFn_gen hSid (·.sid) initSessToFVal (fun _ => ⟨_, rfl⟩) xs target hFuel

theorem eval_findRespSessFn {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W} {p : FProg}
    {S : Setup} (hSid : p[idSidEq]? = some sidEqFn)
    (xs : List (KeyIndRespEntry S)) (target : SessionId S) {fuel : Nat}
    (hFuel : xs.length + 1 ≤ fuel) :
    ∃ e' c,
      evalFStmt oracleSem p fuel findSessBySidFn.body
        (mkCalleeEnv [.list (xs.map respSessToFVal), sessionIdToFVal target]) = pure (some (e', c)) ∧
      e' 0 = optToFVal respSessToFVal (xs.find? fun r => r.sid == target) ∧
      c.steps ≤ 40 * xs.length + 10 ∧ c.bulk = 0 ∧ c.q = 0 ∧ c.heap ≤ 32 * xs.length + 12 :=
  eval_findSessBySidFn_gen hSid (·.sid) respSessToFVal (fun _ => ⟨_, rfl⟩) xs target hFuel

/-! ## 4. Pure List-Update Helpers (`49..51`) -/

private def mapCorruptBody : FStmt :=
  FunVM.Lib.Crypto.seqList [
    .head 5 2, .tail 2 2, .getField 6 5 0, .natOp 7 .eq 6 1,
    .ifTrue 7 (FunVM.Lib.Crypto.seqList [.constBool 8 true, .setField 5 5 3 8]) .skip,
    .mkCons 3 5 3, .isNil 4 2, .boolNot 4 4 ]

private theorem eval_mapCorruptPrin_loop {ι : Type} {W : OracleSpec ι}
    {oracleSem : OracleHandler W} {p : FProg} (u : Nat) :
    ∀ (ps : List (Nat × PrincipalEntry)) (acc : List FVal) (fuel : Nat) (env : FEnv),
      ps.length ≤ fuel →
      EnvAgrees env [(1, .nat u), (2, .list (ps.map fun e => prinEntryToFVal e.1 e.2)),
        (3, .list acc), (4, .bool (!ps.isEmpty))] →
      ∃ e' c, evalFStmt oracleSem p fuel (.whileTrue 4 mapCorruptBody) env = pure (some (e', c)) ∧
        e' 3 = .list ((ps.map fun e =>
          if e.1 == u then prinEntryToFVal e.1 { e.2 with corrupted := true }
          else prinEntryToFVal e.1 e.2).reverseAux acc) ∧
        c.steps ≤ 14 * ps.length + 1 ∧ c.bulk ≤ 4 * ps.length ∧ c.q = 0 ∧ c.heap ≤ 18 * ps.length
  | [], acc, fuel, env, _, hA =>
      pure_while_stop_ex hA rfl ⟨hA.get 3 rfl, Nat.le_refl _, Nat.le_refl _, rfl, Nat.le_refl _⟩
  | hd :: tl, acc, fuel + 1, env, hFuel, hA => by
      set hdNew := if hd.1 == u then prinEntryToFVal hd.1 { hd.2 with corrupted := true }
        else prinEntryToFVal hd.1 hd.2
      rcases runPrefix_sound (n := 4) (s := mapCorruptBody) (c0 := {}) hA rfl with ⟨e1, hPre, hA1⟩
      have hIf : ∃ e2 c2, evalFStmt oracleSem p fuel
          (.ifTrue 7 (FunVM.Lib.Crypto.seqList [.constBool 8 true, .setField 5 5 3 8]) .skip) e1 = pure (some (e2, c2)) ∧
          EnvAgrees e2 [(1, .nat u), (2, .list (tl.map fun e => prinEntryToFVal e.1 e.2)), (3, .list acc), (5, hdNew)] ∧
          c2.steps ≤ 3 ∧ c2.bulk ≤ 4 ∧ c2.q = 0 ∧ c2.heap ≤ 8 := by
        cases hEq : (hd.1 == u) with
        | true =>
            refine pure_if_true_ex hA1 rfl hEq ?_; refine evalFStmt_block_regs_ex hA1 rfl ?_; intro _ hA2
            exact ⟨mkA4 (hA2.get 1 rfl) (hA2.get 2 rfl) (hA2.get 3 rfl)
                (by rw [hA2.get 5 rfl]; simp [hdNew, hEq, prinEntryToFVal]),
              Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl, rfl, Nat.le_of_ble_eq_true rfl⟩
        | false =>
            refine pure_if_false_ex hA1 rfl hEq ?_; refine evalFStmt_block_regs_ex hA1 rfl ?_; intro _ hA2
            exact ⟨mkA4 (hA2.get 1 rfl) (hA2.get 2 rfl) (hA2.get 3 rfl)
                (by rw [hA2.get 5 rfl]; simp [hdNew, hEq]),
              Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl, rfl, Nat.le_of_ble_eq_true rfl⟩
      rcases hIf with ⟨e2, c2, hIfE, hA2, hsI, hbI, hqI, hhI⟩
      rcases runBlock_sound hA2 (s := FunVM.Lib.Crypto.seqList [.mkCons 3 5 3, .isNil 4 2, .boolNot 4 4]) rfl with ⟨e3, hTail, hA3⟩
      rcases eval_mapCorruptPrin_loop u tl (hdNew :: acc) fuel e3 (Nat.le_of_succ_le_succ hFuel)
        (mkA4 (hA3.get 1 rfl) (hA3.get 2 rfl) (hA3.get 3 rfl) (get_not_isEmpty_map hA3 4 rfl)) with
        ⟨e4, c4, hRest, hR, hs2, hb2, hq2, hh2⟩
      exact ⟨e4, _, evalFStmt_whileTrue_pure_step (hA.get 4 rfl)
          (evalFStmt_peel_pure hPre (evalFStmt_seq_pure hIfE (evalFStmt_of_evalPureBlock fuel hTail))) hRest, hR,
        cost_recLinB (s1 := 10) (b1 := 4) (h1 := 17)
          (by simpa only [fcost_add_steps] using Nat.add_le_add_left (Nat.add_le_add_right hsI 3) 4)
          (by simpa only [fcost_add_bulk, Nat.zero_add, Nat.add_zero] using hbI)
          (by simp [fcost_add_q, hqI])
          (by simpa only [fcost_add_heap] using Nat.add_le_add_left (Nat.add_le_add_right hhI 7) 2)
          hs2 hb2 hq2 hh2 rfl rfl rfl⟩

theorem eval_mapCorruptPrinFn {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} (hRev : p[idRevList]? = some revListFn)
    (ps : List (Nat × PrincipalEntry)) (u : Nat) {fuel : Nat} (hFuel : ps.length + 1 ≤ fuel) :
    ∃ e' c,
      evalFStmt oracleSem p fuel mapCorruptPrinFn.body
        (mkCalleeEnv [.list (ps.map fun e => prinEntryToFVal e.1 e.2), .nat u]) =
        pure (some (e', c)) ∧
      e' 0 = .list ((ps.map fun e =>
        if e.1 == u then (e.1, { e.2 with corrupted := true }) else e).map
        fun e => prinEntryToFVal e.1 e.2) ∧
      c.steps ≤ 24 * ps.length + 20 ∧ c.bulk ≤ 4 * ps.length ∧ c.q = 0 ∧
      c.heap ≤ 28 * ps.length + 16 := by
  rcases fuel_succ_of_add_le hFuel with ⟨fuel0, rfl, hFuel0⟩
  refine evalFStmt_peel_regs_ex (n := 4) (s := mapCorruptPrinFn.body) (envAgrees_mkCalleeEnv _) rfl ?_
  intro e0 hA0
  set mapped := ps.map fun e =>
    if e.1 == u then prinEntryToFVal e.1 { e.2 with corrupted := true }
    else prinEntryToFVal e.1 e.2
  have hMLen : mapped.reverse.length = ps.length := by simp [mapped]
  rcases eval_mapCorruptPrin_loop (oracleSem := oracleSem) (p := p) u ps [] (fuel0 + 1) e0
    (Nat.le_trans hFuel0 (Nat.le_succ _))
    (mkA4 (hA0.get 1 rfl) (hA0.get 2 rfl) (hA0.get 3 rfl) (get_not_isEmpty_map hA0 4 rfl)) with
    ⟨e1, c1, hLoop, hr3, hs1, hb1, hq1, hh1⟩
  rcases eval_revListFn (oracleSem := oracleSem) (p := p) mapped.reverse (fuel := fuel0)
    (hMLen ▸ hFuel0) with ⟨e2, c2, hRevEval, hRev0, hs2, hb2, hq2, hh2⟩
  rw [hMLen] at hs2 hh2
  have hHe3 : e1 3 = .list mapped.reverse := by simpa [mapped, reverseAux_nil] using hr3
  have hCall := evalFStmt_call_pure (dst := 0) (args := [3]) (env := e1) hRev rfl (by simp [hHe3]; exact hRevEval)
  have hMappedEq : mapped = (ps.map fun e =>
      if e.1 == u then (e.1, { e.2 with corrupted := true }) else e).map
      fun e => prinEntryToFVal e.1 e.2 := by
    simp only [mapped, List.map_map, Function.comp_def]; congr 1; funext e; split_ifs <;> rfl
  exact ⟨_, _, evalFStmt_seq_pure hLoop hCall, by simp [hRev0, hMappedEq],
    cost_mapRev (Nat.le_refl 4) rfl rfl (Nat.le_refl 4) hs1 hb1 hq1 hh1 hs2 hb2 hq2 hh2 rfl rfl rfl rfl⟩

private def mapConsumeBody : FStmt :=
  FunVM.Lib.Crypto.seqList [
    .head 7 4, .tail 4 4, .getField 8 7 0, .natOp 9 .eq 8 1,
    .ifTrue 9 (FunVM.Lib.Crypto.seqList [.getField 8 7 1, .natOp 9 .eq 8 2,
      .ifTrue 9 (FunVM.Lib.Crypto.seqList [.getField 8 7 2, .natOp 9 .eq 8 3,
        .ifTrue 9 (FunVM.Lib.Crypto.seqList [.constBool 8 true, .setField 7 7 5 8]) .skip]) .skip]) .skip,
    .mkCons 5 7 5, .isNil 6 4, .boolNot 6 6 ]

private theorem eval_mapConsumeOpk_loop {ι : Type} {W : OracleSpec ι}
    {oracleSem : OracleHandler W} {p : FProg} (u j o : Nat) :
    ∀ (opks : List ((Nat × Nat × Nat) × OpkEntry)) (acc : List FVal) (fuel : Nat) (env : FEnv),
      opks.length ≤ fuel →
      EnvAgrees env [(1, .nat u), (2, .nat j), (3, .nat o),
        (4, .list (opks.map fun e => opkEntryToFVal e.1 e.2)), (5, .list acc), (6, .bool (!opks.isEmpty))] →
      ∃ e' c, evalFStmt oracleSem p fuel (.whileTrue 6 mapConsumeBody) env = pure (some (e', c)) ∧
        e' 5 = .list ((opks.map fun e =>
          if e.1 == (u, j, o) then opkEntryToFVal e.1 { e.2 with consumed := true }
          else opkEntryToFVal e.1 e.2).reverseAux acc) ∧
        c.steps ≤ 22 * opks.length + 1 ∧ c.bulk ≤ 6 * opks.length ∧ c.q = 0 ∧ c.heap ≤ 26 * opks.length
  | [], acc, fuel, env, _, hA =>
      pure_while_stop_ex hA rfl ⟨hA.get 5 rfl, Nat.le_refl _, Nat.le_refl _, rfl, Nat.le_refl _⟩
  | hd :: tl, acc, fuel + 1, env, hFuel, hA => by
      set hdNew := if hd.1 == (u, j, o) then opkEntryToFVal hd.1 { hd.2 with consumed := true }
        else opkEntryToFVal hd.1 hd.2
      rcases runPrefix_sound (n := 4) (s := mapConsumeBody) (c0 := {}) hA rfl with ⟨e1, hPre, hA1⟩
      have hIf : ∃ e2 c2, evalFStmt oracleSem p fuel
          (.ifTrue 9 (FunVM.Lib.Crypto.seqList [.getField 8 7 1, .natOp 9 .eq 8 2,
            .ifTrue 9 (FunVM.Lib.Crypto.seqList [.getField 8 7 2, .natOp 9 .eq 8 3,
              .ifTrue 9 (FunVM.Lib.Crypto.seqList [.constBool 8 true, .setField 7 7 5 8]) .skip]) .skip]) .skip) e1 =
          pure (some (e2, c2)) ∧
          EnvAgrees e2 [(1, .nat u), (2, .nat j), (3, .nat o),
            (4, .list (tl.map fun e => opkEntryToFVal e.1 e.2)), (5, .list acc), (7, hdNew)] ∧
          c2.steps ≤ 11 ∧ c2.bulk ≤ 6 ∧ c2.q = 0 ∧ c2.heap ≤ 16 := by
        cases hu : (hd.1.1 == u) with
        | false =>
            have hm : (hd.1 == (u, j, o)) = false := by change (hd.1.1 == u && (hd.1.2.1 == j && hd.1.2.2 == o)) = false; simp [hu]
            refine pure_if_false_ex hA1 rfl hu ?_; refine evalFStmt_block_regs_ex hA1 rfl ?_; intro _ hA2
            exact ⟨mkA6 (hA2.get 1 rfl) (hA2.get 2 rfl) (hA2.get 3 rfl) (hA2.get 4 rfl) (hA2.get 5 rfl)
                (by rw [hA2.get 7 rfl]; simp [hdNew, hm]), Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl, rfl, Nat.le_of_ble_eq_true rfl⟩
        | true =>
            refine pure_if_true_ex hA1 rfl hu ?_; refine evalFStmt_peel_regs_ex (n := 2) hA1 rfl ?_; intro _ hA2
            cases hj : (hd.1.2.1 == j) with
            | false =>
                have hm : (hd.1 == (u, j, o)) = false := by change (hd.1.1 == u && (hd.1.2.1 == j && hd.1.2.2 == o)) = false; simp [hj]
                refine pure_if_false_ex hA2 rfl hj ?_; refine evalFStmt_block_regs_ex hA2 rfl ?_; intro _ hA3
                exact ⟨mkA6 (hA3.get 1 rfl) (hA3.get 2 rfl) (hA3.get 3 rfl) (hA3.get 4 rfl) (hA3.get 5 rfl)
                    (by rw [hA3.get 7 rfl]; simp [hdNew, hm]), Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl, rfl, Nat.le_of_ble_eq_true rfl⟩
            | true =>
                refine pure_if_true_ex hA2 rfl hj ?_; refine evalFStmt_peel_regs_ex (n := 2) hA2 rfl ?_; intro _ hA3
                cases ho : (hd.1.2.2 == o) with
                | false =>
                    have hm : (hd.1 == (u, j, o)) = false := by change (hd.1.1 == u && (hd.1.2.1 == j && hd.1.2.2 == o)) = false; simp [ho]
                    refine pure_if_false_ex hA3 rfl ho ?_; refine evalFStmt_block_regs_ex hA3 rfl ?_; intro _ hA4
                    exact ⟨mkA6 (hA4.get 1 rfl) (hA4.get 2 rfl) (hA4.get 3 rfl) (hA4.get 4 rfl) (hA4.get 5 rfl)
                        (by rw [hA4.get 7 rfl]; simp [hdNew, hm]), Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl, rfl, Nat.le_of_ble_eq_true rfl⟩
                | true =>
                    have hm : (hd.1 == (u, j, o)) = true := by change (hd.1.1 == u && (hd.1.2.1 == j && hd.1.2.2 == o)) = true; simp [hu, hj, ho]
                    refine pure_if_true_ex hA3 rfl ho ?_; refine evalFStmt_block_regs_ex hA3 rfl ?_; intro _ hA4
                    exact ⟨mkA6 (hA4.get 1 rfl) (hA4.get 2 rfl) (hA4.get 3 rfl) (hA4.get 4 rfl) (hA4.get 5 rfl)
                        (by rw [hA4.get 7 rfl]; simp [hdNew, hm, opkEntryToFVal]),
                      Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl, rfl, Nat.le_of_ble_eq_true rfl⟩
      rcases hIf with ⟨e2, c2, hIfE, hA2, hsI, hbI, hqI, hhI⟩
      rcases runBlock_sound hA2 (s := FunVM.Lib.Crypto.seqList [.mkCons 5 7 5, .isNil 6 4, .boolNot 6 6]) rfl with ⟨e3, hTail, hA3⟩
      rcases eval_mapConsumeOpk_loop u j o tl (hdNew :: acc) fuel e3 (Nat.le_of_succ_le_succ hFuel)
        (mkA6 (hA3.get 1 rfl) (hA3.get 2 rfl) (hA3.get 3 rfl) (hA3.get 4 rfl) (hA3.get 5 rfl) (get_not_isEmpty_map hA3 6 rfl)) with
        ⟨e4, c4, hRest, hR, hs2, hb2, hq2, hh2⟩
      exact ⟨e4, _, evalFStmt_whileTrue_pure_step (hA.get 6 rfl)
          (evalFStmt_peel_pure hPre (evalFStmt_seq_pure hIfE (evalFStmt_of_evalPureBlock fuel hTail))) hRest, hR,
        cost_recLinB (s1 := 18) (b1 := 6) (h1 := 25)
          (by simpa only [fcost_add_steps] using Nat.add_le_add_left (Nat.add_le_add_right hsI 3) 4)
          (by simpa only [fcost_add_bulk, Nat.zero_add, Nat.add_zero] using hbI)
          (by simp [fcost_add_q, hqI])
          (by simpa only [fcost_add_heap] using Nat.add_le_add_left (Nat.add_le_add_right hhI 7) 2)
          hs2 hb2 hq2 hh2 rfl rfl rfl⟩

theorem eval_mapConsumeOpkFn {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} (hRev : p[idRevList]? = some revListFn)
    (opks : List ((Nat × Nat × Nat) × OpkEntry)) (u j o : Nat) {fuel : Nat}
    (hFuel : opks.length + 1 ≤ fuel) :
    ∃ e' c,
      evalFStmt oracleSem p fuel mapConsumeOpkFn.body
        (mkCalleeEnv [.list (opks.map fun e => opkEntryToFVal e.1 e.2), .nat u, .nat j, .nat o]) =
        pure (some (e', c)) ∧
      e' 0 = .list ((opks.map fun e =>
        if e.1 == (u, j, o) then (e.1, { e.2 with consumed := true }) else e).map
        fun e => opkEntryToFVal e.1 e.2) ∧
      c.steps ≤ 32 * opks.length + 20 ∧ c.bulk ≤ 6 * opks.length ∧ c.q = 0 ∧
      c.heap ≤ 36 * opks.length + 16 := by
  rcases fuel_succ_of_add_le hFuel with ⟨fuel0, rfl, hFuel0⟩
  refine evalFStmt_peel_regs_ex (n := 4) (s := mapConsumeOpkFn.body) (envAgrees_mkCalleeEnv _) rfl ?_
  intro e0 hA0
  set mapped := opks.map fun e =>
    if e.1 == (u, j, o) then opkEntryToFVal e.1 { e.2 with consumed := true }
    else opkEntryToFVal e.1 e.2
  have hMLen : mapped.reverse.length = opks.length := by simp [mapped]
  rcases eval_mapConsumeOpk_loop (oracleSem := oracleSem) (p := p) u j o opks [] (fuel0 + 1) e0
    (Nat.le_trans hFuel0 (Nat.le_succ _))
    (mkA6 (hA0.get 1 rfl) (hA0.get 2 rfl) (hA0.get 3 rfl) (hA0.get 4 rfl) (hA0.get 5 rfl) (get_not_isEmpty_map hA0 6 rfl)) with
    ⟨e1, c1, hLoop, hr5, hs1, hb1, hq1, hh1⟩
  rcases eval_revListFn (oracleSem := oracleSem) (p := p) mapped.reverse (fuel := fuel0)
    (hMLen ▸ hFuel0) with ⟨e2, c2, hRevEval, hRev0, hs2, hb2, hq2, hh2⟩
  rw [hMLen] at hs2 hh2
  have hHe5 : e1 5 = .list mapped.reverse := by simpa [mapped, reverseAux_nil] using hr5
  have hCall := evalFStmt_call_pure (dst := 0) (args := [5]) (env := e1) hRev rfl (by simp [hHe5]; exact hRevEval)
  have hMappedEq : mapped = (opks.map fun e =>
      if e.1 == (u, j, o) then (e.1, { e.2 with consumed := true }) else e).map
      fun e => opkEntryToFVal e.1 e.2 := by
    simp only [mapped, List.map_map, Function.comp_def]; congr 1; funext e; split_ifs <;> rfl
  exact ⟨_, _, evalFStmt_seq_pure hLoop hCall, by simp [hRev0, hMappedEq],
    cost_mapRev (Nat.le_refl 4) rfl rfl (Nat.le_refl 4) hs1 hb1 hq1 hh1 hs2 hb2 hq2 hh2 rfl rfl rfl rfl⟩

private def mapMarkBody : FStmt :=
  FunVM.Lib.Crypto.seqList [
    .head 6 3, .tail 3 3, .getField 7 6 0, .call 8 idSidEq [7, 1],
    .ifTrue 8 (FunVM.Lib.Crypto.seqList [.constBool 9 true,
      .ifTrue 2 (.setField 6 6 11 9) (.setField 6 6 12 9)]) .skip,
    .mkCons 4 6 4, .isNil 5 3, .boolNot 5 5 ]

private theorem eval_mapMarkSess_loop {ι : Type} {W : OracleSpec ι}
    {oracleSem : OracleHandler W} {p : FProg} {S : Setup} {α : Type}
    (hSid : p[idSidEq]? = some sidEqFn) (sidOf : α → SessionId S) (enc : α → FVal)
    (mark : Bool → α → α)
    (hEnc : ∀ x, ∃ vs : List FVal, vs.length = 13 ∧ enc x = .tuple vs ∧
      vs[0]? = some (sessionIdToFVal (sidOf x)) ∧
      .tuple (vs.set 11 (.bool true)) = enc (mark true x) ∧
      .tuple (vs.set 12 (.bool true)) = enc (mark false x))
    (target : SessionId S) (isTest : Bool) :
    ∀ (xs : List α) (acc : List FVal) (fuel : Nat) (env : FEnv),
      xs.length + 1 ≤ fuel →
      EnvAgrees env [(1, sessionIdToFVal target), (2, .bool isTest),
        (3, .list (xs.map enc)), (4, .list acc), (5, .bool (!xs.isEmpty))] →
      ∃ e' c, evalFStmt oracleSem p fuel (.whileTrue 5 mapMarkBody) env = pure (some (e', c)) ∧
        e' 4 = .list ((xs.map fun x => if sidOf x == target then enc (mark isTest x) else enc x).reverseAux acc) ∧
        c.steps ≤ 44 * xs.length + 1 ∧ c.bulk ≤ 13 * xs.length ∧ c.q = 0 ∧ c.heap ≤ 52 * xs.length
  | [], acc, fuel, env, _, hA =>
      pure_while_stop_ex hA rfl ⟨hA.get 4 rfl, Nat.le_refl _, Nat.le_refl _, rfl, Nat.le_refl _⟩
  | hd :: tl, acc, fuel + 1, env, hFuel, hA => by
      rcases hEnc hd with ⟨vs, hLen, hEncHd, hVs0, hSet11, hSet12⟩
      rcases fuel_succ_of_add_le (Nat.le_of_succ_le_succ hFuel) with ⟨fuel0, rfl, hFuel0⟩
      set hdNew := if sidOf hd == target then enc (mark isTest hd) else enc hd
      rcases runPrefix_sound (n := 2) (s := mapMarkBody) (c0 := {}) hA rfl with ⟨eP, hP1, hAP⟩
      have hAP' := hAP.rebind 6 (.tuple vs) (hEncHd ▸ hAP.get 6 rfl)
      have hGet7 : evalPureBlock (.getField 7 6 0) eP = some (Function.update eP 7 (sessionIdToFVal (sidOf hd)), { steps := 1 }) := by
        simp only [evalPureBlock, FunVM.Syntax.evalPureAtom, hAP'.get 6 rfl, hVs0, Option.map_some]
      set ePre := Function.update eP 7 (sessionIdToFVal (sidOf hd))
      have hAPre : EnvAgrees ePre (rmSet _ 7 (sessionIdToFVal (sidOf hd))) := hAP'.update 7 (sessionIdToFVal (sidOf hd))
      rcases eval_sidEqFn (oracleSem := oracleSem) (p := p) (sidOf hd) target fuel0 with
        ⟨eSid, cSid, hSidEval, hSid0, hsSid, hbSid, hqSid, hhSid⟩
      have hCall := evalFStmt_call_pure (dst := 8) (args := [7, 1]) (env := ePre) hSid rfl
        (by simp only [List.map_cons, List.map_nil, hAPre.get 7 rfl, hAPre.get 1 rfl]; exact hSidEval)
      rw [hSid0] at hCall
      set eCall := Function.update ePre 8 (.bool (decide (sidOf hd = target)))
      have hAC : EnvAgrees eCall (rmSet _ 8 (.bool (decide (sidOf hd = target)))) :=
        hAPre.update 8 (.bool (decide (sidOf hd = target)))
      have hIf : ∃ e2 c2, evalFStmt oracleSem p (fuel0 + 1)
          (.ifTrue 8 (FunVM.Lib.Crypto.seqList [.constBool 9 true,
            .ifTrue 2 (.setField 6 6 11 9) (.setField 6 6 12 9)]) .skip) eCall = pure (some (e2, c2)) ∧
          EnvAgrees e2 [(1, sessionIdToFVal target), (2, .bool isTest),
            (3, .list (tl.map enc)), (4, .list acc), (6, hdNew)] ∧
          c2.steps ≤ 4 ∧ c2.bulk ≤ 13 ∧ c2.q = 0 ∧ c2.heap ≤ 17 := by
        by_cases hEq : sidOf hd = target
        · refine pure_if_true_ex hAC rfl (decide_eq_true hEq) ?_
          refine evalFStmt_peel_regs_ex (n := 1) hAC rfl ?_; intro e9 hA9
          cases isTest with
          | true =>
              have hSet : FunVM.Syntax.evalPureAtom (.setField 6 6 11 9) e9 =
                  some (Function.update e9 6 hdNew, { steps := 1, bulk := 13, heap := 15 }) := by
                simp only [FunVM.Syntax.evalPureAtom, hA9.get 6 rfl, hA9.get 9 rfl, hLen,
                  show 11 < 13 by decide, ↓reduceIte, hSet11, hdNew, hEq, beq_self_eq_true]
              refine pure_if_true_ex hA9 rfl rfl ⟨_, _, evalFStmt_of_evalPureAtom _ hSet, ?_, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl, rfl, Nat.le_of_ble_eq_true rfl⟩
              have hU := hA9.update 6 hdNew
              exact mkA5 (hU.get 1 rfl) (hU.get 2 rfl) (hU.get 3 rfl) (hU.get 4 rfl) (hU.get 6 rfl)
          | false =>
              have hSet : FunVM.Syntax.evalPureAtom (.setField 6 6 12 9) e9 =
                  some (Function.update e9 6 hdNew, { steps := 1, bulk := 13, heap := 15 }) := by
                simp only [FunVM.Syntax.evalPureAtom, hA9.get 6 rfl, hA9.get 9 rfl, hLen,
                  show 12 < 13 by decide, ↓reduceIte, hSet12, hdNew, hEq, beq_self_eq_true]
              refine pure_if_false_ex hA9 rfl rfl ⟨_, _, evalFStmt_of_evalPureAtom _ hSet, ?_, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl, rfl, Nat.le_of_ble_eq_true rfl⟩
              have hU := hA9.update 6 hdNew
              exact mkA5 (hU.get 1 rfl) (hU.get 2 rfl) (hU.get 3 rfl) (hU.get 4 rfl) (hU.get 6 rfl)
        · refine pure_if_false_ex hAC rfl (decide_eq_false hEq) ?_; refine evalFStmt_block_regs_ex hAC rfl ?_; intro _ hA9
          exact ⟨mkA5 (hA9.get 1 rfl) (hA9.get 2 rfl) (hA9.get 3 rfl) (hA9.get 4 rfl)
              (by rw [hA9.get 6 rfl, ← hEncHd]; simp [hdNew, hEq]), by decide, by decide, rfl, by decide⟩
      rcases hIf with ⟨e2, c2, hIfE, hA2, hsI, hbI, hqI, hhI⟩
      rcases runBlock_sound hA2 (s := FunVM.Lib.Crypto.seqList [.mkCons 4 6 4, .isNil 5 3, .boolNot 5 5]) rfl with ⟨e3, hTail, hA3⟩
      rcases eval_mapMarkSess_loop hSid sidOf enc mark hEnc target isTest tl (hdNew :: acc) (fuel0 + 1)
        e3 (Nat.succ_le_succ hFuel0)
        (mkA5 (hA3.get 1 rfl) (hA3.get 2 rfl) (hA3.get 3 rfl) (hA3.get 4 rfl) (get_not_isEmpty_map hA3 5 rfl)) with
        ⟨e4, c4, hRest, hR, hs2, hb2, hq2, hh2⟩
      exact ⟨e4, _, evalFStmt_whileTrue_pure_step (hA.get 5 rfl)
          (evalFStmt_peel_pure hP1 (evalFStmt_seq_pure (evalFStmt_of_evalPureBlock (fuel0 + 1) hGet7)
            (evalFStmt_seq_pure hCall (evalFStmt_seq_pure hIfE (evalFStmt_of_evalPureBlock (fuel0 + 1) hTail))))) hRest, hR,
        cost_recLinB (s1 := 38) (b1 := 13) (h1 := 44)
          (by simpa only [fcost_add_steps, List.length_cons, List.length_nil] using
                Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_left hsSid 4) (Nat.add_le_add_right hsI 3)) 1) 2)
          (by simpa only [fcost_add_bulk, hbSid, Nat.zero_add, Nat.add_zero] using hbI)
          (by simp [fcost_add_q, hqSid, hqI])
          (by simpa only [fcost_add_heap, Nat.zero_add] using Nat.add_le_add hhSid (Nat.add_le_add_right hhI 7))
          hs2 hb2 hq2 hh2 rfl rfl rfl⟩

theorem eval_mapMarkSessFn_gen {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {S : Setup} {α : Type}
    (hSid : p[idSidEq]? = some sidEqFn) (hRev : p[idRevList]? = some revListFn)
    (sidOf : α → SessionId S) (enc : α → FVal) (mark : Bool → α → α)
    (hEnc : ∀ x, ∃ vs : List FVal, vs.length = 13 ∧ enc x = .tuple vs ∧
      vs[0]? = some (sessionIdToFVal (sidOf x)) ∧
      .tuple (vs.set 11 (.bool true)) = enc (mark true x) ∧
      .tuple (vs.set 12 (.bool true)) = enc (mark false x))
    (xs : List α) (target : SessionId S) (isTest : Bool) {fuel : Nat}
    (hFuel : xs.length + 1 ≤ fuel) :
    ∃ e' c,
      evalFStmt oracleSem p fuel mapMarkSessFn.body
        (mkCalleeEnv [.list (xs.map enc), sessionIdToFVal target, .bool isTest]) =
        pure (some (e', c)) ∧
      e' 0 = .list ((xs.map fun x => if sidOf x == target then mark isTest x else x).map enc) ∧
      c.steps ≤ 54 * xs.length + 20 ∧ c.bulk ≤ 13 * xs.length ∧ c.q = 0 ∧
      c.heap ≤ 62 * xs.length + 16 := by
  rcases fuel_succ_of_add_le hFuel with ⟨fuel0, rfl, hFuel0⟩
  refine evalFStmt_peel_regs_ex (n := 4) (s := mapMarkSessFn.body) (envAgrees_mkCalleeEnv _) rfl ?_
  intro e0 hA0
  set mapped := xs.map fun x => if sidOf x == target then enc (mark isTest x) else enc x
  have hMLen : mapped.reverse.length = xs.length := by simp [mapped]
  rcases eval_mapMarkSess_loop (oracleSem := oracleSem) hSid sidOf enc mark hEnc target isTest xs []
    (fuel0 + 1) e0 (Nat.succ_le_succ hFuel0)
    (mkA5 (hA0.get 1 rfl) (hA0.get 2 rfl) (hA0.get 3 rfl) (hA0.get 4 rfl) (get_not_isEmpty_map hA0 5 rfl)) with
    ⟨e1, c1, hLoop, hr4, hs1, hb1, hq1, hh1⟩
  rcases eval_revListFn (oracleSem := oracleSem) (p := p) mapped.reverse (fuel := fuel0)
    (hMLen ▸ hFuel0) with ⟨e2, c2, hRevEval, hRev0, hs2, hb2, hq2, hh2⟩
  rw [hMLen] at hs2 hh2
  have hHe4 : e1 4 = .list mapped.reverse := by simpa [mapped, reverseAux_nil] using hr4
  have hCall := evalFStmt_call_pure (dst := 0) (args := [4]) (env := e1) hRev rfl (by simp [hHe4]; exact hRevEval)
  have hMappedEq : mapped = (xs.map fun x => if sidOf x == target then mark isTest x else x).map enc := by
    simp only [mapped, List.map_map, Function.comp_def]; congr 1; funext x; split_ifs <;> rfl
  exact ⟨_, _, evalFStmt_seq_pure hLoop hCall, by simp [hRev0, hMappedEq],
    cost_mapRev (Nat.le_refl 4) rfl rfl (Nat.le_refl 4) hs1 hb1 hq1 hh1 hs2 hb2 hq2 hh2 rfl rfl rfl rfl⟩

theorem eval_mapMarkInitSessFn {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {S : Setup} (hSid : p[idSidEq]? = some sidEqFn) (hRev : p[idRevList]? = some revListFn)
    (xs : List (KeyIndInitiatorEntry S)) (target : SessionId S) (isTest : Bool) {fuel : Nat}
    (hFuel : xs.length + 1 ≤ fuel) :
    ∃ e' c,
      evalFStmt oracleSem p fuel mapMarkSessFn.body
        (mkCalleeEnv [.list (xs.map initSessToFVal), sessionIdToFVal target, .bool isTest]) =
        pure (some (e', c)) ∧
      e' 0 = .list ((xs.map fun s =>
        if s.sid == target then
          if isTest then { s with tested := true } else { s with revealed := true }
        else s).map initSessToFVal) ∧
      c.steps ≤ 54 * xs.length + 20 ∧ c.bulk ≤ 13 * xs.length ∧ c.q = 0 ∧
      c.heap ≤ 62 * xs.length + 16 :=
  eval_mapMarkSessFn_gen hSid hRev (·.sid) initSessToFVal
    (fun b s => if b then { s with tested := true } else { s with revealed := true })
    (fun _ => ⟨_, rfl, rfl, rfl, rfl, rfl⟩) xs target isTest hFuel

theorem eval_mapMarkRespSessFn {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {S : Setup} (hSid : p[idSidEq]? = some sidEqFn) (hRev : p[idRevList]? = some revListFn)
    (xs : List (KeyIndRespEntry S)) (target : SessionId S) (isTest : Bool) {fuel : Nat}
    (hFuel : xs.length + 1 ≤ fuel) :
    ∃ e' c,
      evalFStmt oracleSem p fuel mapMarkSessFn.body
        (mkCalleeEnv [.list (xs.map respSessToFVal), sessionIdToFVal target, .bool isTest]) =
        pure (some (e', c)) ∧
      e' 0 = .list ((xs.map fun r =>
        if r.sid == target then
          if isTest then { r with tested := true } else { r with revealed := true }
        else r).map respSessToFVal) ∧
      c.steps ≤ 54 * xs.length + 20 ∧ c.bulk ≤ 13 * xs.length ∧ c.q = 0 ∧
      c.heap ≤ 62 * xs.length + 16 :=
  eval_mapMarkSessFn_gen hSid hRev (·.sid) respSessToFVal
    (fun b r => if b then { r with tested := true } else { r with revealed := true })
    (fun _ => ⟨_, rfl, rfl, rfl, rfl, rfl⟩) xs target isTest hFuel

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPureHelpers
