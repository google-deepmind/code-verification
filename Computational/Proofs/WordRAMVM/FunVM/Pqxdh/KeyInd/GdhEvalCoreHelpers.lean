/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalLifted -- proof-setup: allow-public-import

/-!
# Evaluation Proofs for GDH Core Helpers (`53`, `54`, `55`, `60`)

Proves `EvalOk` with exact `Nat` step/bulk/query/heap bounds for
the key-lookup, slice, and KOSK helpers of `gdhFProg`:
* `53` `findSkByPowFn`, `60` `extractSlice32Fn` (pure)
* `54` `gdhKoskBundleOkFn`, `55` `lookupSpkSkFn` (`prim`-only)
-/

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalCoreHelpers

public section

open _root_.SignalPqxdh (Bytes DdhQuery OpkEntry PreKeyBundleInput PrimQuery PrincipalEntry
  QueryBudget Setup SigQuery SpkBundleEntry primSpec)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FCost FEnv FProg FStmt FVal FVar OracleHandler
  evalFStmt evalFStmtStep evalPureAtom mkCalleeEnv)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Avl (seqList)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (bytesPairToFVal idPrimPow8 optToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib (HandlesSigDdhOracle)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg (cryptoBaseId preKeyBundleToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase (EvalOk bundleBytesLe
  evalFStmt_of_evalPureBlock evalPureBlock evalPurePrefix opkEntryToFVal prinEntryToFVal
  shortAns_pow8_len spkEntryToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPureHelpers (evalFStmt_call_pure
  evalFStmt_peel_pure evalFStmt_seq_pure evalFStmt_whileTrue_pure_step)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPartnerRoHelpers (EvalOk.of_pure_evalFStmt)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers (EmitShort
  fcost_add_bulk fcost_add_heap fcost_add_q fcost_add_steps findHonestPrinSpec isGameOpkSpec
  isGameSpkSpec primCap_pow8_le primUnitBulk primUnitHeap primUnitStep)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhProg (GdhCfg extractSlice32Fn
  findSkByPowFn gdhFProg gdhKoskBundleOkFn idFindSkByPow idGdhFindHonestPrin idGdhIsGameOpk
  idGdhIsGameSpk lookupSpkSkFn modeOffset)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalBase (NExpr SigDdhCostBounded
  env_eq_update env_patch evalOk_seq_call evalOk_seq_call_pure evalOk_seq_k evalOk_whileTrue_k
  evalPureBlock_bytesEq evalPureBlock_ifTrue_false evalPureBlock_ifTrue_true evalPureBlock_seq
  eval_primSigDdh_ok_in gdhFProg_get_findHonestPrin gdhFProg_get_findSkByPow gdhFProg_get_isGameOpk
  gdhFProg_get_isGameSpk gdhFProg_get_prim nexprLeCheck nv)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalLifted (eval_findHonestPrin_gdh
  eval_isGameOpk_gdh eval_isGameSpk_gdh)

/-! ## 0. `CostLe` Bundle and `Nat` Arithmetic Helpers -/

/-- Bundled resource upper bound `(q, steps, bulk, heap)` on `FCost`. -/
@[expose] def CostLe (c : FCost) (q s b h : Nat) : Prop :=
  c.q ≤ q ∧ c.steps ≤ s ∧ c.bulk ≤ b ∧ c.heap ≤ h
theorem CostLe.add {c1 c2 : FCost} {q1 s1 b1 h1 q2 s2 b2 h2 : Nat}
    (hc1 : CostLe c1 q1 s1 b1 h1) (hc2 : CostLe c2 q2 s2 b2 h2) :
    CostLe (c1 + c2) (q1 + q2) (s1 + s2) (b1 + b2) (h1 + h2) :=
  ⟨by rw [fcost_add_q]; exact Nat.add_le_add hc1.1 hc2.1,
   by rw [fcost_add_steps]; exact Nat.add_le_add hc1.2.1 hc2.2.1,
   by rw [fcost_add_bulk]; exact Nat.add_le_add hc1.2.2.1 hc2.2.2.1,
   by rw [fcost_add_heap]; exact Nat.add_le_add hc1.2.2.2 hc2.2.2.2⟩
theorem CostLe.mono {c : FCost} {q s b h q' s' b' h' : Nat}
    (hc : CostLe c q s b h) (hq : q ≤ q') (hs : s ≤ s') (hb : b ≤ b') (hh : h ≤ h') :
    CostLe c q' s' b' h' :=
  ⟨Nat.le_trans hc.1 hq, Nat.le_trans hc.2.1 hs, Nat.le_trans hc.2.2.1 hb, Nat.le_trans hc.2.2.2 hh⟩
theorem CostLe.add_mono {c1 c2 : FCost} {q1 s1 b1 h1 q2 s2 b2 h2 q s b h : Nat}
    (hc1 : CostLe c1 q1 s1 b1 h1) (hc2 : CostLe c2 q2 s2 b2 h2)
    (hq : q1 + q2 ≤ q) (hs : s1 + s2 ≤ s) (hb : b1 + b2 ≤ b) (hh : h1 + h2 ≤ h) :
    CostLe (c1 + c2) q s b h := (hc1.add hc2).mono hq hs hb hh
theorem CostLe.of_step {s b h : Nat} : CostLe { steps := s, bulk := b, heap := h } 0 s b h :=
  ⟨Nat.le_refl 0, Nat.le_refl s, Nat.le_refl b, Nat.le_refl h⟩
theorem CostLe.of_step1 : CostLe { steps := 1 } 0 1 0 0 := CostLe.of_step
theorem CostLe.of_stepk (k : Nat) : CostLe { steps := k } 0 k 0 0 := CostLe.of_step
theorem CostLe.of_zero : CostLe ({} : FCost) 0 0 0 0 :=
  ⟨Nat.le_refl 0, Nat.le_refl 0, Nat.le_refl 0, Nat.le_refl 0⟩
theorem mul_succ_add {n A B a b : Nat} (ha : a ≤ A) (hb : b ≤ n * A + B) :
    a + b ≤ (n + 1) * A + B := by
  rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (n * A) A, Nat.add_assoc]; exact Nat.add_le_add ha hb
theorem mul_succ_add0 {n A a b : Nat} (ha : a ≤ A) (hb : b ≤ n * A) : a + b ≤ (n + 1) * A := by
  rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (n * A) A]; exact Nat.add_le_add ha hb
theorem prim64_step_le {c maxB : Nat} : 64 * c * maxB + 32 ≤ primUnitStep (c + 2) maxB :=
  Nat.add_le_add (Nat.mul_le_mul_right maxB (Nat.mul_le_mul_left 64 (Nat.le_add_right c 2))) (by decide)
theorem prim64_heap_le {c maxB : Nat} : 64 * c * maxB + 48 ≤ primUnitHeap (c + 3) maxB :=
  Nat.add_le_add (Nat.mul_le_mul_right maxB (Nat.mul_le_mul_left 64 (Nat.le_add_right c 3))) (by decide)
theorem prim64_bulk_le {c maxB : Nat} : 64 * c * maxB ≤ primUnitBulk c maxB := Nat.le_add_right _ 64
theorem len14_le_maxB {n maxB : Nat} (h14 : n ≤ 2 ^ 14) (hB : 2 ^ 17 ≤ maxB) : n ≤ maxB :=
  Nat.le_trans h14 (Nat.le_trans (Nat.pow_le_pow_right Nat.zero_lt_two (by decide)) hB)
theorem add_comm_assoc4 (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by ac_rfl
theorem two_mul_eq (a : Nat) : 2 * a = a + a := by rw [Nat.two_mul]
theorem mkCalleeEnv_zero (x : FVal) (xs : List FVal) : mkCalleeEnv (x :: xs) 0 = x := rfl
theorem mkCalleeEnv_succ (x : FVal) (xs : List FVal) (n : Nat) :
    mkCalleeEnv (x :: xs) (n + 1) = mkCalleeEnv xs n := rfl
theorem fcost_call_q (k : Nat) (c : FCost) : ({ steps := k } + c).q = c.q := by
  rw [fcost_add_q, Nat.zero_add]
theorem CostLe.add_call {k : Nat} {c : FCost} {q s b h : Nat} (hc : CostLe c q s b h) :
    CostLe ({ steps := k } + c) q (s + k) b h :=
  (CostLe.of_step.add hc).mono (by rw [Nat.zero_add]) (by rw [Nat.add_comm])
    (by rw [Nat.zero_add]) (by rw [Nat.zero_add])

theorem CostLe.of_eq {c1 c2 : FCost} {q s b h : Nat} (heq : c2 = c1)
    (hc : CostLe c1 q s b h) : CostLe c2 q s b h := heq ▸ hc
theorem CostLe.of_sh (s h : Nat) : CostLe { steps := s, heap := h } 0 s 0 h := CostLe.of_step
theorem CostLe.q_eq_zero {c : FCost} {s b h : Nat} (hc : CostLe c 0 s b h) : c.q = 0 :=
  Nat.eq_zero_of_le_zero hc.1
theorem CostLe.zero_any (q s b h : Nat) : CostLe {} q s b h :=
  ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
theorem CostLe.add_q_le {c1 c2 : FCost} {q1 q2 q : Nat}
    (h1 : c1.q ≤ q1) (h2 : c2.q ≤ q2) (hq : q1 + q2 ≤ q) : (c1 + c2).q ≤ q := by
  rw [fcost_add_q]; exact Nat.le_trans (Nat.add_le_add h1 h2) hq
theorem CostLe.poly_mono {c : FCost} (vs : List Nat)
    {q1 q2 s1 s2 b1 b2 h1 h2 : NExpr}
    (hc : CostLe c (q1.eval vs) (s1.eval vs) (b1.eval vs) (h1.eval vs))
    (hq : nexprLeCheck q1 q2 = true := by rfl) (hs : nexprLeCheck s1 s2 = true := by rfl)
    (hb : nexprLeCheck b1 b2 = true := by rfl) (hh : nexprLeCheck h1 h2 = true := by rfl) :
    CostLe c (q2.eval vs) (s2.eval vs) (b2.eval vs) (h2.eval vs) :=
  hc.mono (NExpr.le_of_check vs q1 q2 hq) (NExpr.le_of_check vs s1 s2 hs)
    (NExpr.le_of_check vs b1 b2 hb) (NExpr.le_of_check vs h1 h2 hh)
theorem CostLe.add_assoc_r {c1 c2 c3 : FCost} {q s b h : Nat}
    (hc : CostLe (c1 + c2 + c3) q s b h) : CostLe (c1 + (c2 + c3)) q s b h :=
  FunVM.Syntax.FCost.add_assoc c1 c2 c3 ▸ hc
theorem CostLe.add_assoc_l {c1 c2 c3 : FCost} {q s b h : Nat}
    (hc : CostLe (c1 + (c2 + c3)) q s b h) : CostLe (c1 + c2 + c3) q s b h :=
  (FunVM.Syntax.FCost.add_assoc c1 c2 c3).symm ▸ hc

/-! ## 1. `53` `findSkByPowFn` & `60` `extractSlice32Fn` (Pure) -/

private def findSkByPowBody : FStmt :=
  seqList [.head 5 2, .tail 2 2, .getField 6 5 1, .bytesEq 7 6 1,
    .ifTrue 7 (seqList [.getField 6 5 0, .mkTag 4 1 6, .constBool 3 false])
      (seqList [.isNil 3 2, .boolNot 3 3])]

private theorem eval_findSkByPow_loop {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} (wPk : Bytes) :
    ∀ (xs : List (Bytes × Bytes)) (env : FEnv) (fuel : Nat),
      xs.length ≤ fuel → env 1 = .bytes wPk → env 2 = .list (xs.map bytesPairToFVal) →
      env 3 = .bool (!xs.isEmpty) → env 4 = .tagged 0 .unit →
      ∃ e' c, evalFStmt oracleSem p fuel (.whileTrue 3 findSkByPowBody) env = pure (some (e', c)) ∧
        e' 4 = optToFVal FVal.bytes ((xs.find? fun q => q.2 == wPk).map Prod.fst) ∧
        CostLe c 0 (11 * xs.length + 1) (xs.length * wPk.length) (11 * xs.length)
  | [], env, fuel, _, _, _, h3, h4 =>
    ⟨env, { steps := 1 }, by cases fuel <;> simp only [evalFStmt, evalFStmtStep, List.isEmpty_nil, Bool.not_true] at h3 ⊢ <;> rw [h3],
     by simp only [List.find?_nil, Option.map_none, optToFVal, h4],
     ⟨Nat.le_refl 0, Nat.le_refl 1, Nat.zero_le _, Nat.zero_le _⟩⟩
  | hd :: tl, env, fuel, hFuel, h1, h2, h3, h4 => by
    obtain ⟨f0, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) hFuel)
    have hf0 : tl.length ≤ f0 := Nat.le_of_succ_le_succ hFuel
    let env0 := Function.update (Function.update (Function.update env 1 (.bytes wPk))
      2 (.list ((hd :: tl).map bytesPairToFVal))) 4 (.tagged 0 .unit)
    have hE : env = env0 := env_patch (env_patch (env_patch rfl h1) h2) h4
    let env3 := Function.update (Function.update (Function.update env0 5 (bytesPairToFVal hd))
      2 (.list (tl.map bytesPairToFVal))) 6 (.bytes hd.2)
    have hPre3 : evalPurePrefix 3 findSkByPowBody env {} =
        some (.seq (.bytesEq 7 6 1)
          (.ifTrue 7 (seqList [.getField 6 5 0, .mkTag 4 1 6, .constBool 3 false])
            (seqList [.isNil 3 2, .boolNot 3 3])), env3, { steps := 3 }) := by rw [hE]; rfl
    have hEqB : evalPureBlock (.bytesEq 7 6 1) env3 =
        some (Function.update env3 7 (.bool (decide (hd.2 = wPk))),
          { steps := 1, bulk := min hd.2.length wPk.length, heap := 2 }) :=
      evalPureBlock_bytesEq rfl rfl
    by_cases hHit : hd.2 = wPk
    · have hCond : Function.update env3 7 (.bool (decide (hd.2 = wPk))) 7 = .bool true := by
        rw [Function.update_self, decide_eq_true hHit]
      have hTail1 : evalFStmt oracleSem p f0
          (.ifTrue 7 (seqList [.getField 6 5 0, .mkTag 4 1 6, .constBool 3 false])
            (seqList [.isNil 3 2, .boolNot 3 3]))
          (Function.update env3 7 (.bool (decide (hd.2 = wPk)))) =
          pure (some (Function.update (Function.update (Function.update
              (Function.update env3 7 (.bool (decide (hd.2 = wPk)))) 6 (.bytes hd.1))
            4 (.tagged 1 (.bytes hd.1))) 3 (.bool false), { steps := 4, heap := 5 })) :=
        evalFStmt_of_evalPureBlock f0 (evalPureBlock_ifTrue_true hCond (k := { steps := 3, heap := 5 }) rfl)
      have hB := evalFStmt_peel_pure hPre3 (evalFStmt_seq_pure (evalFStmt_of_evalPureBlock f0 hEqB) hTail1)
      have hExit : evalFStmt oracleSem p f0 (.whileTrue 3 findSkByPowBody)
          (Function.update (Function.update (Function.update
            (Function.update env3 7 (.bool (decide (hd.2 = wPk)))) 6 (.bytes hd.1))
            4 (.tagged 1 (.bytes hd.1))) 3 (.bool false)) =
          pure (some (Function.update (Function.update (Function.update
            (Function.update env3 7 (.bool (decide (hd.2 = wPk)))) 6 (.bytes hd.1))
            4 (.tagged 1 (.bytes hd.1))) 3 (.bool false), { steps := 1 })) := by
        cases f0 <;> simp only [evalFStmt, evalFStmtStep, Function.update_self]
      refine ⟨_, { steps := 1 } + _ + { steps := 1 },
        evalFStmt_whileTrue_pure_step h3 hB hExit,
        by simp only [List.find?_cons, beq_iff_eq.mpr hHit, Option.map_some, optToFVal]; rfl, ?_⟩
      have hc1 : CostLe ({ steps := 3 } + ({ steps := 1, bulk := min hd.2.length wPk.length, heap := 2 } + { steps := 4, heap := 5 }))
          0 8 wPk.length 8 := ⟨by simp only [fcost_add_q]; decide, by simp only [fcost_add_steps]; decide, by simp only [fcost_add_bulk, Nat.zero_add, Nat.add_zero]; exact Nat.min_le_right _ _, by simp only [fcost_add_heap]; decide⟩
      exact ((CostLe.of_step1.add hc1).add CostLe.of_step1).poly_mono [tl.length, wPk.length]
        (q1 := 0 + 0 + 0) (q2 := 0) (s1 := 1 + 8 + 1) (s2 := 11 * (nv 0 + 1) + 1)
        (b1 := 0 + nv 1 + 0) (b2 := (nv 0 + 1) * nv 1) (h1 := 0 + 8 + 0) (h2 := 11 * (nv 0 + 1))
    · have hCond : Function.update env3 7 (.bool (decide (hd.2 = wPk))) 7 = .bool false := by
        rw [Function.update_self, decide_eq_false hHit]
      let envNext := Function.update (Function.update
          (Function.update env3 7 (.bool (decide (hd.2 = wPk))))
        3 (.bool (tl.map bytesPairToFVal).isEmpty))
        3 (.bool !(tl.map bytesPairToFVal).isEmpty)
      have hTail1 : evalFStmt oracleSem p f0
          (.ifTrue 7 (seqList [.getField 6 5 0, .mkTag 4 1 6, .constBool 3 false])
            (seqList [.isNil 3 2, .boolNot 3 3]))
          (Function.update env3 7 (.bool (decide (hd.2 = wPk)))) =
          pure (some (envNext, { steps := 3, heap := 4 })) :=
        evalFStmt_of_evalPureBlock f0 (evalPureBlock_ifTrue_false hCond (k := { steps := 2, heap := 4 }) rfl)
      have hB := evalFStmt_peel_pure hPre3 (evalFStmt_seq_pure (evalFStmt_of_evalPureBlock f0 hEqB) hTail1)
      rcases eval_findSkByPow_loop wPk tl envNext f0 hf0 rfl rfl (by dsimp only [envNext]; rw [Function.update_self, List.isEmpty_map]) rfl with ⟨e2, c2, hTail, he24, hc2⟩
      refine ⟨e2, { steps := 1 } + _ + c2,
        evalFStmt_whileTrue_pure_step h3 hB hTail,
        by simp only [List.find?_cons, beq_false_of_ne hHit, he24], ?_⟩
      have hc1 : CostLe ({ steps := 3 } + ({ steps := 1, bulk := min hd.2.length wPk.length, heap := 2 } + { steps := 3, heap := 4 }))
          0 7 wPk.length 8 := ⟨by simp only [fcost_add_q]; decide, by simp only [fcost_add_steps]; decide, by simp only [fcost_add_bulk, Nat.zero_add, Nat.add_zero]; exact Nat.min_le_right _ _, by simp only [fcost_add_heap]; decide⟩
      exact ((CostLe.of_step1.add hc1).add hc2).poly_mono [tl.length, wPk.length]
        (q1 := 0 + 0 + 0) (q2 := 0) (s1 := 1 + 7 + (11 * nv 0 + 1)) (s2 := 11 * (nv 0 + 1) + 1)
        (b1 := 0 + nv 1 + nv 0 * nv 1) (b2 := (nv 0 + 1) * nv 1)
        (h1 := 0 + 8 + 11 * nv 0) (h2 := 11 * (nv 0 + 1))

theorem eval_findSkByPowFn {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W} {p : FProg}
    (advPows : List (Bytes × Bytes)) (wPk : Bytes) {fuel : Nat} (hFuel : advPows.length ≤ fuel) :
    ∃ e' c, evalFStmt oracleSem p fuel findSkByPowFn.body
        (mkCalleeEnv [.list (advPows.map bytesPairToFVal), .bytes wPk]) = pure (some (e', c)) ∧
      e' 0 = optToFVal FVal.bytes ((advPows.find? fun q => q.2 == wPk).map Prod.fst) ∧
      CostLe c 0 (11 * advPows.length + 10) (advPows.length * wPk.length) (11 * advPows.length + 10) := by
  obtain ⟨e1, hPre, h1, h2, h3, h4⟩ : ∃ e1,
      evalPurePrefix 5 findSkByPowFn.body
        (mkCalleeEnv [.list (advPows.map bytesPairToFVal), .bytes wPk]) {} =
        some (.seq (.whileTrue 3 findSkByPowBody) (.mov 0 4), e1, { steps := 5, heap := 8 }) ∧
      e1 1 = .bytes wPk ∧ e1 2 = .list (advPows.map bytesPairToFVal) ∧
      e1 3 = .bool (!advPows.isEmpty) ∧ e1 4 = .tagged 0 .unit :=
    ⟨_, rfl, rfl, rfl, by simp only [List.isEmpty_map]; rfl, rfl⟩
  rcases eval_findSkByPow_loop (oracleSem := oracleSem) (p := p) wPk advPows e1 fuel hFuel
    h1 h2 h3 h4 with ⟨e2, c2, hLoop, he24, hc2⟩
  refine ⟨Function.update e2 0 (e2 4), { steps := 5, heap := 8 } + (c2 + { steps := 1 }),
    evalFStmt_peel_pure hPre (evalFStmt_seq_pure hLoop (evalFStmt_of_evalPureBlock fuel (s := .mov 0 4) rfl)),
    by rw [Function.update_self, he24], ?_⟩
  exact ((CostLe.of_sh 5 8).add (hc2.add CostLe.of_step1)).poly_mono [advPows.length, wPk.length]
    (q1 := 0 + (0 + 0)) (q2 := 0) (s1 := 5 + (11 * nv 0 + 1 + 1)) (s2 := 11 * nv 0 + 10)
    (b1 := 0 + (nv 0 * nv 1 + 0)) (b2 := nv 0 * nv 1)
    (h1 := 8 + (11 * nv 0 + 0)) (h2 := 11 * nv 0 + 10)

/-- Target DH slice extracted from `secrets` for `mode` (`0=dh1, 1=dh3, 2=dh2, ≥3=dh4`). -/
@[expose] def extractDhForMode (mode : Nat) (bs : Bytes) : Bytes :=
  (bs.drop (modeOffset mode)).take 32

theorem extractDhForMode_length_le (mode : Nat) (bs : Bytes) :
    (extractDhForMode mode bs).length ≤ 32 := by
  unfold extractDhForMode; rw [List.length_take]; exact Nat.min_le_left _ _

theorem extractDhForMode_zero (bs : Bytes) :
    extractDhForMode 0 bs = _root_.SignalPqxdh.Security.FgGapDh.extractDh1 bs := rfl
theorem extractDhForMode_one (bs : Bytes) :
    extractDhForMode 1 bs = _root_.SignalPqxdh.Security.FgGapDh.extractDh3 bs := rfl
theorem extractDhForMode_two (bs : Bytes) :
    extractDhForMode 2 bs = _root_.SignalPqxdh.Security.FgGapDh.extractDh2 bs := rfl
theorem extractDhForMode_three (bs : Bytes) :
    extractDhForMode 3 bs = _root_.SignalPqxdh.Security.FgGapDh.extractDh4 bs := rfl

theorem eval_extractSlice32Fn {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} (bs : Bytes) (off : Nat) (fuel : Nat) :
    ∃ e' c, evalFStmt oracleSem p fuel extractSlice32Fn.body
        (mkCalleeEnv [.bytes bs, .nat off]) = pure (some (e', c)) ∧
      e' 0 = .bytes ((bs.drop off).take 32) ∧ CostLe c 0 12 32 48 := by
  let e1 := Function.update (Function.update (mkCalleeEnv [.bytes bs, .nat off]) 2 (.nat bs.length))
    3 (.bool (decide (bs.length ≤ off)))
  have hB_pre : ∀ {sTail : FStmt} {e' : FEnv} {c' : FCost}, evalPureBlock sTail e1 = some (e', c') →
      evalPureBlock (.seq (.bytesLen 2 0) (.seq (.natOp 3 .le 2 1) sTail)) (mkCalleeEnv [.bytes bs, .nat off]) =
        some (e', { steps := 1, heap := 2 } + ({ steps := 1, heap := 2 } + c')) :=
    fun h => evalPureBlock_seq (c1 := { steps := 1, heap := 2 }) rfl
      (evalPureBlock_seq (c1 := { steps := 1, heap := 2 }) rfl h)
  by_cases h1 : bs.length ≤ off
  · have hC1 : e1 3 = .bool true := by dsimp only [e1]; rw [Function.update_self, decide_eq_true h1]
    exact ⟨_, _, evalFStmt_of_evalPureBlock fuel (hB_pre (evalPureBlock_ifTrue_true hC1 (k := { steps := 1, heap := 2 }) rfl)),
      by rw [List.drop_eq_nil_of_le h1]; rfl, by decide, by decide, by decide, by decide⟩
  · have hC1 : e1 3 = .bool false := by dsimp only [e1]; rw [Function.update_self, decide_eq_false h1]
    let e2 := Function.update (Function.update (Function.update e1 4 (.nat 32)) 5 (.nat (off + 32)))
      6 (.bool (decide (off + 32 ≤ bs.length)))
    have hB_mid : ∀ {sTail : FStmt} {e' : FEnv} {c' : FCost}, evalPureBlock sTail e2 = some (e', c') →
        evalPureBlock (seqList [.constNat 4 32, .natOp 5 .add 1 4, .natOp 6 .le 5 2, sTail]) e1 =
          some (e', { steps := 1, heap := 2 } + ({ steps := 1, heap := 2 } + ({ steps := 1, heap := 2 } + c'))) :=
      fun h => evalPureBlock_seq (c1 := { steps := 1, heap := 2 }) rfl
        (evalPureBlock_seq (c1 := { steps := 1, heap := 2 }) rfl
          (evalPureBlock_seq (c1 := { steps := 1, heap := 2 }) rfl h))
    by_cases h2 : off + 32 ≤ bs.length
    · have hC2 : e2 6 = .bool true := by dsimp only [e2]; rw [Function.update_self, decide_eq_true h2]
      have hLeaf : evalPureBlock (.bytesSlice 0 0 1 4) e2 =
          some (Function.update e2 0 (.bytes ((bs.drop off).take 32)), { steps := 1, bulk := 32, heap := 34 }) := by
        simp only [evalPureBlock, evalPureAtom, e2, e1, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte,
          mkCalleeEnv_zero, mkCalleeEnv_succ, h2]
      exact ⟨_, _, evalFStmt_of_evalPureBlock fuel (hB_pre (evalPureBlock_ifTrue_false hC1
          (hB_mid (evalPureBlock_ifTrue_true hC2 hLeaf)))), rfl, by decide, by decide, by decide, by decide⟩
    · have hC2 : e2 6 = .bool false := by dsimp only [e2]; rw [Function.update_self, decide_eq_false h2]
      have hlt : off < bs.length := Nat.lt_of_not_le h1
      have hSub : off + (bs.length - off) ≤ bs.length := by rw [Nat.add_sub_of_le (Nat.le_of_lt hlt)]
      have hRemLe : bs.length - off ≤ 32 :=
        Nat.le_of_lt (Nat.sub_lt_left_of_lt_add (Nat.le_of_lt hlt) (Nat.lt_of_not_le h2))
      have hTakeEq : (bs.drop off).take (bs.length - off) = (bs.drop off).take 32 := by
        have hDL : (bs.drop off).length = bs.length - off := List.length_drop
        rw [List.take_of_length_le (by rw [hDL]), List.take_of_length_le (by rw [hDL]; exact hRemLe)]
      have hLeaf : evalPureBlock (seqList [.natOp 5 .sub 2 1, .bytesSlice 0 0 1 5]) e2 =
          some (Function.update (Function.update e2 5 (.nat (bs.length - off))) 0 (.bytes ((bs.drop off).take (bs.length - off))),
            { steps := 1, heap := 2 } + { steps := 1, bulk := bs.length - off, heap := 2 + (bs.length - off) }) := by
        simp only [seqList, evalPureBlock, evalPureAtom, e2, e1, FunVM.Syntax.FBinOp.eval,
          _root_.MainSecurity.RAMBinOp.eval, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte,
          mkCalleeEnv_zero, mkCalleeEnv_succ, hSub]
      refine ⟨_, _, evalFStmt_of_evalPureBlock fuel (hB_pre (evalPureBlock_ifTrue_false hC1
          (hB_mid (evalPureBlock_ifTrue_false hC2 hLeaf)))), by rw [← hTakeEq]; rfl,
        by simp only [fcost_add_q]; decide, by simp only [fcost_add_steps]; decide,
        by simp only [fcost_add_bulk, Nat.zero_add]; exact hRemLe, ?_⟩
      simp only [fcost_add_heap, Nat.zero_add, ← Nat.add_assoc]
      exact Nat.le_trans (Nat.add_le_add_left hRemLe 14) (by decide)

/-! ## 2. `54` `gdhKoskBundleOkFn` & `55` `lookupSpkSkFn` -/

section OracleHelpers

variable {ι : Type} {W : OracleSpec ι}
  {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
  {emitSig : (q : SigQuery) → OracleComp (unifSpec + W) Bytes}
  {emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool}
  {oracleSem : OracleHandler W} {qCostPrim qCostSig qCostDdh} {cS cB cH : Nat}

@[expose] def isAdvPowRegSpec (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (advPows : List (Bytes × Bytes)) (pk : Bytes) : OracleComp (unifSpec + W) Bool := do
  let w ← emitPrim (.pow8 pk)
  return (advPows.find? fun p => p.2 == w).isSome

@[expose] def gdhKoskBundleOkSpec
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (ps : List (Nat × PrincipalEntry)) (spks : List ((Nat × Nat) × SpkBundleEntry))
    (opks : List ((Nat × Nat × Nat) × OpkEntry)) (advPows : List (Bytes × Bytes))
    (bundle : PreKeyBundleInput) : OracleComp (unifSpec + W) Bool := do
  let p? ← findHonestPrinSpec emitPrim ps bundle.ikB
  let ok1 ← if p?.isSome then pure true else isAdvPowRegSpec emitPrim advPows bundle.ikB
  if !ok1 then return false
  let gSpk ← isGameSpkSpec emitPrim spks bundle.spkB
  let ok2 ← if gSpk then pure true else isAdvPowRegSpec emitPrim advPows bundle.spkB
  if !ok2 then return false
  match bundle.opkB? with
  | none => return true
  | some (_, opkPk) =>
    let gOpk ← isGameOpkSpec emitPrim opks opkPk
    if gOpk then pure true else isAdvPowRegSpec emitPrim advPows opkPk

private def advFallbackStmt (vPk : FVar) : FStmt :=
  .ifTrue 9 .skip (seqList [.call 10 (cryptoBaseId + idPrimPow8) [vPk],
    .call 10 idFindSkByPow [3, 10], .getTag 10 10, .natOp 9 .eq 10 11])

private theorem eval_call_pow8_core
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {dst vPk : FVar} {pk : Bytes} {env : FEnv} {fuel : Nat}
    (hFuel : 1 ≤ fuel) (hPk : env vPk = .bytes pk) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel (.call dst (cryptoBaseId + idPrimPow8) [vPk]) env
      (emitPrim (.pow8 pk))
      (fun w e' c => e' = Function.update env dst (.bytes w) ∧ w ∈ support (emitPrim (.pow8 pk)) ∧
        c.q ≤ 1 ∧ (∀ {maxB : Nat}, 2 ^ 17 ≤ maxB → pk.length ≤ maxB →
          CostLe c 1 (primUnitStep (cS + 2) maxB + 4) (primUnitBulk cB maxB) (primUnitHeap (cH + 3) maxB))) := by
  obtain ⟨f0, rfl⟩ := Nat.exists_eq_add_of_le' hFuel
  refine EvalOk.call (gdhFProg_get_prim cfg S b (.pow8 pk)) rfl ?_
  rw [List.map_cons, List.map_nil, hPk]
  refine (eval_primSigDdh_ok_in hO hC (gdhFProg cfg S b) f0 (.pow8 pk)).conseq rfl
    fun w _ c0 ⟨h0, hSup, hq, hB⟩ => ⟨by rw [h0]; rfl, hSup, by rw [fcost_call_q]; exact hq, fun {maxB} hM hpk => by
      rcases hB hM (primCap_pow8_le hpk) with ⟨hS, hBk, hH⟩
      exact (CostLe.add_call (k := 3)
        (⟨hq, Nat.le_trans hS prim64_step_le, Nat.le_trans hBk prim64_bulk_le,
          Nat.le_trans hH prim64_heap_le⟩ : CostLe c0 1 (primUnitStep (cS + 2) maxB) (primUnitBulk cB maxB) (primUnitHeap (cH + 3) maxB))).mono
        (Nat.le_refl 1) (Nat.add_le_add_left (by decide) _) (Nat.le_refl _) (Nat.le_refl _)⟩

private theorem eval_advFallbackStmt
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    (advPows : List (Bytes × Bytes)) (pk : Bytes) (vPk : FVar) (initOk : Bool) (env : FEnv)
    (h3 : env 3 = .list (advPows.map bytesPairToFVal)) (hPk : env vPk = .bytes pk)
    (h9 : env 9 = .bool initOk) (h11 : env 11 = .nat 1)
    {fuel : Nat} (hFuel : advPows.length + 1 ≤ fuel) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel (advFallbackStmt vPk) env
      (if initOk then pure true else isAdvPowRegSpec emitPrim advPows pk)
      (fun ok e' c => e' 9 = .bool ok ∧ (∀ v, v ≠ 9 → v ≠ 10 → e' v = env v) ∧ c.q ≤ 1 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → pk.length ≤ maxB →
          CostLe c 1 (primUnitStep (cS + 2) maxB + 11 * advPows.length + 28)
            (primUnitBulk cB maxB + advPows.length * maxB)
            (primUnitHeap (cH + 3) maxB + 11 * advPows.length + 28))) := by
  cases initOk with
  | true =>
    refine EvalOk.ifTrue_true h9 (EvalOk.of_evalPureBlock (s := .skip) rfl
      ⟨h9, fun _ _ _ => rfl, Nat.zero_le 1, fun _ _ _ =>
        ⟨Nat.zero_le 1, Nat.le_trans (by decide : 1 ≤ 28) (Nat.le_add_left 28 _), Nat.zero_le _, Nat.zero_le _⟩⟩)
  | false =>
    obtain ⟨f0, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 1 _) hFuel)
    refine EvalOk.ifTrue_false h9 ?_
    refine evalOk_seq_k (eval_call_pow8_core hO hC cfg S b (Nat.succ_le_succ (Nat.zero_le f0)) hPk) ?_
    intro w e1 c1 ⟨he1, hSup, hq1, hB1⟩
    rcases eval_findSkByPowFn (oracleSem := oracleSem) (p := gdhFProg cfg S b) advPows w
      (Nat.le_of_succ_le_succ hFuel) with ⟨e0, c0, hFind, h0, hc0⟩
    refine evalOk_seq_call_pure (gdhFProg_get_findSkByPow cfg S b) rfl
      (by rw [List.map_cons, List.map_cons, List.map_nil, he1, Function.update_of_ne (by decide), h3, Function.update_self]; exact hFind) ?_
    have h11' : Function.update e1 10 (e0 0) 11 = .nat 1 := by
      rw [Function.update_of_ne (by decide), he1, Function.update_of_ne (by decide), h11]
    rw [env_eq_update h11', h0]
    cases hF : advPows.find? fun p => p.2 == w <;> (
      refine EvalOk.of_evalPureBlock (c := { steps := 2, heap := 4 }) rfl ?_
      refine ⟨rfl, fun v h9' h10 => by
        by_cases h11v : v = 11
        · subst h11v; simp only [Function.update_apply, h9', h10, ↓reduceIte, he1]; exact h11.symm
        · simp only [Function.update_apply, h9', h10, h11v, ↓reduceIte, he1],
        by simp only [fcost_add_q, CostLe.q_eq_zero hc0, Nat.zero_add, Nat.add_zero]; exact hq1,
        fun {maxB} hSh hM hpk => ?_⟩
      have hwLen := len14_le_maxB (shortAns_pow8_len (hSh (.pow8 pk) w hSup)) hM
      have hc0' := hc0.mono (Nat.le_refl 0) (Nat.le_refl _) (Nat.mul_le_mul_left _ hwLen) (Nat.le_refl _)
      exact (CostLe.of_step1.add ((hB1 hM hpk).add ((CostLe.of_stepk 4 |>.add hc0').add (CostLe.of_sh 2 4)))).poly_mono
        [primUnitStep (cS + 2) maxB, advPows.length, primUnitBulk cB maxB, maxB, primUnitHeap (cH + 3) maxB]
        (q1 := 0 + (1 + (0 + 0 + 0))) (q2 := 1)
        (s1 := 1 + ((nv 0 + 4) + (4 + (11 * nv 1 + 10) + 2))) (s2 := nv 0 + 11 * nv 1 + 28)
        (b1 := 0 + (nv 2 + (0 + nv 1 * nv 3 + 0))) (b2 := nv 2 + nv 1 * nv 3)
        (h1 := 0 + (nv 4 + (0 + (11 * nv 1 + 10) + 4))) (h2 := nv 4 + 11 * nv 1 + 28))

private def koskOpkStmt : FStmt :=
  seqList [.getTag 10 8, .natOp 12 .eq 10 11,
    .ifTrue 12 (seqList [.getPay 10 8, .getField 10 10 1, .call 9 idGdhIsGameOpk [2, 10],
      advFallbackStmt 10]) .skip]

private theorem eval_koskOpkStmt
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    (opks : List ((Nat × Nat × Nat) × OpkEntry)) (advPows : List (Bytes × Bytes))
    (opkB? : Option (UInt32 × Bytes)) (env : FEnv)
    (h2 : env 2 = .list (opks.map fun e => opkEntryToFVal e.1 e.2))
    (h3 : env 3 = .list (advPows.map bytesPairToFVal))
    (h8 : env 8 = optToFVal (fun p => .tuple [.nat p.1.toNat, .bytes p.2]) opkB?)
    (h9 : env 9 = .bool true) (h11 : env 11 = .nat 1)
    {fuel : Nat} (hFuel : max opks.length advPows.length + 3 ≤ fuel) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel koskOpkStmt env
      (match opkB? with
       | none => pure true
       | some (_, opkPk) => do
           let g ← isGameOpkSpec emitPrim opks opkPk
           if g then pure true else isAdvPowRegSpec emitPrim advPows opkPk)
      (fun ok e' c => e' 9 = .bool ok ∧ c.q ≤ 2 * opks.length + 1 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
          (∀ p, opkB? = some p → p.2.length ≤ maxB) → (∀ e ∈ opks, e.2.opkPk.length ≤ maxB) →
          CostLe c (2 * opks.length + 1)
            (opks.length * (2 * primUnitStep (cS + 2) maxB + 20) + primUnitStep (cS + 2) maxB + 11 * advPows.length + 52)
            (opks.length * (2 * primUnitBulk cB maxB + maxB) + primUnitBulk cB maxB + advPows.length * maxB)
            (opks.length * (2 * primUnitHeap (cH + 3) maxB + 20) + primUnitHeap (cH + 3) maxB + 11 * advPows.length + 48))) := by
  cases opkB? with
  | none =>
    rw [env_patch (env_patch (env_patch rfl h8) h9) h11]
    exact EvalOk.of_evalPureBlock (c := { steps := 3, heap := 4 }) rfl
      ⟨rfl, Nat.zero_le _, fun _ _ _ _ =>
        ⟨Nat.zero_le _, Nat.le_trans (by decide : 3 ≤ 52) (Nat.le_add_left 52 _),
         Nat.zero_le _, Nat.le_trans (by decide : 4 ≤ 48) (Nat.le_add_left 48 _)⟩⟩
  | some pr =>
    obtain ⟨f0, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (by decide : 1 ≤ 3) (Nat.le_trans (Nat.le_add_left 3 _) hFuel))
    have hfO : opks.length + 2 ≤ f0 :=
      Nat.le_of_succ_le_succ (Nat.le_trans (Nat.add_le_add_right (Nat.le_max_left _ _) 3) hFuel)
    have hfA : advPows.length + 1 ≤ f0 + 1 :=
      Nat.le_trans (Nat.add_le_add_right (Nat.le_max_right _ _) 1)
        (Nat.le_trans (Nat.add_le_add_left (by decide : 1 ≤ 3) _) hFuel)
    have hE := env_patch (env_patch (env_patch (env_patch rfl h2) h3) h8) h11
    refine EvalOk.peel_prefix (n := 2) (cPre := { steps := 2, heap := 4 }) (by rw [hE]; rfl) ?_
    refine EvalOk.ifTrue_true rfl ?_
    refine EvalOk.peel_prefix (n := 2) (cPre := { steps := 2 }) rfl ?_
    refine evalOk_seq_call (gdhFProg_get_isGameOpk cfg S b) rfl rfl
      (eval_isGameOpk_gdh hO hC cfg S b opks pr.2 hfO)
      fun g e0 c0 ⟨h0, hq0, hB0⟩ => ?_
    rw [h0]
    refine (eval_advFallbackStmt hO hC cfg S b advPows pr.2 10 g _
      rfl rfl rfl rfl hfA).conseq rfl ?_
    intro ok e' c4 ⟨h9', _, hq4, hB4⟩
    refine ⟨h9', by simp only [fcost_add_q, Nat.zero_add]; exact Nat.add_le_add hq0 hq4,
      fun {maxB} hSh hM hPr hOp => ?_⟩
    have hPrLen := hPr pr rfl
    have hB3 : CostLe ({ steps := [2, 10].length + 2 } + c0) (2 * opks.length)
        (opks.length * (2 * primUnitStep (cS + 2) maxB + 20) + 16)
        (opks.length * (2 * primUnitBulk cB maxB + maxB))
        (opks.length * (2 * primUnitHeap (cH + 3) maxB + 20) + 12) := by
      let ⟨hS, hBk, hH⟩ := hB0 hSh hM hPrLen hOp
      exact (CostLe.add_call (k := 4) ⟨hq0, hS, hBk, hH⟩).mono (Nat.le_refl _) (by rw [Nat.add_assoc]) (Nat.le_refl _) (Nat.le_refl _)
    exact ((CostLe.of_sh 2 4).add (CostLe.of_step1.add ((CostLe.of_stepk 2).add (hB3.add (hB4 hSh hM hPrLen))))).poly_mono
      [opks.length, primUnitStep (cS + 2) maxB, advPows.length, primUnitBulk cB maxB, maxB, primUnitHeap (cH + 3) maxB]
      (q1 := 0 + (0 + (0 + (2 * nv 0 + 1)))) (q2 := 2 * nv 0 + 1)
      (s1 := 2 + (1 + (2 + ((nv 0 * (2 * nv 1 + 20) + 16) + (nv 1 + 11 * nv 2 + 28)))))
      (s2 := nv 0 * (2 * nv 1 + 20) + nv 1 + 11 * nv 2 + 52)
      (b1 := 0 + (0 + (0 + (nv 0 * (2 * nv 3 + nv 4) + (nv 3 + nv 2 * nv 4)))))
      (b2 := nv 0 * (2 * nv 3 + nv 4) + nv 3 + nv 2 * nv 4)
      (h1 := 4 + (0 + (0 + ((nv 0 * (2 * nv 5 + 20) + 12) + (nv 5 + 11 * nv 2 + 28)))))
      (h2 := nv 0 * (2 * nv 5 + 20) + nv 5 + 11 * nv 2 + 48)

private theorem evalPurePrefix_optTag {α : Type} {f : α → FVal} (res : Option α) (sRest : FStmt) (e : FEnv)
    (h9 : e 9 = optToFVal f res) :
    evalPurePrefix 3 (.seq (.getTag 10 9) (.seq (.constNat 11 1) (.seq (.natOp 9 .eq 10 11) sRest))) e {} =
      some (sRest, Function.update (Function.update (Function.update e 10 (.nat (if res.isSome then 1 else 0))) 11 (.nat 1)) 9 (.bool res.isSome),
        { steps := 3, heap := 6 }) := by
  rw [env_eq_update h9]; cases res <;> rfl

theorem eval_gdhKoskBundleOkFn
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    (ps : List (Nat × PrincipalEntry)) (spks : List ((Nat × Nat) × SpkBundleEntry))
    (opks : List ((Nat × Nat × Nat) × OpkEntry)) (advPows : List (Bytes × Bytes))
    (bundle : PreKeyBundleInput) {fuel : Nat}
    (hFuel : max ps.length (max spks.length (max opks.length advPows.length)) + 3 ≤ fuel) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel gdhKoskBundleOkFn.body
      (mkCalleeEnv [.list (ps.map fun e => prinEntryToFVal e.1 e.2),
        .list (spks.map fun e => spkEntryToFVal e.1 e.2),
        .list (opks.map fun e => opkEntryToFVal e.1 e.2),
        .list (advPows.map bytesPairToFVal), preKeyBundleToFVal bundle])
      (gdhKoskBundleOkSpec emitPrim ps spks opks advPows bundle)
      (fun ok e' c => e' 0 = .bool ok ∧
        c.q ≤ 2 * (ps.length + spks.length + opks.length) + 3 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → bundleBytesLe maxB bundle →
          (∀ e ∈ ps, e.2.ikAPk.length ≤ maxB) → (∀ e ∈ spks, e.2.spkPk.length ≤ maxB) →
          (∀ e ∈ opks, e.2.opkPk.length ≤ maxB) →
          let N := ps.length + spks.length + opks.length + 3 * advPows.length + 3
          CostLe c (2 * (ps.length + spks.length + opks.length) + 3)
            (N * (2 * primUnitStep (cS + 2) maxB + 40) + 180)
            (N * (2 * primUnitBulk cB maxB + maxB))
            (N * (2 * primUnitHeap (cH + 3) maxB + 40) + 180))) := by
  obtain ⟨f0, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (by decide : 1 ≤ 3) (Nat.le_trans (Nat.le_add_left 3 _) hFuel))
  have hfP : ps.length + 2 ≤ f0 :=
    Nat.le_of_succ_le_succ (Nat.le_trans (Nat.add_le_add_right (Nat.le_max_left _ _) 3) hFuel)
  have hfS : spks.length + 2 ≤ f0 :=
    Nat.le_of_succ_le_succ (Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) 3) hFuel)
  have hfOA : max opks.length advPows.length + 3 ≤ f0 + 1 :=
    Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) 3) hFuel
  have hfA : advPows.length + 1 ≤ f0 + 1 :=
    Nat.le_trans (Nat.add_le_add_right (Nat.le_max_right _ _) 1)
      (Nat.le_trans (Nat.add_le_add_left (by decide : 1 ≤ 3) _) hfOA)
  refine EvalOk.peel_prefix (n := 7) (cPre := { steps := 7 }) rfl ?_
  refine evalOk_seq_call (gdhFProg_get_findHonestPrin cfg S b) rfl rfl
    (eval_findHonestPrin_gdh hO hC cfg S b ps bundle.ikB hfP)
    fun res e0 c0 ⟨h0, _, hq2, hB2'⟩ => ?_
  rw [h0]
  have hB2 : ∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → bundle.ikB.length ≤ maxB →
      (∀ e ∈ ps, e.2.ikAPk.length ≤ maxB) →
      CostLe ({ steps := [0, 5].length + 2 } + c0) (2 * ps.length)
        (ps.length * (2 * primUnitStep (cS + 2) maxB + 20) + 16)
        (ps.length * (2 * primUnitBulk cB maxB + maxB))
        (ps.length * (2 * primUnitHeap (cH + 3) maxB + 20) + 12) := fun hSh hM hIk hPs =>
    let ⟨hS, hBk, hH⟩ := hB2' hSh hM hIk hPs
    (CostLe.add_call (k := 4) ⟨hq2, hS, hBk, hH⟩).mono (Nat.le_refl _) (by rw [Nat.add_assoc]) (Nat.le_refl _) (Nat.le_refl _)
  have hq2' : ({ steps := [0, 5].length + 2 } + c0).q ≤ 2 * ps.length := by rw [fcost_call_q]; exact hq2
  generalize ({ steps := [0, 5].length + 2 } + c0) = c2 at hB2 hq2' ⊢
  clear hB2' hq2; rename' hq2' => hq2
  have hCloseMov : ∀ {ok : Bool} {e5 : FEnv} {c5 : FCost}, e5 9 = .bool ok →
      c5.q ≤ 2 * (ps.length + spks.length + opks.length) + 3 →
      (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → bundleBytesLe maxB bundle →
        (∀ e ∈ ps, e.2.ikAPk.length ≤ maxB) → (∀ e ∈ spks, e.2.spkPk.length ≤ maxB) →
        (∀ e ∈ opks, e.2.opkPk.length ≤ maxB) →
        let N := ps.length + spks.length + opks.length + 3 * advPows.length + 3
        CostLe c5 (2 * (ps.length + spks.length + opks.length) + 3)
          (N * (2 * primUnitStep (cS + 2) maxB + 40) + 179)
          (N * (2 * primUnitBulk cB maxB + maxB))
          (N * (2 * primUnitHeap (cH + 3) maxB + 40) + 180)) →
      EvalOk oracleSem (gdhFProg cfg S b) (f0 + 1) (.mov 0 9) e5 (pure ok)
        (fun ok' e' cM => e' 0 = .bool ok' ∧ (c5 + cM).q ≤ 2 * (ps.length + spks.length + opks.length) + 3 ∧
          (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → bundleBytesLe maxB bundle →
            (∀ e ∈ ps, e.2.ikAPk.length ≤ maxB) → (∀ e ∈ spks, e.2.spkPk.length ≤ maxB) →
            (∀ e ∈ opks, e.2.opkPk.length ≤ maxB) →
            let N := ps.length + spks.length + opks.length + 3 * advPows.length + 3
            CostLe (c5 + cM) (2 * (ps.length + spks.length + opks.length) + 3)
              (N * (2 * primUnitStep (cS + 2) maxB + 40) + 180)
              (N * (2 * primUnitBulk cB maxB + maxB))
              (N * (2 * primUnitHeap (cH + 3) maxB + 40) + 180))) := by
    intro ok e5 c5 h59 hq5 hC5
    refine EvalOk.of_evalPureBlock (s := .mov 0 9) rfl
      ⟨by rw [Function.update_self, h59], by rw [fcost_add_q, Nat.add_zero]; exact hq5,
       fun hSh hM hBnd hPs hSpks hOpks =>
         ((hC5 hSh hM hBnd hPs hSpks hOpks).add CostLe.of_step1).mono (Nat.le_refl _)
           (by rw [Nat.add_assoc]) (Nat.le_refl _) (Nat.le_refl _)⟩
  refine EvalOk.peel_prefix (evalPurePrefix_optTag res _ _ rfl) ?_
  refine (evalOk_seq_k (eval_advFallbackStmt hO hC cfg S b advPows bundle.ikB 5 res.isSome _ ?_ ?_ ?_ ?_ hfA)
    (comp2 := fun ok1 => if !ok1 then pure false else do
      let gSpk ← isGameSpkSpec emitPrim spks bundle.spkB
      let ok2 ← if gSpk then pure true else isAdvPowRegSpec emitPrim advPows bundle.spkB
      if !ok2 then pure false else
        match bundle.opkB? with
        | none => pure true
        | some (_, opkPk) => do
            let gOpk ← isGameOpkSpec emitPrim opks opkPk
            if gOpk then pure true else isAdvPowRegSpec emitPrim advPows opkPk) ?_).conseq
    (by cases res <;> rfl) fun _ _ _ h => h
  · rfl
  · rfl
  · rfl
  · rfl
  intro ok1 e4 c4 ⟨he49, he4K, hq4, hB4⟩
  have hMovWrap : EvalOk oracleSem (gdhFProg cfg S b) (f0 + 1)
      (.ifTrue 9 (seqList [.call 9 idGdhIsGameSpk [1, 7], advFallbackStmt 7,
        .ifTrue 9 koskOpkStmt .skip]) .skip) e4
      (if !ok1 then pure false else do
        let gSpk ← isGameSpkSpec emitPrim spks bundle.spkB
        let ok2 ← if gSpk then pure true else isAdvPowRegSpec emitPrim advPows bundle.spkB
        if !ok2 then pure false else
          match bundle.opkB? with
          | none => pure true
          | some (_, opkPk) => do
              let gOpk ← isGameOpkSpec emitPrim opks opkPk
              if gOpk then pure true else isAdvPowRegSpec emitPrim advPows opkPk)
      (fun ok e5 c5 => e5 9 = .bool ok ∧
        ({ steps := 7 } + (c2 + ({ steps := 3, heap := 6 } + (c4 + c5)))).q ≤ 2 * (ps.length + spks.length + opks.length) + 3 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → bundleBytesLe maxB bundle →
          (∀ e ∈ ps, e.2.ikAPk.length ≤ maxB) → (∀ e ∈ spks, e.2.spkPk.length ≤ maxB) →
          (∀ e ∈ opks, e.2.opkPk.length ≤ maxB) →
          let N := ps.length + spks.length + opks.length + 3 * advPows.length + 3
          CostLe ({ steps := 7 } + (c2 + ({ steps := 3, heap := 6 } + (c4 + c5))))
            (2 * (ps.length + spks.length + opks.length) + 3)
            (N * (2 * primUnitStep (cS + 2) maxB + 40) + 179)
            (N * (2 * primUnitBulk cB maxB + maxB))
            (N * (2 * primUnitHeap (cH + 3) maxB + 40) + 180))) := by
    have hCombine : ∀ {c5 : FCost} (hq5 : c5.q ≤ 2 * spks.length + 2 * opks.length + 2),
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → bundleBytesLe maxB bundle →
          (∀ e ∈ spks, e.2.spkPk.length ≤ maxB) → (∀ e ∈ opks, e.2.opkPk.length ≤ maxB) →
          CostLe c5 (2 * spks.length + 2 * opks.length + 2)
            ((spks.length * (2 * primUnitStep (cS + 2) maxB + 20) + primUnitStep (cS + 2) maxB + 11 * advPows.length) +
             (opks.length * (2 * primUnitStep (cS + 2) maxB + 20) + primUnitStep (cS + 2) maxB + 11 * advPows.length) + 100)
            ((spks.length * (2 * primUnitBulk cB maxB + maxB) + primUnitBulk cB maxB + advPows.length * maxB) +
             (opks.length * (2 * primUnitBulk cB maxB + maxB) + primUnitBulk cB maxB + advPows.length * maxB))
            ((spks.length * (2 * primUnitHeap (cH + 3) maxB + 20) + primUnitHeap (cH + 3) maxB + 11 * advPows.length) +
             (opks.length * (2 * primUnitHeap (cH + 3) maxB + 20) + primUnitHeap (cH + 3) maxB + 11 * advPows.length) + 90)) →
        ({ steps := 7 } + (c2 + ({ steps := 3, heap := 6 } + (c4 + c5)))).q ≤ 2 * (ps.length + spks.length + opks.length) + 3 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → bundleBytesLe maxB bundle →
          (∀ e ∈ ps, e.2.ikAPk.length ≤ maxB) → (∀ e ∈ spks, e.2.spkPk.length ≤ maxB) →
          (∀ e ∈ opks, e.2.opkPk.length ≤ maxB) →
          let N := ps.length + spks.length + opks.length + 3 * advPows.length + 3
          CostLe ({ steps := 7 } + (c2 + ({ steps := 3, heap := 6 } + (c4 + c5))))
            (2 * (ps.length + spks.length + opks.length) + 3)
            (N * (2 * primUnitStep (cS + 2) maxB + 40) + 179)
            (N * (2 * primUnitBulk cB maxB + maxB))
            (N * (2 * primUnitHeap (cH + 3) maxB + 40) + 180)) := by
      intro c5 hq5 hB5
      refine ⟨?_, fun {maxB} hSh hM hBnd hPs hSpks hOpks => ?_⟩
      · simp only [fcost_add_q, Nat.zero_add]
        exact Nat.le_trans (Nat.add_le_add hq2 (Nat.add_le_add hq4 hq5))
          (NExpr.le_of_check [ps.length, spks.length, opks.length]
            (2 * nv 0 + (1 + (2 * nv 1 + 2 * nv 2 + 2))) (2 * (nv 0 + nv 1 + nv 2) + 3))
      · exact ((CostLe.of_stepk 7).add ((hB2 hSh hM hBnd.1 hPs).add ((CostLe.of_sh 3 6).add
          ((hB4 hSh hM hBnd.1).add (hB5 hSh hM hBnd hSpks hOpks))))).poly_mono
          [ps.length, spks.length, opks.length, advPows.length,
           primUnitStep (cS + 2) maxB, primUnitBulk cB maxB, maxB, primUnitHeap (cH + 3) maxB]
          (q1 := 0 + (2 * nv 0 + (0 + (1 + (2 * nv 1 + 2 * nv 2 + 2)))))
          (q2 := 2 * (nv 0 + nv 1 + nv 2) + 3)
          (s1 := 7 + ((nv 0 * (2 * nv 4 + 20) + 16) + (3 + ((nv 4 + 11 * nv 3 + 28) +
            ((nv 1 * (2 * nv 4 + 20) + nv 4 + 11 * nv 3) + (nv 2 * (2 * nv 4 + 20) + nv 4 + 11 * nv 3) + 100)))))
          (s2 := (nv 0 + nv 1 + nv 2 + 3 * nv 3 + 3) * (2 * nv 4 + 40) + 179)
          (b1 := 0 + (nv 0 * (2 * nv 5 + nv 6) + (0 + ((nv 5 + nv 3 * nv 6) +
            ((nv 1 * (2 * nv 5 + nv 6) + nv 5 + nv 3 * nv 6) + (nv 2 * (2 * nv 5 + nv 6) + nv 5 + nv 3 * nv 6))))))
          (b2 := (nv 0 + nv 1 + nv 2 + 3 * nv 3 + 3) * (2 * nv 5 + nv 6))
          (h1 := 0 + ((nv 0 * (2 * nv 7 + 20) + 12) + (6 + ((nv 7 + 11 * nv 3 + 28) +
            ((nv 1 * (2 * nv 7 + 20) + nv 7 + 11 * nv 3) + (nv 2 * (2 * nv 7 + 20) + nv 7 + 11 * nv 3) + 90)))))
          (h2 := (nv 0 + nv 1 + nv 2 + 3 * nv 3 + 3) * (2 * nv 7 + 40) + 180)
    cases ok1 with
    | false =>
      refine EvalOk.ifTrue_false he49 (EvalOk.of_evalPureBlock (s := .skip) rfl ?_)
      have ⟨hqT, hCT⟩ := hCombine (c5 := { steps := 1 } + {}) (Nat.zero_le _) fun _ _ _ _ _ =>
        ⟨Nat.zero_le _, Nat.le_trans (by decide : 1 ≤ 100) (Nat.le_add_left 100 _), Nat.zero_le _, Nat.zero_le _⟩
      exact ⟨he49, hqT, hCT⟩
    | true =>
      refine EvalOk.ifTrue_true he49 ?_
      have hGS : EvalOk oracleSem (gdhFProg cfg S b) (f0 + 1) (.call 9 idGdhIsGameSpk [1, 7]) e4
          (isGameSpkSpec emitPrim spks bundle.spkB)
          (fun gSpk e5 c5 => e5 = Function.update e4 9 (.bool gSpk) ∧ c5.q ≤ 2 * spks.length ∧
            (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → bundle.spkB.length ≤ maxB →
              (∀ e ∈ spks, e.2.spkPk.length ≤ maxB) →
              CostLe c5 (2 * spks.length) (spks.length * (2 * primUnitStep (cS + 2) maxB + 20) + 16)
                (spks.length * (2 * primUnitBulk cB maxB + maxB))
                (spks.length * (2 * primUnitHeap (cH + 3) maxB + 20) + 12))) := by
        refine EvalOk.call (gdhFProg_get_isGameSpk cfg S b) rfl ?_
        rw [List.map_cons, List.map_cons, List.map_nil, he4K 1 (by decide) (by decide), he4K 7 (by decide) (by decide)]
        refine (eval_isGameSpk_gdh hO hC cfg S b spks bundle.spkB hfS).conseq rfl
          fun gSpk _ c0 ⟨h0, hq, hB⟩ => ⟨by rw [h0], by rw [fcost_call_q]; exact hq, fun hSh hM hSpk hSpks =>
            let ⟨hS, hBk, hH⟩ := hB hSh hM hSpk hSpks
            (CostLe.add_call (k := 4) ⟨hq, hS, hBk, hH⟩).mono (Nat.le_refl _) (by rw [Nat.add_assoc]) (Nat.le_refl _) (Nat.le_refl _)⟩
      refine evalOk_seq_k hGS fun gSpk e5 c5 ⟨he5, hq5, hB5⟩ => ?_
      refine (evalOk_seq_k (eval_advFallbackStmt hO hC cfg S b advPows bundle.spkB 7 gSpk e5
        (by rw [he5, Function.update_of_ne (by decide), he4K 3 (by decide) (by decide)]; rfl)
        (by rw [he5, Function.update_of_ne (by decide), he4K 7 (by decide) (by decide)]; rfl)
        (by rw [he5, Function.update_self])
        (by rw [he5, Function.update_of_ne (by decide), he4K 11 (by decide) (by decide)]; rfl) hfA)
        (comp2 := fun ok2 => if !ok2 then pure false else
          match bundle.opkB? with
          | none => pure true
          | some (_, opkPk) => do
              let gOpk ← isGameOpkSpec emitPrim opks opkPk
              if gOpk then pure true else isAdvPowRegSpec emitPrim advPows opkPk) ?_).conseq
        (by cases gSpk <;> rfl) fun _ _ _ h => h
      intro ok2 e6 c6 ⟨he69, he6K, hq6, hB6⟩
      have hSub := fun {c7 : FCost} (hq7 : c7.q ≤ 2 * opks.length + 1)
          (hB7 : ∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
            (∀ p, bundle.opkB? = some p → p.2.length ≤ maxB) → (∀ e ∈ opks, e.2.opkPk.length ≤ maxB) →
            CostLe c7 (2 * opks.length + 1)
              (opks.length * (2 * primUnitStep (cS + 2) maxB + 20) + primUnitStep (cS + 2) maxB + 11 * advPows.length + 53)
              (opks.length * (2 * primUnitBulk cB maxB + maxB) + primUnitBulk cB maxB + advPows.length * maxB)
              (opks.length * (2 * primUnitHeap (cH + 3) maxB + 20) + primUnitHeap (cH + 3) maxB + 11 * advPows.length + 48)) =>
        hCombine (c5 := { steps := 1 } + (c5 + (c6 + c7)))
          (by simp only [fcost_add_q, Nat.zero_add]
              exact Nat.le_trans (Nat.add_le_add hq5 (Nat.add_le_add hq6 hq7))
                (NExpr.le_of_check [spks.length, opks.length] (2 * nv 0 + (1 + (2 * nv 1 + 1))) (2 * nv 0 + 2 * nv 1 + 2)))
          fun {maxB} hSh hM hBnd hSpks hOpks =>
            (CostLe.of_step1.add ((hB5 hSh hM hBnd.2.1 hSpks).add
              ((hB6 hSh hM hBnd.2.1).add (hB7 hSh hM hBnd.2.2.2.1 hOpks)))).poly_mono
              [spks.length, opks.length, advPows.length,
               primUnitStep (cS + 2) maxB, primUnitBulk cB maxB, maxB, primUnitHeap (cH + 3) maxB]
              (q1 := 0 + (2 * nv 0 + (1 + (2 * nv 1 + 1)))) (q2 := 2 * nv 0 + 2 * nv 1 + 2)
              (s1 := 1 + ((nv 0 * (2 * nv 3 + 20) + 16) + ((nv 3 + 11 * nv 2 + 28) + (nv 1 * (2 * nv 3 + 20) + nv 3 + 11 * nv 2 + 53))))
              (s2 := (nv 0 * (2 * nv 3 + 20) + nv 3 + 11 * nv 2) + (nv 1 * (2 * nv 3 + 20) + nv 3 + 11 * nv 2) + 100)
              (b1 := 0 + (nv 0 * (2 * nv 4 + nv 5) + ((nv 4 + nv 2 * nv 5) + (nv 1 * (2 * nv 4 + nv 5) + nv 4 + nv 2 * nv 5))))
              (b2 := (nv 0 * (2 * nv 4 + nv 5) + nv 4 + nv 2 * nv 5) + (nv 1 * (2 * nv 4 + nv 5) + nv 4 + nv 2 * nv 5))
              (h1 := 0 + ((nv 0 * (2 * nv 6 + 20) + 12) + ((nv 6 + 11 * nv 2 + 28) + (nv 1 * (2 * nv 6 + 20) + nv 6 + 11 * nv 2 + 48))))
              (h2 := (nv 0 * (2 * nv 6 + 20) + nv 6 + 11 * nv 2) + (nv 1 * (2 * nv 6 + 20) + nv 6 + 11 * nv 2) + 90)
      cases ok2 with
      | false =>
        refine EvalOk.ifTrue_false he69 (EvalOk.of_evalPureBlock (s := .skip) rfl ?_)
        have ⟨hqT, hCT⟩ := hSub (c7 := { steps := 1 } + {}) (Nat.zero_le _) fun _ _ _ _ =>
          ⟨Nat.zero_le _, Nat.le_trans (by decide : 1 ≤ 53) (Nat.le_add_left 53 _), Nat.zero_le _, Nat.zero_le _⟩
        exact ⟨he69, hqT, hCT⟩
      | true =>
        refine EvalOk.ifTrue_true he69 ?_
        refine (eval_koskOpkStmt hO hC cfg S b opks advPows bundle.opkB? e6
          (by rw [he6K 2 (by decide) (by decide), he5, Function.update_of_ne (by decide), he4K 2 (by decide) (by decide)]; rfl)
          (by rw [he6K 3 (by decide) (by decide), he5, Function.update_of_ne (by decide), he4K 3 (by decide) (by decide)]; rfl)
          (by rw [he6K 8 (by decide) (by decide), he5, Function.update_of_ne (by decide), he4K 8 (by decide) (by decide)]; rfl)
          he69
          (by rw [he6K 11 (by decide) (by decide), he5, Function.update_of_ne (by decide), he4K 11 (by decide) (by decide)]; rfl)
          hfOA).conseq rfl fun ok e7 c7 ⟨h79, hq7, hB7⟩ => ?_
        have ⟨hqT, hCT⟩ := hSub (c7 := { steps := 1 } + c7) (by rw [fcost_call_q]; exact hq7)
          fun hSh hM hOpB hOpks => (CostLe.of_step1.add (hB7 hSh hM hOpB hOpks)).mono
            (by rw [Nat.zero_add]) (by rw [Nat.add_comm 1, Nat.add_assoc]) (by rw [Nat.zero_add]) (by rw [Nat.zero_add])
        exact ⟨h79, hqT, hCT⟩
  refine (evalOk_seq_k hMovWrap fun ok e5 c5 ⟨h59, hq5, hC5⟩ =>
    (hCloseMov h59 hq5 hC5).conseq rfl fun _ _ _ h => by
      simpa only [FunVM.Syntax.FCost.add_assoc] using h).conseq (by simp only [bind_pure]) fun _ _ _ h => h

/-! ### `55` `lookupSpkSkFn` -/

@[expose] def lookupSpkLoopSpec (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (wTarget : Bytes) : List ((Nat × Nat) × SpkBundleEntry) → OracleComp (unifSpec + W) (Option Bytes)
  | [] => pure none
  | (_, b) :: rest => do
      let wb ← emitPrim (.pow8 b.spkPk)
      if wb == wTarget then pure (some b.spkSk) else lookupSpkLoopSpec emitPrim wTarget rest

@[expose] def lookupSpkSkSpec (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (spks : List ((Nat × Nat) × SpkBundleEntry)) (advPows : List (Bytes × Bytes)) (spkPk : Bytes) :
    OracleComp (unifSpec + W) Bytes := do
  let w ← emitPrim (.pow8 spkPk)
  match ← lookupSpkLoopSpec emitPrim w spks with
  | some sk => pure sk
  | none =>
    match advPows.find? fun p => p.2 == w with
    | some (sk, _) => pure sk
    | none => pure []

private def lookupSpkBody : FStmt :=
  seqList [.head 7 4, .tail 4 4, .getField 8 7 3,
    .call 9 (cryptoBaseId + idPrimPow8) [8], .bytesEq 10 9 3,
    .ifTrue 10 (seqList [.getField 8 7 2, .mkTag 6 1 8, .constBool 5 false])
      (seqList [.isNil 5 4, .boolNot 5 5])]

private theorem eval_lookupSpkLoop
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget) (wTarget : Bytes) (advVal : FVal) :
    ∀ (xs : List ((Nat × Nat) × SpkBundleEntry)) (env : FEnv) (fuel : Nat),
      xs.length + 1 ≤ fuel → env 1 = advVal → env 3 = .bytes wTarget →
      env 4 = .list (xs.map fun e => spkEntryToFVal e.1 e.2) →
      env 5 = .bool (!xs.isEmpty) → env 6 = .tagged 0 .unit →
      EvalOk oracleSem (gdhFProg cfg S b) fuel (.whileTrue 5 lookupSpkBody) env
        (lookupSpkLoopSpec emitPrim wTarget xs)
        (fun res e' c => e' 1 = advVal ∧ e' 3 = .bytes wTarget ∧
          e' 6 = optToFVal FVal.bytes res ∧ (∀ sk, res = some sk → ∃ e ∈ xs, e.2.spkSk = sk) ∧
          c.q ≤ xs.length ∧
          (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → wTarget.length ≤ maxB →
            (∀ e ∈ xs, e.2.spkPk.length ≤ maxB) →
            CostLe c xs.length (xs.length * (primUnitStep (cS + 2) maxB + 16) + 2)
              (xs.length * (primUnitBulk cB maxB + maxB))
              (xs.length * (primUnitHeap (cH + 3) maxB + 12))))
  | [], env, fuel, _, h1, h3, _, h5, h6 =>
    EvalOk.whileTrue_false (by simp only [List.isEmpty_nil, Bool.not_true] at h5; exact h5)
      ⟨h1, h3, h6, (fun _ h => nomatch h), Nat.le_refl 0,
       fun _ _ _ _ => ⟨Nat.le_refl 0, Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_add_left 2 _), Nat.zero_le _, Nat.zero_le _⟩⟩
  | hd :: tl, env, fuel, hFuel, h1, h3, h4, h5, h6 => by
    obtain ⟨f0, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) hFuel)
    have hf0 : tl.length + 1 ≤ f0 := Nat.le_of_succ_le_succ hFuel
    have hf0Pos : 1 ≤ f0 := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) hf0
    have hStepBody : EvalOk oracleSem (gdhFProg cfg S b) f0 lookupSpkBody env
        (emitPrim (.pow8 hd.2.spkPk))
        (fun wb e2 c2 => e2 1 = advVal ∧ e2 3 = .bytes wTarget ∧
          e2 4 = .list (tl.map fun e => spkEntryToFVal e.1 e.2) ∧
          (wb = wTarget → e2 5 = .bool false ∧ e2 6 = .tagged 1 (.bytes hd.2.spkSk)) ∧
          (wb ≠ wTarget → e2 5 = .bool (!tl.isEmpty) ∧ e2 6 = .tagged 0 .unit) ∧
          c2.q ≤ 1 ∧ (∀ {maxB : Nat}, 2 ^ 17 ≤ maxB → hd.2.spkPk.length ≤ maxB → wTarget.length ≤ maxB →
            CostLe c2 1 (primUnitStep (cS + 2) maxB + 14) (primUnitBulk cB maxB + maxB)
              (primUnitHeap (cH + 3) maxB + 12))) := by
      have hE := env_patch (env_patch (env_patch (env_patch rfl h1) h3) h4) h6
      refine EvalOk.peel_prefix (n := 3) (cPre := { steps := 3 }) (by rw [hE]; rfl) ?_
      refine (evalOk_seq_k (eval_call_pow8_core hO hC cfg S b hf0Pos rfl) fun wb e2 c2 ⟨he2, _, hq2, hB2⟩ => ?_).conseq
        (bind_pure _) fun _ _ _ h => h
      subst he2
      by_cases hEq : wb = wTarget
      · refine EvalOk.of_evalPureBlock (evalPureBlock_seq (evalPureBlock_bytesEq rfl rfl)
          (evalPureBlock_ifTrue_true (by rw [Function.update_self, decide_eq_true hEq]) rfl))
          ⟨rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun hNe => absurd hEq hNe,
            by simp only [fcost_add_q, Nat.zero_add, Nat.add_zero]; exact hq2,
            fun {maxB} hM hPk hW => by
              have hEqC : CostLe ({ steps := 1, bulk := min wb.length wTarget.length, heap := 2 } +
                  ({ steps := 1 } + ({ steps := 1 } + ({ steps := 1, heap := 3 } + { steps := 1, heap := 2 }))))
                  0 6 maxB 8 :=
                ⟨by simp only [fcost_add_q]; decide, by simp only [fcost_add_steps]; decide,
                 by simp only [fcost_add_bulk, Nat.add_zero]; exact Nat.le_trans (Nat.min_le_right _ _) hW,
                 by simp only [fcost_add_heap]; decide⟩
              exact ((CostLe.of_stepk 3).add ((hB2 hM hPk).add hEqC)).poly_mono
                [primUnitStep (cS + 2) maxB, primUnitBulk cB maxB, maxB, primUnitHeap (cH + 3) maxB]
                (q1 := 0 + (1 + 0)) (q2 := 1) (s1 := 3 + (nv 0 + 4 + 6)) (s2 := nv 0 + 14)
                (b1 := 0 + (nv 1 + nv 2)) (b2 := nv 1 + nv 2) (h1 := 0 + (nv 3 + 8)) (h2 := nv 3 + 12)⟩
      · refine EvalOk.of_evalPureBlock (evalPureBlock_seq (evalPureBlock_bytesEq rfl rfl)
          (evalPureBlock_ifTrue_false (by rw [Function.update_self, decide_eq_false hEq]) rfl))
          ⟨rfl, rfl, rfl, fun hE => absurd hE hEq,
            fun _ => ⟨by simp only [List.isEmpty_map]; rfl, rfl⟩,
            by simp only [fcost_add_q, Nat.zero_add, Nat.add_zero]; exact hq2,
            fun {maxB} hM hPk hW => by
              have hEqC : CostLe ({ steps := 1, bulk := min wb.length wTarget.length, heap := 2 } +
                  ({ steps := 1 } + ({ steps := 1, heap := 2 } + { steps := 1, heap := 2 })))
                  0 6 maxB 8 :=
                ⟨by simp only [fcost_add_q]; decide, by simp only [fcost_add_steps]; decide,
                 by simp only [fcost_add_bulk, Nat.add_zero]; exact Nat.le_trans (Nat.min_le_right _ _) hW,
                 by simp only [fcost_add_heap]; decide⟩
              exact ((CostLe.of_stepk 3).add ((hB2 hM hPk).add hEqC)).poly_mono
                [primUnitStep (cS + 2) maxB, primUnitBulk cB maxB, maxB, primUnitHeap (cH + 3) maxB]
                (q1 := 0 + (1 + 0)) (q2 := 1) (s1 := 3 + (nv 0 + 4 + 6)) (s2 := nv 0 + 14)
                (b1 := 0 + (nv 1 + nv 2)) (b2 := nv 1 + nv 2) (h1 := 0 + (nv 3 + 8)) (h2 := nv 3 + 12)⟩
    refine evalOk_whileTrue_k h5 hStepBody fun wb e2 c2 ⟨he21, he23, he24, hT, hF, hq2, hB2⟩ => ?_
    by_cases hEq : wb = wTarget
    · simp only [beq_iff_eq.mpr hEq, ↓reduceIte]
      refine EvalOk.whileTrue_false (hT hEq).1
        ⟨he21, he23, (hT hEq).2, (fun sk hsk => ⟨hd, List.Mem.head _, Option.some.inj hsk⟩),
         by simp only [fcost_add_q, Nat.zero_add, List.length_cons]; exact Nat.le_trans hq2 (Nat.le_add_left 1 _),
         fun {maxB} _ hM hW hAll =>
           ((CostLe.of_step1.add (hB2 hM (hAll hd (List.Mem.head _)) hW)).add CostLe.of_step1).poly_mono
             [tl.length, primUnitStep (cS + 2) maxB, primUnitBulk cB maxB, maxB, primUnitHeap (cH + 3) maxB]
             (q1 := 0 + 1 + 0) (q2 := nv 0 + 1)
             (s1 := 1 + (nv 1 + 14) + 1) (s2 := (nv 0 + 1) * (nv 1 + 16) + 2)
             (b1 := 0 + (nv 2 + nv 3) + 0) (b2 := (nv 0 + 1) * (nv 2 + nv 3))
             (h1 := 0 + (nv 4 + 12) + 0) (h2 := (nv 0 + 1) * (nv 4 + 12))⟩
    · simp only [beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte]
      refine (eval_lookupSpkLoop hO hC cfg S b wTarget advVal tl e2 f0 hf0 he21 he23 he24 (hF hEq).1 (hF hEq).2).conseq rfl ?_
      intro res e' c3 ⟨h1', h3', h6', hMem, hq3, hB3⟩
      refine ⟨h1', h3', h6', fun sk hsk => let ⟨e, he, hEqE⟩ := hMem sk hsk; ⟨e, List.Mem.tail _ he, hEqE⟩,
        by simp only [fcost_add_q, Nat.zero_add, List.length_cons, Nat.add_comm tl.length 1]; exact Nat.add_le_add hq2 hq3,
        fun {maxB} hSh hM hW hAll =>
          ((CostLe.of_step1.add (hB2 hM (hAll hd (List.Mem.head _)) hW)).add
            (hB3 hSh hM hW fun e he => hAll e (List.Mem.tail _ he))).poly_mono
            [tl.length, primUnitStep (cS + 2) maxB, primUnitBulk cB maxB, maxB, primUnitHeap (cH + 3) maxB]
            (q1 := 0 + 1 + nv 0) (q2 := nv 0 + 1)
            (s1 := 1 + (nv 1 + 14) + (nv 0 * (nv 1 + 16) + 2)) (s2 := (nv 0 + 1) * (nv 1 + 16) + 2)
            (b1 := 0 + (nv 2 + nv 3) + nv 0 * (nv 2 + nv 3)) (b2 := (nv 0 + 1) * (nv 2 + nv 3))
            (h1 := 0 + (nv 4 + 12) + nv 0 * (nv 4 + 12)) (h2 := (nv 0 + 1) * (nv 4 + 12))⟩

theorem eval_lookupSpkSkFn
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    (spks : List ((Nat × Nat) × SpkBundleEntry)) (advPows : List (Bytes × Bytes)) (spkPk : Bytes)
    {fuel : Nat} (hFuel : max spks.length advPows.length + 2 ≤ fuel) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel lookupSpkSkFn.body
      (mkCalleeEnv [.list (spks.map fun e => spkEntryToFVal e.1 e.2),
        .list (advPows.map bytesPairToFVal), .bytes spkPk])
      (lookupSpkSkSpec emitPrim spks advPows spkPk)
      (fun sk e' c => e' 0 = .bytes sk ∧
        (sk = [] ∨ (∃ e ∈ spks, e.2.spkSk = sk) ∨ (∃ p ∈ advPows, p.1 = sk)) ∧
        c.q ≤ spks.length + 1 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → spkPk.length ≤ maxB →
          (∀ e ∈ spks, e.2.spkPk.length ≤ maxB) →
          CostLe c (spks.length + 1)
            ((spks.length + 1) * (primUnitStep (cS + 2) maxB + 16) + 11 * advPows.length + 40)
            ((spks.length + 1) * (primUnitBulk cB maxB + maxB) + advPows.length * maxB)
            ((spks.length + 1) * (primUnitHeap (cH + 3) maxB + 12) + 11 * advPows.length + 36))) := by
  obtain ⟨f0, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_trans (Nat.le_add_left 2 _) hFuel))
  have hfS : spks.length + 1 ≤ f0 + 1 :=
    Nat.le_trans (Nat.add_le_add_right (Nat.le_max_left _ _) 1)
      (Nat.le_trans (Nat.add_le_add_left (by decide : 1 ≤ 2) _) hFuel)
  have hfA : advPows.length ≤ f0 :=
    Nat.le_of_succ_le_succ (Nat.le_trans (Nat.add_le_add_right (Nat.le_max_right _ _) 1)
      (Nat.le_trans (Nat.add_le_add_left (by decide : 1 ≤ 2) _) hFuel))
  refine evalOk_seq_k (eval_call_pow8_core hO hC cfg S b (Nat.succ_le_succ (Nat.zero_le f0)) rfl) ?_
  intro w e1 c1 ⟨he1, hSup, hq1, hB1⟩
  subst he1
  refine EvalOk.peel_prefix (n := 5) (cPre := { steps := 5, heap := 8 }) rfl ?_
  refine evalOk_seq_k (eval_lookupSpkLoop hO hC cfg S b w (.list (advPows.map bytesPairToFVal)) spks _ (f0 + 1) hfS
    rfl rfl rfl (by simp only [List.isEmpty_map]; rfl) rfl) ?_
  intro res e3 c3 ⟨he31, he33, he36, hMem, hq3, hB3⟩
  have hFinal : ∀ {cTail : FCost}, cTail.q = 0 →
      (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → w.length ≤ maxB →
        CostLe cTail 0 (11 * advPows.length + 24) (advPows.length * maxB) (11 * advPows.length + 24)) →
      (c1 + ({ steps := 5, heap := 8 } + (c3 + cTail))).q ≤ spks.length + 1 ∧
      (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → spkPk.length ≤ maxB →
        (∀ e ∈ spks, e.2.spkPk.length ≤ maxB) →
        CostLe (c1 + ({ steps := 5, heap := 8 } + (c3 + cTail))) (spks.length + 1)
          ((spks.length + 1) * (primUnitStep (cS + 2) maxB + 16) + 11 * advPows.length + 40)
          ((spks.length + 1) * (primUnitBulk cB maxB + maxB) + advPows.length * maxB)
          ((spks.length + 1) * (primUnitHeap (cH + 3) maxB + 12) + 11 * advPows.length + 36)) := by
    intro cTail hqT hCT
    refine ⟨by simp only [fcost_add_q, hqT, Nat.zero_add, Nat.add_zero, Nat.add_comm spks.length 1]; exact Nat.add_le_add hq1 hq3,
      fun {maxB} hSh hM hPk hAll => ?_⟩
    have hwLen := len14_le_maxB (shortAns_pow8_len (hSh (.pow8 spkPk) w hSup)) hM
    exact ((hB1 hM hPk).add ((CostLe.of_sh 5 8).add ((hB3 hSh hM hwLen hAll).add (hCT hSh hM hwLen)))).poly_mono
      [spks.length, advPows.length, primUnitStep (cS + 2) maxB, primUnitBulk cB maxB, maxB, primUnitHeap (cH + 3) maxB]
      (q1 := 1 + (0 + (nv 0 + 0))) (q2 := nv 0 + 1)
      (s1 := (nv 2 + 4) + (5 + ((nv 0 * (nv 2 + 16) + 2) + (11 * nv 1 + 24))))
      (s2 := (nv 0 + 1) * (nv 2 + 16) + 11 * nv 1 + 40)
      (b1 := nv 3 + (0 + (nv 0 * (nv 3 + nv 4) + nv 1 * nv 4)))
      (b2 := (nv 0 + 1) * (nv 3 + nv 4) + nv 1 * nv 4)
      (h1 := nv 5 + (8 + (nv 0 * (nv 5 + 12) + (11 * nv 1 + 24))))
      (h2 := (nv 0 + 1) * (nv 5 + 12) + 11 * nv 1 + 36)
  cases res with
  | some sk =>
    have ⟨hqF, hCF⟩ := hFinal (cTail := { steps := 5, heap := 6 }) rfl fun _ _ _ =>
      ⟨Nat.le_refl 0, Nat.le_trans (by decide : 5 ≤ 24) (Nat.le_add_left 24 _),
       Nat.zero_le _, Nat.le_trans (by decide : 6 ≤ 24) (Nat.le_add_left 24 _)⟩
    exact EvalOk.of_evalPureBlock (c := { steps := 5, heap := 6 }) (by rw [env_eq_update he36]; rfl)
      ⟨rfl, Or.inr (Or.inl (hMem sk rfl)), hqF, hCF⟩
  | none =>
    have hE3 := env_patch (env_patch (env_patch rfl he31) he33) he36
    refine EvalOk.peel_prefix (n := 3) (cPre := { steps := 3, heap := 6 }) (by rw [hE3]; rfl) ?_
    refine EvalOk.ifTrue_false rfl ?_
    rcases eval_findSkByPowFn (oracleSem := oracleSem) (p := gdhFProg cfg S b) advPows w hfA with ⟨e0, c0, hFind, h0, hc0⟩
    refine evalOk_seq_call_pure (gdhFProg_get_findSkByPow cfg S b) rfl hFind ?_
    rw [h0]
    cases hAdv : advPows.find? fun p => p.2 == w with
    | none =>
      have ⟨hqF, hCF⟩ := hFinal (cTail := { steps := 3, heap := 6 } + ({ steps := 1 } + (({ steps := 4 } + c0) + { steps := 4, heap := 6 })))
        (by simp only [fcost_add_q, CostLe.q_eq_zero hc0]) fun {maxB} _ _ hwLen =>
          ((CostLe.of_sh 3 6).add (CostLe.of_step1.add ((CostLe.of_stepk 4 |>.add
            (hc0.mono (Nat.le_refl 0) (Nat.le_refl _) (Nat.mul_le_mul_left _ hwLen) (Nat.le_refl _))).add (CostLe.of_sh 4 6)))).poly_mono
            [advPows.length, maxB]
            (q1 := 0 + (0 + (0 + 0 + 0))) (q2 := 0)
            (s1 := 3 + (1 + (4 + (11 * nv 0 + 10) + 4))) (s2 := 11 * nv 0 + 24)
            (b1 := 0 + (0 + (0 + nv 0 * nv 1 + 0))) (b2 := nv 0 * nv 1)
            (h1 := 6 + (0 + (0 + (11 * nv 0 + 10) + 6))) (h2 := 11 * nv 0 + 24)
      exact EvalOk.of_evalPureBlock (c := { steps := 4, heap := 6 }) rfl ⟨rfl, Or.inl rfl, hqF, hCF⟩
    | some pr =>
      have ⟨hqF, hCF⟩ := hFinal (cTail := { steps := 3, heap := 6 } + ({ steps := 1 } + (({ steps := 4 } + c0) + { steps := 4, heap := 4 })))
        (by simp only [fcost_add_q, CostLe.q_eq_zero hc0]) fun {maxB} _ _ hwLen =>
          ((CostLe.of_sh 3 6).add (CostLe.of_step1.add ((CostLe.of_stepk 4 |>.add
            (hc0.mono (Nat.le_refl 0) (Nat.le_refl _) (Nat.mul_le_mul_left _ hwLen) (Nat.le_refl _))).add (CostLe.of_sh 4 4)))).poly_mono
            [advPows.length, maxB]
            (q1 := 0 + (0 + (0 + 0 + 0))) (q2 := 0)
            (s1 := 3 + (1 + (4 + (11 * nv 0 + 10) + 4))) (s2 := 11 * nv 0 + 24)
            (b1 := 0 + (0 + (0 + nv 0 * nv 1 + 0))) (b2 := nv 0 * nv 1)
            (h1 := 6 + (0 + (0 + (11 * nv 0 + 10) + 4))) (h2 := 11 * nv 0 + 24)
      exact EvalOk.of_evalPureBlock (c := { steps := 4, heap := 4 }) rfl
        ⟨rfl, Or.inr (Or.inr ⟨pr, List.mem_of_find?_eq_some hAdv, rfl⟩), hqF, hCF⟩

end OracleHelpers

end

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalCoreHelpers
