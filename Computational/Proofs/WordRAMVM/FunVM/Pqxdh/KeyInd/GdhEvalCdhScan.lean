/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalPatchHelpers -- proof-setup: allow-public-import
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalKeyHandlers

/-!
# Evaluation Proofs for GDH CDH-Scan Helpers (`61..63`)

Proves `EvalOk` with exact `Nat` step/bulk/query/heap bounds for:
* `61` `spkPowsFn` (`spkPowsSpec`, `q ≤ spks.length`)
* `62` `findDdhCandFn` (`findDdhCandSpec`, `q ≤ cands.length`)
* `63` `scanInitDh1Fn` (`scanInitDh1Spec`, `q ≤ 3 * sessions.length`)
-/

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalCdhScan

public section

open _root_.SignalPqxdh (Bytes DdhQuery KeyIndInitiatorEntry PrimQuery QueryBudget Setup SigQuery
  SpkBundleEntry primSpec)
open _root_.SignalPqxdh.Security.FgGapDh (lookupSpkSkFromPows)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FCost FEnv FStmt FVal OracleHandler mkCalleeEnv)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Avl (seqList)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (bytesPairToFVal idPrimPow8 idPrimX25519
  optToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib (HandlesSigDdhOracle guardDdhSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg (cryptoBaseId)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase (EvalOk initSessToFVal
  shortAns_pow8_len shortAns_x25519_len spkEntryToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPureHelpers (eval_revListFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers (EmitShort fcost_add_q
  primCap_pow8_le primCap_x25519_le primUnitBulk primUnitHeap primUnitStep)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhProg (GdhCfg findDdhCandFn gdhFProg
  idFindSkByPow idGdhGuardDdh idGdhRevList scanInitDh1Fn spkPowsFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalBase (SigDdhCostBounded env_patch
  evalOk_seq_call_pure evalOk_seq_k evalOk_whileTrue_k gdhFProg_get_findSkByPow
  gdhFProg_get_revList nv)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalCoreHelpers (CostLe
  eval_findSkByPowFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalPatchHelpers (eval_call_guardDdh
  eval_call_prim)

section CdhScanHelpers

variable {ι : Type} {W : OracleSpec ι}
  {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
  {emitSig : (q : SigQuery) → OracleComp (unifSpec + W) Bytes}
  {emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool}
  {oracleSem : OracleHandler W} {qCostPrim qCostSig qCostDdh} {cS cB cH : Nat}

theorem fcost_add_assoc (a b c : FCost) : a + b + c = a + (b + c) := by
  cases a; cases b; cases c
  change FCost.mk _ _ _ _ = FCost.mk _ _ _ _
  congr 1 <;> exact Nat.add_assoc _ _ _

theorem le_add_left_of_ac {x a b c : Nat} (h : x = b + a) (hle : b ≤ c) : x ≤ c + a := by
  rw [h]; exact Nat.add_le_add_right hle a

/-! ## 1. `61` `spkPowsFn` -/

/-- Monadic specification matching `spkPowsFn` (`61`) and `spkPowsGdh`. -/
@[expose] def spkPowsSpec
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)) :
    List ((Nat × Nat) × SpkBundleEntry) → OracleComp (unifSpec + W) (List (Bytes × Bytes))
  | [] => pure []
  | (_, b) :: xs => do
    let w ← emitPrim (.pow8 b.spkPk)
    let rest ← spkPowsSpec emitPrim xs
    pure ((b.spkSk, w) :: rest)

private def spkPowsAccSpec
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (acc : List (Bytes × Bytes)) :
    List ((Nat × Nat) × SpkBundleEntry) → OracleComp (unifSpec + W) (List (Bytes × Bytes))
  | [] => pure acc
  | (_, b) :: xs => do
    let w ← emitPrim (.pow8 b.spkPk)
    spkPowsAccSpec emitPrim ((b.spkSk, w) :: acc) xs

private theorem spkPowsAccSpec_reverse
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)) :
    ∀ (xs : List ((Nat × Nat) × SpkBundleEntry)) (acc : List (Bytes × Bytes)),
      (do let r ← spkPowsAccSpec emitPrim acc xs; pure r.reverse) =
      (do let r ← spkPowsSpec emitPrim xs; pure (acc.reverse ++ r))
  | [], acc => by simp only [spkPowsAccSpec, spkPowsSpec, pure_bind, List.append_nil]
  | (_, b) :: xs, acc => by
    simp only [spkPowsAccSpec, spkPowsSpec, bind_assoc]
    congr 1; funext w
    rw [spkPowsAccSpec_reverse emitPrim xs ((b.spkSk, w) :: acc)]
    simp only [pure_bind, List.reverse_cons, List.append_assoc, List.singleton_append]

private def spkPowsBody : FStmt :=
  seqList [.head 4 1, .tail 1 1, .getField 5 4 3, .call 5 (cryptoBaseId + idPrimPow8) [5],
    .getField 6 4 2, .mkTuple 5 [6, 5], .mkCons 2 5 2, .isNil 3 1, .boolNot 3 3]

private theorem eval_spkPows_loop
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget) :
    ∀ (xs : List ((Nat × Nat) × SpkBundleEntry)) (acc : List (Bytes × Bytes))
      (env : FEnv) (fuel : Nat),
      xs.length + 1 ≤ fuel →
      env 1 = .list (xs.map fun e => spkEntryToFVal e.1 e.2) →
      env 2 = .list (acc.map bytesPairToFVal) →
      env 3 = .bool (!xs.isEmpty) →
      EvalOk oracleSem (gdhFProg cfg S b) fuel (.whileTrue 3 spkPowsBody) env
        (spkPowsAccSpec emitPrim acc xs)
        (fun res e' c => e' 2 = .list (res.map bytesPairToFVal) ∧
          res.length = xs.length + acc.length ∧ c.q ≤ xs.length ∧
          (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
            (∀ p ∈ acc, p.1.length ≤ maxB ∧ p.2.length ≤ 2 ^ 14) →
            (∀ e ∈ xs, e.2.spkSk.length ≤ maxB) →
            ∀ p ∈ res, p.1.length ≤ maxB ∧ p.2.length ≤ 2 ^ 14) ∧
          (∀ {maxB : Nat}, 2 ^ 17 ≤ maxB → (∀ e ∈ xs, e.2.spkPk.length ≤ maxB) →
            CostLe c xs.length
              (xs.length * (primUnitStep (cS + 2) maxB + 14) + 1)
              (xs.length * primUnitBulk cB maxB)
              (xs.length * (primUnitHeap (cH + 3) maxB + 12))))
  | [], acc, env, fuel, _, _, h2, h3 => by
    simp only [List.isEmpty_nil] at h3
    exact EvalOk.whileTrue_false h3 ⟨h2, by simp only [List.length_nil, Nat.zero_add],
      Nat.le_refl 0, fun _ _ hAcc _ => hAcc, fun _ _ => by
      simp only [List.length_nil, Nat.zero_mul, Nat.zero_add]
      exact ⟨Nat.le_refl 0, Nat.le_refl 1, Nat.le_refl 0, Nat.le_refl 0⟩⟩
  | hd :: tl, acc, env, fuel, hFuel, h1, h2, h3 => by
    obtain ⟨f0, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 1 _) hFuel)
    have hfTl : tl.length + 1 ≤ f0 := Nat.le_of_succ_le_succ hFuel
    have hf1 : 1 ≤ f0 := Nat.le_trans (Nat.le_add_left 1 _) hfTl
    simp only [List.isEmpty_cons, Bool.not_false] at h3
    have hBody : EvalOk oracleSem (gdhFProg cfg S b) f0 spkPowsBody env (emitPrim (.pow8 hd.2.spkPk))
        (fun w e3 cBody => e3 1 = .list (tl.map fun e => spkEntryToFVal e.1 e.2) ∧
          e3 2 = .list (((hd.2.spkSk, w) :: acc).map bytesPairToFVal) ∧
          e3 3 = .bool (!tl.isEmpty) ∧ w ∈ support (emitPrim (.pow8 hd.2.spkPk)) ∧ cBody.q ≤ 1 ∧
          (∀ {maxB : Nat}, 2 ^ 17 ≤ maxB → hd.2.spkPk.length ≤ maxB →
            CostLe cBody 1 (primUnitStep (cS + 2) maxB + 13) (primUnitBulk cB maxB)
              (primUnitHeap (cH + 3) maxB + 12))) := by
      rw [env_patch (env_patch rfl h1) h2]
      refine EvalOk.peel_prefix (n := 3) (cPre := { steps := 3 }) rfl ?_
      refine (evalOk_seq_k (comp2 := pure) (eval_call_prim hO hC cfg S b (dst := 5) (args := [5])
        (.pow8 hd.2.spkPk) hf1 rfl rfl) fun w e2 c2 ⟨he2, hSup, hq2, hB2⟩ => ?_).conseq
        (bind_pure _) fun _ _ _ h => h
      subst he2
      refine EvalOk.of_evalPureBlock (c := { steps := 7, heap := 11 }) rfl ?_
      exact ⟨rfl, rfl, by simp only [Function.update_self, List.isEmpty_map], hSup,
        by simp only [fcost_add_q, Nat.zero_add, Nat.add_zero]; exact hq2,
        fun {maxB} hM hPk =>
          ((CostLe.of_stepk 3).add ((hB2 hM (primCap_pow8_le hPk)).add (CostLe.of_sh 7 11))).poly_mono
            [primUnitStep (cS + 2) maxB, primUnitBulk cB maxB, primUnitHeap (cH + 3) maxB]
            (q1 := 0 + (1 + 0)) (q2 := 1) (s1 := 3 + ((nv 0 + 3) + 7)) (s2 := nv 0 + 13)
            (b1 := 0 + (nv 1 + 0)) (b2 := nv 1) (h1 := 0 + (nv 2 + 11)) (h2 := nv 2 + 12)⟩
    refine evalOk_whileTrue_k h3 hBody fun w e3 cBody ⟨h31, h32, h33, hSup, hqB, hBB⟩ => ?_
    refine (eval_spkPows_loop hO hC cfg S b tl ((hd.2.spkSk, w) :: acc) e3 f0 hfTl h31 h32 h33).conseq rfl
      fun res e' cR ⟨hR2, hLen, hqR, hBytesR, hBR⟩ =>
        ⟨hR2, by rw [hLen, List.length_cons, ← Nat.add_assoc, Nat.add_right_comm]; rfl,
         by simp only [fcost_add_q, Nat.zero_add, List.length_cons, Nat.add_comm tl.length 1]
            exact Nat.add_le_add hqB hqR,
         fun hSh hM hAcc hSk => hBytesR hSh hM
           (fun p hp => match List.mem_cons.mp hp with
             | .inl h => h ▸ ⟨hSk hd (List.mem_cons_self ..), shortAns_pow8_len (hSh (.pow8 hd.2.spkPk) w hSup)⟩
             | .inr h => hAcc p h)
           (fun e he => hSk e (List.mem_cons_of_mem _ he)),
         fun {maxB} hM hPk =>
           ((CostLe.of_step1.add (hBB hM (hPk hd (List.mem_cons_self ..)))).add
             (hBR hM (fun e he => hPk e (List.mem_cons_of_mem _ he)))).poly_mono
             [tl.length, primUnitStep (cS + 2) maxB, primUnitBulk cB maxB, primUnitHeap (cH + 3) maxB]
             (q1 := 0 + 1 + nv 0) (q2 := nv 0 + 1)
             (s1 := 1 + (nv 1 + 13) + (nv 0 * (nv 1 + 14) + 1)) (s2 := (nv 0 + 1) * (nv 1 + 14) + 1)
             (b1 := 0 + nv 2 + nv 0 * nv 2) (b2 := (nv 0 + 1) * nv 2)
             (h1 := 0 + (nv 3 + 12) + nv 0 * (nv 3 + 12)) (h2 := (nv 0 + 1) * (nv 3 + 12))⟩

theorem eval_spkPowsFn
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    (spks : List ((Nat × Nat) × SpkBundleEntry)) {fuel : Nat} (hFuel : spks.length + 2 ≤ fuel) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel spkPowsFn.body
      (mkCalleeEnv [.list (spks.map fun e => spkEntryToFVal e.1 e.2)])
      (spkPowsSpec emitPrim spks)
      (fun res e' c => e' 0 = .list (res.map bytesPairToFVal) ∧
        res.length = spks.length ∧ c.q ≤ spks.length ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
          (∀ e ∈ spks, e.2.spkSk.length ≤ maxB) →
          ∀ p ∈ res, p.1.length ≤ maxB ∧ p.2.length ≤ 2 ^ 14) ∧
        (∀ {maxB : Nat}, 2 ^ 17 ≤ maxB → (∀ e ∈ spks, e.2.spkPk.length ≤ maxB) →
          CostLe c spks.length
            (spks.length * (primUnitStep (cS + 2) maxB + 22) + 20)
            (spks.length * primUnitBulk cB maxB)
            (spks.length * (primUnitHeap (cH + 3) maxB + 20) + 20))) := by
  obtain ⟨f0, rfl⟩ := Nat.exists_eq_add_of_le'
    (Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_trans (Nat.le_add_left 2 _) hFuel))
  have hfLoop : spks.length + 1 ≤ f0 + 1 := Nat.le_trans (Nat.add_le_add_left (by decide : 1 ≤ 2) _) hFuel
  have hfRev : spks.length ≤ f0 := Nat.le_of_succ_le_succ hfLoop
  refine EvalOk.peel_prefix (n := 4) (cPre := { steps := 4, heap := 4 }) rfl ?_
  refine (evalOk_seq_k (comp2 := fun acc => pure acc.reverse)
    (eval_spkPows_loop hO hC cfg S b spks [] _ (f0 + 1) hfLoop rfl rfl (by simp only [Function.update_self, List.isEmpty_map]))
    fun acc e2 c2 ⟨he22, hAccLen, hq2, hBytes2, hB2⟩ => ?_).conseq
    (by rw [spkPowsAccSpec_reverse]; simp only [List.reverse_nil, List.nil_append, bind_pure]) fun _ _ _ h => h
  have hALen : acc.length = spks.length := by rw [hAccLen, List.length_nil, Nat.add_zero]
  rcases eval_revListFn (oracleSem := oracleSem) (p := gdhFProg cfg S b)
    (acc.map bytesPairToFVal) (fuel := f0) (by rw [List.length_map, hALen]; exact hfRev) with
    ⟨er, cr, hEvR, her0, hcrS, hcrB, hcrQ, hcrH⟩
  have hcrC : CostLe cr 0 (6 * spks.length + 7) 0 (7 * spks.length + 4) := by
    rw [List.length_map, hALen] at hcrS hcrH
    exact ⟨Nat.le_of_eq hcrQ, Nat.le_trans hcrS (Nat.le_succ _), Nat.le_of_eq hcrB, hcrH⟩
  exact ShcrPureHelpers.EvalOk.call_pure (gdhFProg_get_revList cfg S b) rfl
    (by rw [List.map_cons, List.map_nil, he22]; exact hEvR)
    ⟨by rw [Function.update_self, her0, ← List.map_reverse],
     by rw [List.length_reverse, hALen],
     by simp only [fcost_add_q, hcrC.q_eq_zero, Nat.zero_add, Nat.add_zero]; exact hq2,
     fun hSh hM hSk p hp => hBytes2 hSh hM (fun _ h => absurd h (List.not_mem_nil)) hSk p (List.mem_reverse.mp hp),
     fun {maxB} hM hPk =>
       ((CostLe.of_sh 4 4).add ((hB2 hM hPk).add ((CostLe.of_stepk 3).add hcrC))).poly_mono
         [spks.length, primUnitStep (cS + 2) maxB, primUnitBulk cB maxB, primUnitHeap (cH + 3) maxB]
         (q1 := 0 + (nv 0 + (0 + 0))) (q2 := nv 0)
         (s1 := 4 + ((nv 0 * (nv 1 + 14) + 1) + (3 + (6 * nv 0 + 7)))) (s2 := nv 0 * (nv 1 + 22) + 20)
         (b1 := 0 + (nv 0 * nv 2 + (0 + 0))) (b2 := nv 0 * nv 2)
         (h1 := 4 + (nv 0 * (nv 3 + 12) + (0 + (7 * nv 0 + 4)))) (h2 := nv 0 * (nv 3 + 20) + 20)⟩

/-! ## 2. `62` `findDdhCandFn` -/

/-- Monadic specification matching `findDdhCandFn` (`62`). -/
@[expose] def findDdhCandSpec
    (emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool)
    (U V : Bytes) : List Bytes → OracleComp (unifSpec + W) (Option Bytes)
  | [] => pure none
  | z :: zs => do
    if ← guardDdhSpec emitDdh U V z then pure (some z) else findDdhCandSpec emitDdh U V zs

private def findDdhCandBody : FStmt :=
  seqList [.head 6 3, .tail 3 3, .call 7 idGdhGuardDdh [0, 1, 6],
    .ifTrue 7 (seqList [.mkTag 5 1 6, .constBool 4 false]) (seqList [.isNil 4 3, .boolNot 4 4])]

private theorem eval_findDdhCand_loop
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget) (U V : Bytes) :
    ∀ (zs : List Bytes) (env : FEnv) (fuel : Nat),
      zs.length + 1 ≤ fuel →
      env 0 = .bytes U → env 1 = .bytes V →
      env 3 = .list (zs.map FVal.bytes) → env 4 = .bool (!zs.isEmpty) → env 5 = .tagged 0 .unit →
      EvalOk oracleSem (gdhFProg cfg S b) fuel (.whileTrue 4 findDdhCandBody) env
        (findDdhCandSpec emitDdh U V zs)
        (fun res e' c => e' 5 = optToFVal FVal.bytes res ∧ (∀ z, res = some z → z ∈ zs) ∧
          CostLe c zs.length (zs.length * (44 + 1740 * cS) + 1)
            (zs.length * (1740 * cB)) (zs.length * (60 + 1740 * cH)))
  | [], env, fuel, _, _, _, _, h4, h5 => by
    simp only [List.isEmpty_nil] at h4
    exact EvalOk.whileTrue_false h4 ⟨h5, (fun _ h => nomatch h), by
      simp only [List.length_nil, Nat.zero_mul, Nat.zero_add]
      exact ⟨Nat.le_refl 0, Nat.le_refl 1, Nat.le_refl 0, Nat.le_refl 0⟩⟩
  | z :: zs, env, fuel, hFuel, h0, h1, h3, h4, h5 => by
    obtain ⟨f0, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 1 _) hFuel)
    have hfZs : zs.length + 1 ≤ f0 := Nat.le_of_succ_le_succ hFuel
    have hf1 : 1 ≤ f0 := Nat.le_trans (Nat.le_add_left 1 _) hfZs
    simp only [List.isEmpty_cons, Bool.not_false] at h4
    have hBody : EvalOk oracleSem (gdhFProg cfg S b) f0 findDdhCandBody env (guardDdhSpec emitDdh U V z)
        (fun ok e3 cBody => e3 0 = .bytes U ∧ e3 1 = .bytes V ∧ e3 3 = .list (zs.map FVal.bytes) ∧
          e3 4 = .bool (if ok then false else !zs.isEmpty) ∧
          e3 5 = (if ok then .tagged 1 (.bytes z) else .tagged 0 .unit) ∧
          CostLe cBody 1 (42 + 1740 * cS) (1740 * cB) (58 + 1740 * cH)) := by
      rw [env_patch (env_patch (env_patch (env_patch rfl h0) h1) h3) h5]
      refine EvalOk.peel_prefix (n := 2) (cPre := { steps := 2 }) rfl ?_
      refine (evalOk_seq_k (comp2 := pure) (eval_call_guardDdh hO hC cfg S b (dst := 7) (vX := 0)
        (vY := 1) (vZ := 6) hf1 rfl rfl rfl) fun ok e2 c2 ⟨he2, hc2⟩ => ?_).conseq
        (bind_pure _) fun _ _ _ h => h
      subst he2
      cases ok
      · refine EvalOk.of_evalPureBlock (c := { steps := 3, heap := 4 }) rfl ?_
        exact ⟨rfl, rfl, rfl, by simp only [Function.update_self, List.isEmpty_map]; rfl, rfl,
          ((CostLe.of_stepk 2).add (hc2.add (CostLe.of_sh 3 4))).poly_mono [cS, cB, cH]
            (q1 := 0 + (1 + 0)) (q2 := 1) (s1 := 2 + ((37 + 1740 * nv 0) + 3)) (s2 := 42 + 1740 * nv 0)
            (b1 := 0 + (1740 * nv 1 + 0)) (b2 := 1740 * nv 1)
            (h1 := 0 + ((50 + 1740 * nv 2) + 4)) (h2 := 58 + 1740 * nv 2)⟩
      · refine EvalOk.of_evalPureBlock (c := { steps := 3, heap := 5 }) rfl ?_
        exact ⟨rfl, rfl, rfl, rfl, rfl,
          ((CostLe.of_stepk 2).add (hc2.add (CostLe.of_sh 3 5))).poly_mono [cS, cB, cH]
            (q1 := 0 + (1 + 0)) (q2 := 1) (s1 := 2 + ((37 + 1740 * nv 0) + 3)) (s2 := 42 + 1740 * nv 0)
            (b1 := 0 + (1740 * nv 1 + 0)) (b2 := 1740 * nv 1)
            (h1 := 0 + ((50 + 1740 * nv 2) + 5)) (h2 := 58 + 1740 * nv 2)⟩
    refine evalOk_whileTrue_k h4 hBody fun ok e3 cBody ⟨h30, h31, h33, h34, h35, hcB⟩ => ?_
    cases ok with
    | true =>
      simp only [↓reduceIte] at h34 h35 ⊢
      exact EvalOk.whileTrue_false h34 ⟨h35, fun x h => by cases h; exact List.mem_cons_self ..,
        ((CostLe.of_step1.add hcB).add CostLe.of_step1).poly_mono [zs.length, cS, cB, cH]
          (q1 := 0 + 1 + 0) (q2 := nv 0 + 1)
          (s1 := 1 + (42 + 1740 * nv 1) + 1) (s2 := (nv 0 + 1) * (44 + 1740 * nv 1) + 1)
          (b1 := 0 + 1740 * nv 2 + 0) (b2 := (nv 0 + 1) * (1740 * nv 2))
          (h1 := 0 + (58 + 1740 * nv 3) + 0) (h2 := (nv 0 + 1) * (60 + 1740 * nv 3))⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h34 h35 ⊢
      exact (eval_findDdhCand_loop hO hC cfg S b U V zs e3 f0 hfZs h30 h31 h33 h34 h35).conseq rfl
        fun res e' cR ⟨hR5, hMem, hcR⟩ =>
          ⟨hR5, fun x hx => List.mem_cons_of_mem _ (hMem x hx),
           ((CostLe.of_step1.add hcB).add hcR).poly_mono [zs.length, cS, cB, cH]
             (q1 := 0 + 1 + nv 0) (q2 := nv 0 + 1)
             (s1 := 1 + (42 + 1740 * nv 1) + (nv 0 * (44 + 1740 * nv 1) + 1))
             (s2 := (nv 0 + 1) * (44 + 1740 * nv 1) + 1)
             (b1 := 0 + 1740 * nv 2 + nv 0 * (1740 * nv 2)) (b2 := (nv 0 + 1) * (1740 * nv 2))
             (h1 := 0 + (58 + 1740 * nv 3) + nv 0 * (60 + 1740 * nv 3))
             (h2 := (nv 0 + 1) * (60 + 1740 * nv 3))⟩

theorem eval_findDdhCandFn
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget) (U V : Bytes) (zs : List Bytes)
    {fuel : Nat} (hFuel : zs.length + 1 ≤ fuel) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel findDdhCandFn.body
      (mkCalleeEnv [.bytes U, .bytes V, .list (zs.map FVal.bytes)])
      (findDdhCandSpec emitDdh U V zs)
      (fun res e' c => e' 0 = optToFVal FVal.bytes res ∧ (∀ z, res = some z → z ∈ zs) ∧
        CostLe c zs.length (zs.length * (44 + 1740 * cS) + 10)
          (zs.length * (1740 * cB)) (zs.length * (60 + 1740 * cH) + 10)) := by
  refine EvalOk.peel_prefix (n := 5) (cPre := { steps := 5, heap := 8 }) rfl ?_
  refine (evalOk_seq_k (comp2 := pure)
    (eval_findDdhCand_loop hO hC cfg S b U V zs _ fuel hFuel rfl rfl rfl
      (by simp only [Function.update_self, List.isEmpty_map]) rfl)
    fun res e2 c2 ⟨he25, hMem, hc2⟩ => ?_).conseq (bind_pure _) fun _ _ _ h => h
  refine EvalOk.of_evalPureBlock (s := .mov 0 5) (c := { steps := 1 }) rfl ?_
  exact ⟨by rw [Function.update_self, he25], hMem,
     ((CostLe.of_sh 5 8).add (hc2.add CostLe.of_step1)).poly_mono [zs.length, cS, cB, cH]
       (q1 := 0 + (nv 0 + 0)) (q2 := nv 0)
       (s1 := 5 + ((nv 0 * (44 + 1740 * nv 1) + 1) + 1)) (s2 := nv 0 * (44 + 1740 * nv 1) + 10)
       (b1 := 0 + (nv 0 * (1740 * nv 2) + 0)) (b2 := nv 0 * (1740 * nv 2))
       (h1 := 8 + (nv 0 * (60 + 1740 * nv 3) + 0)) (h2 := nv 0 * (60 + 1740 * nv 3) + 10)⟩

/-! ## 3. `63` `scanInitDh1Fn` -/

/-- Monadic specification matching `scanInitDh1Fn` (`63`) and `findMapMGdh (initDh1CandWithPowsGdh ...)`. -/
@[expose] def scanInitDh1Spec
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool)
    {S : Setup} (spkPows advPows : List (Bytes × Bytes)) (U V : Bytes) :
    List (KeyIndInitiatorEntry S) → OracleComp (unifSpec + W) (Option Bytes)
  | [] => pure none
  | s :: ss => do
    let w ← emitPrim (.pow8 s.peerSpkPk)
    let spkSk := lookupSpkSkFromPows spkPows advPows w
    let z ← emitPrim (.x25519 spkSk s.hdr.ikAPk)
    if ← guardDdhSpec emitDdh U V z then pure (some z)
    else scanInitDh1Spec emitPrim emitDdh spkPows advPows U V ss

private def lookupPow2Seq (rest : FStmt) : FStmt :=
  .seq (.call 10 idFindSkByPow [2, 9]) (.seq (.getTag 11 10) (.seq (.constNat 12 1)
    (.seq (.natOp 11 .eq 11 12) (.seq (.ifTrue 11 (.getPay 10 10)
      (seqList [.call 10 idFindSkByPow [3, 9], .getTag 11 10, .natOp 11 .eq 11 12,
        .ifTrue 11 (.getPay 10 10) (.constBytesLit 10 [])])) rest))))

private theorem lookupSpkSkFromPows_mem (spkPows advPows : List (Bytes × Bytes)) (w : Bytes) :
    lookupSpkSkFromPows spkPows advPows w = [] ∨
      (∃ p ∈ spkPows, p.1 = lookupSpkSkFromPows spkPows advPows w) ∨
      (∃ p ∈ advPows, p.1 = lookupSpkSkFromPows spkPows advPows w) := by
  dsimp only [lookupSpkSkFromPows]
  cases hF1 : spkPows.find? (fun p => p.2 == w) with
  | some p => exact Or.inr (Or.inl ⟨p, List.mem_of_find?_eq_some hF1, rfl⟩)
  | none =>
    cases hF2 : advPows.find? (fun p => p.2 == w) with
    | none => exact Or.inl rfl
    | some p => exact Or.inr (Or.inr ⟨p, List.mem_of_find?_eq_some hF2, rfl⟩)

private theorem eval_lookupPow2_cont {α : Type} (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    (spkPows advPows : List (Bytes × Bytes)) (w : Bytes) (rest : FStmt) (env : FEnv) {fuel : Nat}
    (hFuel : max spkPows.length advPows.length + 1 ≤ fuel)
    (h2 : env 2 = .list (spkPows.map bytesPairToFVal))
    (h3 : env 3 = .list (advPows.map bytesPairToFVal))
    (h9 : env 9 = .bytes w)
    (comp : OracleComp (unifSpec + W) α) (post : α → FEnv → FCost → Prop)
    (hRest : ∀ e', (∀ v, v ≠ 10 → v ≠ 11 → v ≠ 12 → e' v = env v) →
      e' 10 = .bytes (lookupSpkSkFromPows spkPows advPows w) →
      EvalOk oracleSem (gdhFProg cfg S b) fuel rest e' comp post) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel (lookupPow2Seq rest) env comp
      (fun a e' c => ∃ cL cR,
        CostLe cL 0 (11 * spkPows.length + 11 * advPows.length + 40)
          (spkPows.length * w.length + advPows.length * w.length)
          (11 * spkPows.length + 11 * advPows.length + 40) ∧
        post a e' cR ∧ c = cL + cR) := by
  obtain ⟨f0, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 1 _) hFuel)
  have hfS : spkPows.length ≤ f0 := Nat.le_of_succ_le_succ (Nat.le_trans (Nat.add_le_add_right (Nat.le_max_left _ _) 1) hFuel)
  have hfA : advPows.length ≤ f0 := Nat.le_of_succ_le_succ (Nat.le_trans (Nat.add_le_add_right (Nat.le_max_right _ _) 1) hFuel)
  rcases eval_findSkByPowFn (oracleSem := oracleSem) (p := gdhFProg cfg S b) spkPows w hfS with
    ⟨es, cs, hEvS, hes0, hcs⟩
  dsimp only [lookupPow2Seq]
  refine evalOk_seq_call_pure (gdhFProg_get_findSkByPow cfg S b) rfl
    (by rw [List.map_cons, List.map_cons, List.map_nil, h2, h9]; exact hEvS) ?_
  rw [hes0]
  cases hF1 : spkPows.find? (fun p => p.2 == w) with
  | some p =>
    refine EvalOk.peel_prefix (n := 4) (cPre := { steps := 5, heap := 6 }) rfl ?_
    exact (hRest _ (fun v h10 h11 h12 => by simp only [Function.update_apply, h10, h11, h12, ↓reduceIte])
      (by simp only [lookupSpkSkFromPows, hF1, Function.update_self])).conseq rfl
      fun a e' cR hPost => ⟨_, cR,
        (((CostLe.of_stepk 4).add hcs).add (CostLe.of_sh 5 6)).poly_mono
          [spkPows.length, advPows.length, w.length]
          (q1 := 0 + 0 + 0) (q2 := 0)
          (s1 := 4 + (11 * nv 0 + 10) + 5) (s2 := 11 * nv 0 + 11 * nv 1 + 40)
          (b1 := 0 + nv 0 * nv 2 + 0) (b2 := nv 0 * nv 2 + nv 1 * nv 2)
          (h1 := 0 + (11 * nv 0 + 10) + 6) (h2 := 11 * nv 0 + 11 * nv 1 + 40),
        hPost, (fcost_add_assoc _ _ _).symm⟩
  | none =>
    refine EvalOk.peel_prefix (n := 3) (cPre := { steps := 3, heap := 6 }) rfl ?_
    rcases eval_findSkByPowFn (oracleSem := oracleSem) (p := gdhFProg cfg S b) advPows w hfA with
      ⟨ea, ca, hEvA, hea0, hca⟩
    let eMid := Function.update (Function.update (Function.update (Function.update env 10 (.tagged 0 .unit)) 11 (.nat 0)) 12 (.nat 1)) 11 (.bool false)
    have hIf : EvalOk oracleSem (gdhFProg cfg S b) (f0 + 1)
        (.ifTrue 11 (.getPay 10 10) (seqList [.call 10 idFindSkByPow [3, 9], .getTag 11 10,
          .natOp 11 .eq 11 12, .ifTrue 11 (.getPay 10 10) (.constBytesLit 10 [])])) eMid (pure ())
        (fun _ e4 c4 => (∀ v, v ≠ 10 → v ≠ 11 → v ≠ 12 → e4 v = env v) ∧
          e4 10 = .bytes (lookupSpkSkFromPows spkPows advPows w) ∧
          CostLe c4 0 (11 * advPows.length + 21) (advPows.length * w.length) (11 * advPows.length + 18)) := by
      refine EvalOk.ifTrue_false rfl ?_
      refine evalOk_seq_call_pure (gdhFProg_get_findSkByPow cfg S b) rfl
        (by dsimp only [eMid]; simp only [List.map_cons, List.map_nil, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h3, h9]; exact hEvA) ?_
      rw [hea0]
      cases hF2 : advPows.find? (fun p => p.2 == w) with
      | some p =>
        refine EvalOk.of_evalPureBlock (c := { steps := 4, heap := 4 }) rfl ?_
        exact ⟨fun v h10 h11 h12 => by simp only [eMid, Function.update_apply, h10, h11, h12, ↓reduceIte],
          by simp only [lookupSpkSkFromPows, hF1, hF2, Function.update_self],
          (CostLe.of_step1.add (((CostLe.of_stepk 4).add hca).add (CostLe.of_sh 4 4))).poly_mono
            [advPows.length, w.length]
            (q1 := 0 + (0 + 0 + 0)) (q2 := 0) (s1 := 1 + (4 + (11 * nv 0 + 10) + 4)) (s2 := 11 * nv 0 + 21)
            (b1 := 0 + (0 + nv 0 * nv 1 + 0)) (b2 := nv 0 * nv 1)
            (h1 := 0 + (0 + (11 * nv 0 + 10) + 4)) (h2 := 11 * nv 0 + 18)⟩
      | none =>
        refine EvalOk.of_evalPureBlock (c := { steps := 4, heap := 6 }) rfl ?_
        exact ⟨fun v h10 h11 h12 => by simp only [eMid, Function.update_apply, h10, h11, h12, ↓reduceIte],
          by simp only [lookupSpkSkFromPows, hF1, hF2, Function.update_self],
          (CostLe.of_step1.add (((CostLe.of_stepk 4).add hca).add (CostLe.of_sh 4 6))).poly_mono
            [advPows.length, w.length]
            (q1 := 0 + (0 + 0 + 0)) (q2 := 0) (s1 := 1 + (4 + (11 * nv 0 + 10) + 4)) (s2 := 11 * nv 0 + 21)
            (b1 := 0 + (0 + nv 0 * nv 1 + 0)) (b2 := nv 0 * nv 1)
            (h1 := 0 + (0 + (11 * nv 0 + 10) + 6)) (h2 := 11 * nv 0 + 18)⟩
    refine (evalOk_seq_k (comp2 := fun _ => comp) hIf fun _ e4 c4 ⟨hPres4, h410, hc4⟩ => ?_).conseq
      (pure_bind _ _) fun _ _ _ h => h
    exact (hRest e4 hPres4 h410).conseq rfl fun a e' cR hPost => ⟨_, cR,
      (((CostLe.of_stepk 4).add hcs).add ((CostLe.of_sh 3 6).add hc4)).poly_mono
        [spkPows.length, advPows.length, w.length]
        (q1 := 0 + 0 + (0 + 0)) (q2 := 0)
        (s1 := 4 + (11 * nv 0 + 10) + (3 + (11 * nv 1 + 21))) (s2 := 11 * nv 0 + 11 * nv 1 + 40)
        (b1 := 0 + nv 0 * nv 2 + (0 + nv 1 * nv 2)) (b2 := nv 0 * nv 2 + nv 1 * nv 2)
        (h1 := 0 + (11 * nv 0 + 10) + (6 + (11 * nv 1 + 18))) (h2 := 11 * nv 0 + 11 * nv 1 + 40),
      hPost, by simp only [fcost_add_assoc]; rfl⟩

private def scanInitDh1Body : FStmt :=
  seqList [.head 8 5, .tail 5 5, .getField 9 8 2, .call 9 (cryptoBaseId + idPrimPow8) [9],
    .call 10 idFindSkByPow [2, 9], .getTag 11 10, .constNat 12 1, .natOp 11 .eq 11 12,
    .ifTrue 11 (.getPay 10 10) (seqList [.call 10 idFindSkByPow [3, 9], .getTag 11 10,
      .natOp 11 .eq 11 12, .ifTrue 11 (.getPay 10 10) (.constBytesLit 10 [])]),
    .getField 9 8 5, .call 10 (cryptoBaseId + idPrimX25519) [10, 9],
    .call 11 idGdhGuardDdh [0, 1, 10],
    .ifTrue 11 (seqList [.mkTag 7 1 10, .constBool 6 false]) (seqList [.isNil 6 5, .boolNot 6 6])]

private theorem eval_scanInitDh1_loop
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    (spkPows advPows : List (Bytes × Bytes)) (U V : Bytes) :
    ∀ (ss : List (KeyIndInitiatorEntry S)) (env : FEnv) (fuel : Nat),
      ss.length + max spkPows.length advPows.length + 2 ≤ fuel →
      env 0 = .bytes U → env 1 = .bytes V →
      env 2 = .list (spkPows.map bytesPairToFVal) →
      env 3 = .list (advPows.map bytesPairToFVal) →
      env 5 = .list (ss.map initSessToFVal) →
      env 6 = .bool (!ss.isEmpty) → env 7 = .tagged 0 .unit →
      EvalOk oracleSem (gdhFProg cfg S b) fuel (.whileTrue 6 scanInitDh1Body) env
        (scanInitDh1Spec emitPrim emitDdh spkPows advPows U V ss)
        (fun res e' c => e' 7 = optToFVal FVal.bytes res ∧ c.q ≤ 3 * ss.length ∧
          (∀ z, EmitShort emitPrim → res = some z → z.length ≤ 2 ^ 14) ∧
          (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
            (∀ p ∈ spkPows, p.1.length ≤ maxB) → (∀ p ∈ advPows, p.1.length ≤ maxB) →
            (∀ s ∈ ss, s.peerSpkPk.length ≤ maxB ∧ s.hdr.ikAPk.length ≤ maxB) →
            CostLe c (3 * ss.length)
              (ss.length * (2 * primUnitStep (cS + 2) maxB + 1740 * cS + 11 * spkPows.length + 11 * advPows.length + 100) + 1)
              (ss.length * (2 * primUnitBulk cB maxB + 1740 * cB + 2 ^ 14 * spkPows.length + 2 ^ 14 * advPows.length))
              (ss.length * (2 * primUnitHeap (cH + 3) maxB + 1740 * cH + 11 * spkPows.length + 11 * advPows.length + 112))))
  | [], env, fuel, _, _, _, _, _, _, h6, h7 => by
    simp only [List.isEmpty_nil] at h6
    exact EvalOk.whileTrue_false h6 ⟨h7, Nat.le_refl 0, (fun _ _ h => nomatch h),
      fun _ _ _ _ _ => by
        simp only [List.length_nil, Nat.mul_zero, Nat.zero_mul, Nat.zero_add]
        exact ⟨Nat.le_refl 0, Nat.le_refl 1, Nat.le_refl 0, Nat.le_refl 0⟩⟩
  | s :: ss, env, fuel, hFuel, h0, h1, h2, h3, h5, h6, h7 => by
    obtain ⟨f0, rfl⟩ := Nat.exists_eq_add_of_le'
      (Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_trans (Nat.le_add_left 2 _) hFuel))
    have hfSs : ss.length + max spkPows.length advPows.length + 2 ≤ f0 := by
      rw [List.length_cons, Nat.add_right_comm ss.length 1, Nat.add_right_comm _ 1] at hFuel
      exact Nat.le_of_succ_le_succ hFuel
    have hfLook : max spkPows.length advPows.length + 1 ≤ f0 :=
      Nat.le_trans (Nat.add_le_add_left (by decide : 1 ≤ 2) _) (Nat.le_trans (Nat.le_add_left _ _) hfSs)
    have hf1 : 1 ≤ f0 := Nat.le_trans (Nat.le_add_left 1 _) hfLook
    simp only [List.isEmpty_cons, Bool.not_false] at h6
    let iterComp : OracleComp (unifSpec + W) (Bytes × Bool) := do
      let w ← emitPrim (.pow8 s.peerSpkPk)
      let spkSk := lookupSpkSkFromPows spkPows advPows w
      let z ← emitPrim (.x25519 spkSk s.hdr.ikAPk)
      let ok ← guardDdhSpec emitDdh U V z
      pure (z, ok)
    have hBody : EvalOk oracleSem (gdhFProg cfg S b) f0 scanInitDh1Body env iterComp
        (fun pr e' cBody => e' 0 = .bytes U ∧ e' 1 = .bytes V ∧
          e' 2 = .list (spkPows.map bytesPairToFVal) ∧ e' 3 = .list (advPows.map bytesPairToFVal) ∧
          e' 5 = .list (ss.map initSessToFVal) ∧
          e' 6 = .bool (if pr.2 then false else !ss.isEmpty) ∧
          e' 7 = (if pr.2 then .tagged 1 (.bytes pr.1) else .tagged 0 .unit) ∧
          cBody.q ≤ 3 ∧ (EmitShort emitPrim → pr.1.length ≤ 2 ^ 14) ∧
          (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
            (∀ p ∈ spkPows, p.1.length ≤ maxB) → (∀ p ∈ advPows, p.1.length ≤ maxB) →
            s.peerSpkPk.length ≤ maxB → s.hdr.ikAPk.length ≤ maxB →
            CostLe cBody 3
              (2 * primUnitStep (cS + 2) maxB + 1740 * cS + 11 * spkPows.length + 11 * advPows.length + 98)
              (2 * primUnitBulk cB maxB + 1740 * cB + 2 ^ 14 * spkPows.length + 2 ^ 14 * advPows.length)
              (2 * primUnitHeap (cH + 3) maxB + 1740 * cH + 11 * spkPows.length + 11 * advPows.length + 110))) := by
      rw [env_patch (env_patch (env_patch (env_patch (env_patch (env_patch rfl h0) h1) h2) h3) h5) h7]
      refine EvalOk.peel_prefix (n := 3) (cPre := { steps := 3 }) rfl ?_
      refine evalOk_seq_k (eval_call_prim hO hC cfg S b (dst := 9) (args := [9]) (.pow8 s.peerSpkPk) hf1 rfl rfl)
        fun w e2 cP ⟨he2, hSupP, hqP, hBP⟩ => ?_
      subst he2
      let restPost : (Bytes × Bool) → FEnv → FCost → Prop := fun pr e' cR =>
        e' 0 = .bytes U ∧ e' 1 = .bytes V ∧ e' 2 = .list (spkPows.map bytesPairToFVal) ∧
        e' 3 = .list (advPows.map bytesPairToFVal) ∧ e' 5 = .list (ss.map initSessToFVal) ∧
        e' 6 = .bool (if pr.2 then false else !ss.isEmpty) ∧
        e' 7 = (if pr.2 then .tagged 1 (.bytes pr.1) else .tagged 0 .unit) ∧
        cR.q ≤ 2 ∧ (EmitShort emitPrim → pr.1.length ≤ 2 ^ 14) ∧
        (∀ {maxB : Nat}, 2 ^ 17 ≤ maxB → (lookupSpkSkFromPows spkPows advPows w).length ≤ maxB →
          s.hdr.ikAPk.length ≤ maxB →
          CostLe cR 2 (primUnitStep (cS + 2) maxB + 1740 * cS + 52)
            (primUnitBulk cB maxB + 1740 * cB) (primUnitHeap (cH + 3) maxB + 1740 * cH + 70))
      refine (eval_lookupPow2_cont (oracleSem := oracleSem) cfg S b spkPows advPows w _ _ hfLook
        rfl rfl rfl _ restPost fun e3 hPresL he310 => ?_).conseq rfl
        fun pr e' c2 ⟨cL, cR, hcL, ⟨h0', h1', h2', h3', h5', h6', h7', hqR, hZLen, hBR⟩, hcEq⟩ => by
          subst hcEq
          refine ⟨h0', h1', h2', h3', h5', h6', h7',
            by simp only [fcost_add_q, hcL.q_eq_zero, Nat.zero_add]; exact Nat.add_le_add hqP hqR,
            hZLen, fun {maxB} hSh hM hSP hAP hPeer hIk => ?_⟩
          have hW := shortAns_pow8_len (hSh (.pow8 s.peerSpkPk) w hSupP)
          have hSkLe : (lookupSpkSkFromPows spkPows advPows w).length ≤ maxB := by
            rcases lookupSpkSkFromPows_mem spkPows advPows w with hNil | ⟨p, hp, hEq⟩ | ⟨p, hp, hEq⟩
            · rw [hNil]; exact Nat.zero_le _
            · rw [← hEq]; exact hSP p hp
            · rw [← hEq]; exact hAP p hp
          have hcL' := hcL.mono (Nat.le_refl 0) (Nat.le_refl _)
            (Nat.add_le_add (Nat.mul_le_mul_left _ hW) (Nat.mul_le_mul_left _ hW)) (Nat.le_refl _)
          exact ((CostLe.of_stepk 3).add ((hBP hM (primCap_pow8_le hPeer)).add
            (hcL'.add (hBR hM hSkLe hIk)))).poly_mono
            [spkPows.length, advPows.length, cS, cB, cH,
             primUnitStep (cS + 2) maxB, primUnitBulk cB maxB, primUnitHeap (cH + 3) maxB]
            (q1 := 0 + (1 + (0 + 2))) (q2 := 3)
            (s1 := 3 + ((nv 5 + 3) + ((11 * nv 0 + 11 * nv 1 + 40) + (nv 5 + 1740 * nv 2 + 52))))
            (s2 := 2 * nv 5 + 1740 * nv 2 + 11 * nv 0 + 11 * nv 1 + 98)
            (b1 := 0 + (nv 6 + ((nv 0 * 16384 + nv 1 * 16384) + (nv 6 + 1740 * nv 3))))
            (b2 := 2 * nv 6 + 1740 * nv 3 + 16384 * nv 0 + 16384 * nv 1)
            (h1 := 0 + (nv 7 + ((11 * nv 0 + 11 * nv 1 + 40) + (nv 7 + 1740 * nv 4 + 70))))
            (h2 := 2 * nv 7 + 1740 * nv 4 + 11 * nv 0 + 11 * nv 1 + 110)
      rw [env_patch (env_patch (env_patch (env_patch (env_patch (env_patch (env_patch (env_patch rfl
        (by rw [hPresL 0 (by decide) (by decide) (by decide)]; rfl : e3 0 = .bytes U))
        (by rw [hPresL 1 (by decide) (by decide) (by decide)]; rfl : e3 1 = .bytes V))
        (by rw [hPresL 2 (by decide) (by decide) (by decide)] : e3 2 = _))
        (by rw [hPresL 3 (by decide) (by decide) (by decide)] : e3 3 = _))
        (by rw [hPresL 5 (by decide) (by decide) (by decide)] : e3 5 = _))
        (by rw [hPresL 7 (by decide) (by decide) (by decide)]; rfl : e3 7 = .tagged 0 .unit))
        (by rw [hPresL 8 (by decide) (by decide) (by decide)]; rfl : e3 8 = initSessToFVal s))
        he310]
      refine EvalOk.peel_prefix (n := 1) (cPre := { steps := 1 }) rfl ?_
      refine evalOk_seq_k (eval_call_prim hO hC cfg S b (dst := 10) (args := [10, 9])
        (.x25519 (lookupSpkSkFromPows spkPows advPows w) s.hdr.ikAPk) hf1 rfl rfl)
        fun z e5 cX ⟨he5, hSupX, hqX, hBX⟩ => ?_
      subst he5
      refine evalOk_seq_k (eval_call_guardDdh hO hC cfg S b (dst := 11) (vX := 0) (vY := 1) (vZ := 10)
        hf1 rfl rfl rfl) fun ok e6 cD ⟨he6, hcD⟩ => ?_
      subst he6
      cases ok
      · refine EvalOk.of_evalPureBlock (c := { steps := 3, heap := 4 }) rfl ?_
        exact ⟨rfl, rfl, rfl, rfl, rfl, by simp only [Function.update_self, List.isEmpty_map]; rfl, rfl,
          by simp only [fcost_add_q, Nat.zero_add, Nat.add_zero]; exact Nat.add_le_add hqX hcD.1,
          fun hSh => shortAns_x25519_len (hSh (.x25519 _ _) z hSupX),
          fun {maxB} hM hSk hIk =>
            (CostLe.of_step1.add ((hBX hM (primCap_x25519_le hSk hIk)).add (hcD.add (CostLe.of_sh 3 4)))).poly_mono
              [cS, cB, cH, primUnitStep (cS + 2) maxB, primUnitBulk cB maxB, primUnitHeap (cH + 3) maxB]
              (q1 := 0 + (1 + (1 + 0))) (q2 := 2)
              (s1 := 1 + ((nv 3 + 4) + ((37 + 1740 * nv 0) + 3))) (s2 := nv 3 + 1740 * nv 0 + 52)
              (b1 := 0 + (nv 4 + (1740 * nv 1 + 0))) (b2 := nv 4 + 1740 * nv 1)
              (h1 := 0 + (nv 5 + ((50 + 1740 * nv 2) + 4))) (h2 := nv 5 + 1740 * nv 2 + 70)⟩
      · refine EvalOk.of_evalPureBlock (c := { steps := 3, heap := 5 }) rfl ?_
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          by simp only [fcost_add_q, Nat.zero_add, Nat.add_zero]; exact Nat.add_le_add hqX hcD.1,
          fun hSh => shortAns_x25519_len (hSh (.x25519 _ _) z hSupX),
          fun {maxB} hM hSk hIk =>
            (CostLe.of_step1.add ((hBX hM (primCap_x25519_le hSk hIk)).add (hcD.add (CostLe.of_sh 3 5)))).poly_mono
              [cS, cB, cH, primUnitStep (cS + 2) maxB, primUnitBulk cB maxB, primUnitHeap (cH + 3) maxB]
              (q1 := 0 + (1 + (1 + 0))) (q2 := 2)
              (s1 := 1 + ((nv 3 + 4) + ((37 + 1740 * nv 0) + 3))) (s2 := nv 3 + 1740 * nv 0 + 52)
              (b1 := 0 + (nv 4 + (1740 * nv 1 + 0))) (b2 := nv 4 + 1740 * nv 1)
              (h1 := 0 + (nv 5 + ((50 + 1740 * nv 2) + 5))) (h2 := nv 5 + 1740 * nv 2 + 70)⟩
    refine (evalOk_whileTrue_k h6 hBody
      (comp2 := fun pr => if pr.2 then pure (some pr.1) else scanInitDh1Spec emitPrim emitDdh spkPows advPows U V ss)
      fun pr e' cBody ⟨h0', h1', h2', h3', h5', h6', h7', hqB, hZ1, hBB⟩ => ?_).conseq
      (by simp only [iterComp, scanInitDh1Spec, bind_assoc, pure_bind]) fun _ _ _ h => h
    cases hB : pr.2 with
    | true =>
      simp only [hB, ↓reduceIte] at h6' h7' ⊢
      exact EvalOk.whileTrue_false h6' ⟨h7',
        by simp only [fcost_add_q, Nat.zero_add, Nat.add_zero, List.length_cons, Nat.mul_add, Nat.mul_one]
           exact Nat.le_trans hqB (Nat.le_add_left _ _),
        fun z hSh hEq => by cases hEq; exact hZ1 hSh,
        fun {maxB} hSh hM hSP hAP hSS =>
          let hS0 := hSS s (List.mem_cons_self ..)
          ((CostLe.of_step1.add (hBB hSh hM hSP hAP hS0.1 hS0.2)).add CostLe.of_step1).poly_mono
            [ss.length, spkPows.length, advPows.length, cS, cB, cH,
             primUnitStep (cS + 2) maxB, primUnitBulk cB maxB, primUnitHeap (cH + 3) maxB]
            (q1 := 0 + 3 + 0) (q2 := 3 * (nv 0 + 1))
            (s1 := 1 + (2 * nv 6 + 1740 * nv 3 + 11 * nv 1 + 11 * nv 2 + 98) + 1)
            (s2 := (nv 0 + 1) * (2 * nv 6 + 1740 * nv 3 + 11 * nv 1 + 11 * nv 2 + 100) + 1)
            (b1 := 0 + (2 * nv 7 + 1740 * nv 4 + 16384 * nv 1 + 16384 * nv 2) + 0)
            (b2 := (nv 0 + 1) * (2 * nv 7 + 1740 * nv 4 + 16384 * nv 1 + 16384 * nv 2))
            (h1 := 0 + (2 * nv 8 + 1740 * nv 5 + 11 * nv 1 + 11 * nv 2 + 110) + 0)
            (h2 := (nv 0 + 1) * (2 * nv 8 + 1740 * nv 5 + 11 * nv 1 + 11 * nv 2 + 112))⟩
    | false =>
      simp only [hB, Bool.false_eq_true, ↓reduceIte] at h6' h7' ⊢
      exact (eval_scanInitDh1_loop hO hC cfg S b spkPows advPows U V ss e' f0 hfSs
        h0' h1' h2' h3' h5' h6' h7').conseq rfl fun res e'' cR ⟨hR7, hqR, hZ2, hBR⟩ =>
        ⟨hR7,
         by simp only [fcost_add_q, Nat.zero_add, List.length_cons, Nat.mul_add, Nat.mul_one, Nat.add_comm (3 * ss.length)]
            exact Nat.add_le_add hqB hqR,
         hZ2, fun {maxB} hSh hM hSP hAP hSS =>
           let hS0 := hSS s (List.mem_cons_self ..)
           ((CostLe.of_step1.add (hBB hSh hM hSP hAP hS0.1 hS0.2)).add
             (hBR hSh hM hSP hAP (fun x hx => hSS x (List.mem_cons_of_mem _ hx)))).poly_mono
             [ss.length, spkPows.length, advPows.length, cS, cB, cH,
              primUnitStep (cS + 2) maxB, primUnitBulk cB maxB, primUnitHeap (cH + 3) maxB]
             (q1 := 0 + 3 + 3 * nv 0) (q2 := 3 * (nv 0 + 1))
             (s1 := 1 + (2 * nv 6 + 1740 * nv 3 + 11 * nv 1 + 11 * nv 2 + 98) +
               (nv 0 * (2 * nv 6 + 1740 * nv 3 + 11 * nv 1 + 11 * nv 2 + 100) + 1))
             (s2 := (nv 0 + 1) * (2 * nv 6 + 1740 * nv 3 + 11 * nv 1 + 11 * nv 2 + 100) + 1)
             (b1 := 0 + (2 * nv 7 + 1740 * nv 4 + 16384 * nv 1 + 16384 * nv 2) +
               nv 0 * (2 * nv 7 + 1740 * nv 4 + 16384 * nv 1 + 16384 * nv 2))
             (b2 := (nv 0 + 1) * (2 * nv 7 + 1740 * nv 4 + 16384 * nv 1 + 16384 * nv 2))
             (h1 := 0 + (2 * nv 8 + 1740 * nv 5 + 11 * nv 1 + 11 * nv 2 + 110) +
               nv 0 * (2 * nv 8 + 1740 * nv 5 + 11 * nv 1 + 11 * nv 2 + 112))
             (h2 := (nv 0 + 1) * (2 * nv 8 + 1740 * nv 5 + 11 * nv 1 + 11 * nv 2 + 112))⟩

theorem eval_scanInitDh1Fn
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    (spkPows advPows : List (Bytes × Bytes)) (U V : Bytes) (ss : List (KeyIndInitiatorEntry S))
    {fuel : Nat} (hFuel : ss.length + max spkPows.length advPows.length + 2 ≤ fuel) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel scanInitDh1Fn.body
      (mkCalleeEnv [.bytes U, .bytes V, .list (spkPows.map bytesPairToFVal),
        .list (advPows.map bytesPairToFVal), .list (ss.map initSessToFVal)])
      (scanInitDh1Spec emitPrim emitDdh spkPows advPows U V ss)
      (fun res e' c => e' 0 = optToFVal FVal.bytes res ∧ c.q ≤ 3 * ss.length ∧
        (∀ z, EmitShort emitPrim → res = some z → z.length ≤ 2 ^ 14) ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
          (∀ p ∈ spkPows, p.1.length ≤ maxB) → (∀ p ∈ advPows, p.1.length ≤ maxB) →
          (∀ s ∈ ss, s.peerSpkPk.length ≤ maxB ∧ s.hdr.ikAPk.length ≤ maxB) →
          CostLe c (3 * ss.length)
            (ss.length * (2 * primUnitStep (cS + 2) maxB + 1740 * cS + 11 * spkPows.length + 11 * advPows.length + 100) + 10)
            (ss.length * (2 * primUnitBulk cB maxB + 1740 * cB + 2 ^ 14 * spkPows.length + 2 ^ 14 * advPows.length))
            (ss.length * (2 * primUnitHeap (cH + 3) maxB + 1740 * cH + 11 * spkPows.length + 11 * advPows.length + 112) + 10))) := by
  refine EvalOk.peel_prefix (n := 5) (cPre := { steps := 5, heap := 8 }) rfl ?_
  refine (evalOk_seq_k (comp2 := pure)
    (eval_scanInitDh1_loop hO hC cfg S b spkPows advPows U V ss _ fuel hFuel rfl rfl rfl rfl rfl
      (by simp only [Function.update_self, List.isEmpty_map]) rfl)
    fun res e2 c2 ⟨he27, hq2, hZLen, hB2⟩ => ?_).conseq (bind_pure _) fun _ _ _ h => h
  refine EvalOk.of_evalPureBlock (s := .mov 0 7) (c := { steps := 1 }) rfl ?_
  exact ⟨by rw [Function.update_self, he27],
     by simp only [fcost_add_q, Nat.zero_add, Nat.add_zero]; exact hq2, hZLen,
     fun {maxB} hSh hM hSP hAP hSS =>
       ((CostLe.of_sh 5 8).add ((hB2 hSh hM hSP hAP hSS).add CostLe.of_step1)).poly_mono
         [ss.length, spkPows.length, advPows.length, cS, cB, cH,
          primUnitStep (cS + 2) maxB, primUnitBulk cB maxB, primUnitHeap (cH + 3) maxB]
         (q1 := 0 + (3 * nv 0 + 0)) (q2 := 3 * nv 0)
         (s1 := 5 + ((nv 0 * (2 * nv 6 + 1740 * nv 3 + 11 * nv 1 + 11 * nv 2 + 100) + 1) + 1))
         (s2 := nv 0 * (2 * nv 6 + 1740 * nv 3 + 11 * nv 1 + 11 * nv 2 + 100) + 10)
         (b1 := 0 + (nv 0 * (2 * nv 7 + 1740 * nv 4 + 16384 * nv 1 + 16384 * nv 2) + 0))
         (b2 := nv 0 * (2 * nv 7 + 1740 * nv 4 + 16384 * nv 1 + 16384 * nv 2))
         (h1 := 8 + (nv 0 * (2 * nv 8 + 1740 * nv 5 + 11 * nv 1 + 11 * nv 2 + 112) + 0))
         (h2 := nv 0 * (2 * nv 8 + 1740 * nv 5 + 11 * nv 1 + 11 * nv 2 + 112) + 10)⟩

end CdhScanHelpers

end

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalCdhScan
