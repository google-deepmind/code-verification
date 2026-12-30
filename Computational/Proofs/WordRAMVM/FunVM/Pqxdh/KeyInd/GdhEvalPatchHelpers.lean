/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalCoreHelpers -- proof-setup: allow-public-import

/-!
# Evaluation Proofs for GDH Patch & DDH-Matching Helpers (`56..59`)

Proves `EvalOk` with exact `Nat` step/bulk/query/heap bounds for:
* Section 0: Reusable `eval_call_prim`, `eval_call_sigSign`, `eval_call_guardDdh` wrappers
* `56` `computePosFn` (`computePosSpec`, `q ≤ 2` prim)
* `57` `ddhEqFn` (`posLenCap`, `ddhEqSpec`, `q ≤ 1` guarded DDH)
* `58` `fgEntryMatchesFn` (`fgQueryCap`, `ddhEqOptSpec`, `fgEntryMatchesSpec`, `q ≤ 4` guarded DDH)
* `59` `fgFindMatchFn` (`fgFindMatchSpec`, `q ≤ 4 * L.length` guarded DDH)
-/

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalPatchHelpers

public section

open _root_.SignalPqxdh (Bytes DdhQuery DRKey PrimQuery QueryBudget Setup SigQuery primSpec)
open _root_.SignalPqxdh.Security.FgGapDh (FgPatchEntry FgPoS)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FBinOp FCost FEnv FProg FStmt FVal FVar
  OracleHandler evalFStmt evalPureAtom mkCalleeEnv)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Avl (seqList)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (drKeyToFVal idPrimIsCanonical idPrimPow8
  idPrimX25519 optToFVal primAnsCap primAnsToFVal primQueryArgs primQueryCap primQueryTag)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib (HandlesSigDdhOracle
  eval_guardDdhOracle_ok guardDdhSpec primSigDdhFnOf)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg (cryptoBaseId)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase (EvalOk evalPureBlock
  evalPurePrefix primCapBound shortAns_pow8_len shortAns_x25519_len)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers (EmitShort
  fcost_add_bulk fcost_add_heap fcost_add_q fcost_add_steps primCap_isCanonical_le primCap_pow8_le
  primCap_x25519_le primUnitBulk primUnitHeap primUnitStep)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhProg (GdhCfg computePosFn ddhEqFn
  fgEntryMatchesFn fgFindMatchFn gdhFProg idDdhEq idFgEntryMatches idGdhGuardDdh idGdhSigSign)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalBase (NExpr SigDdhCostBounded
  env_eq_update env_patch evalOk_seq_call evalOk_seq_k evalOk_whileTrue_k evalPureBlock_bytesEq
  evalPureBlock_ifTrue_false evalPureBlock_ifTrue_true evalPureBlock_seq
  eval_primSigDdh_ok_in eval_sigSign_ok_in fgEntryBytesLe fgPatchEntryToFVal fgPoSBytesLe
  fgPoSToFVal gdhFProg_get_ddhEq gdhFProg_get_fgEntryMatches gdhFProg_get_guardDdh
  gdhFProg_get_prim gdhFProg_get_sigSign nv)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalCoreHelpers (CostLe add_comm_assoc4
  fcost_call_q len14_le_maxB mul_succ_add mul_succ_add0 prim64_bulk_le prim64_heap_le
  prim64_step_le two_mul_eq)

section Helpers

variable {ι : Type} {W : OracleSpec ι}
  {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
  {emitSig : (q : SigQuery) → OracleComp (unifSpec + W) Bytes}
  {emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool}
  {oracleSem : OracleHandler W} {qCostPrim qCostSig qCostDdh} {cS cB cH : Nat}

/-! ## 0. Generic Oracle Call Wrappers for `gdhFProg` -/

theorem eval_call_prim
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {dst : FVar} {args : List FVar} {env : FEnv} {fuel : Nat}
    (q : PrimQuery) (hFuel : 1 ≤ fuel)
    (hAr : args.length = (primSigDdhFnOf q).arity)
    (hArgs : args.map env = primQueryArgs q) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel (.call dst (cryptoBaseId + primQueryTag q) args) env
      (emitPrim q)
      (fun a e' c => e' = Function.update env dst (primAnsToFVal q a) ∧
        a ∈ support (emitPrim q) ∧ c.q ≤ 1 ∧
        (∀ {maxB : Nat}, 2 ^ 17 ≤ maxB →
          primQueryCap q + primAnsCap q + 1 ≤ primCapBound maxB →
          CostLe c 1 (primUnitStep (cS + 2) maxB + (args.length + 2))
            (primUnitBulk cB maxB) (primUnitHeap (cH + 3) maxB))) := by
  obtain ⟨f0, rfl⟩ : ∃ f0, fuel = f0 + 1 := ⟨fuel - 1, (Nat.sub_add_cancel hFuel).symm⟩
  refine EvalOk.call (gdhFProg_get_prim cfg S b q) hAr ?_
  rw [hArgs]
  refine (eval_primSigDdh_ok_in hO hC (gdhFProg cfg S b) f0 q).conseq rfl
    fun a e0 c0 ⟨h0, hSup, hq, hB⟩ => ⟨by rw [h0], hSup, by rw [fcost_call_q]; exact hq,
      fun hM hCap => by
        rcases hB hM hCap with ⟨hS, hBk, hH⟩
        exact CostLe.add_call ⟨hq, Nat.le_trans hS prim64_step_le, Nat.le_trans hBk prim64_bulk_le,
          Nat.le_trans hH prim64_heap_le⟩⟩

theorem eval_call_sigSign
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {dst vMsg : FVar} {msg : Bytes} {env : FEnv} {fuel : Nat}
    (hFuel : 1 ≤ fuel) (hvMsg : env vMsg = .bytes msg) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel (.call dst idGdhSigSign [vMsg]) env
      (emitSig (.sign msg))
      (fun sig e' c => e' = Function.update env dst (.bytes sig) ∧
        sig ∈ support (emitSig (.sign msg)) ∧ c.q ≤ 1 ∧
        (∀ {maxB : Nat}, 2 ^ 17 ≤ maxB → msg.length ≤ maxB + 1 →
          CostLe c 1 (primUnitStep (cS + 2) maxB + 4) (primUnitBulk cB maxB)
            (primUnitHeap (cH + 3) maxB))) := by
  obtain ⟨f0, rfl⟩ : ∃ f0, fuel = f0 + 1 := ⟨fuel - 1, (Nat.sub_add_cancel hFuel).symm⟩
  refine EvalOk.call (gdhFProg_get_sigSign cfg S b) rfl ?_
  rw [List.map_cons, List.map_nil, hvMsg]
  refine (eval_sigSign_ok_in hO hC (gdhFProg cfg S b) f0 msg).conseq rfl
    fun sig e0 c0 ⟨h0, hSup, hq, hB⟩ => ⟨by rw [h0], hSup, by rw [fcost_call_q]; exact hq,
      fun hM hm => by
        rcases hB hM hm with ⟨hS, hBk, hH⟩
        have hc0 : CostLe c0 1 (primUnitStep (cS + 2) _) (primUnitBulk cB _) (primUnitHeap (cH + 3) _) :=
          ⟨hq, Nat.le_trans (Nat.le_trans hS (Nat.add_le_add_left (by decide : 12 ≤ 32) _)) prim64_step_le,
            Nat.le_trans hBk prim64_bulk_le,
            Nat.le_trans (Nat.le_trans hH (Nat.add_le_add_left (by decide : 20 ≤ 48) _)) prim64_heap_le⟩
        exact hc0.add_call.mono (Nat.le_refl 1)
          (Nat.add_le_add_left (by decide : 3 ≤ 4) _) (Nat.le_refl _) (Nat.le_refl _)⟩

theorem eval_call_guardDdh
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {dst vX vY vZ : FVar} {X Y Z : Bytes} {env : FEnv} {fuel : Nat}
    (hFuel : 1 ≤ fuel) (hX : env vX = .bytes X) (hY : env vY = .bytes Y) (hZ : env vZ = .bytes Z) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel (.call dst idGdhGuardDdh [vX, vY, vZ]) env
      (guardDdhSpec emitDdh X Y Z)
      (fun eq e' c => e' = Function.update env dst (.bool eq) ∧
        CostLe c 1 (37 + 1740 * cS) (1740 * cB) (50 + 1740 * cH)) := by
  obtain ⟨f0, rfl⟩ : ∃ f0, fuel = f0 + 1 := ⟨fuel - 1, (Nat.sub_add_cancel hFuel).symm⟩
  refine EvalOk.call (gdhFProg_get_guardDdh cfg S b) rfl ?_
  rw [List.map_cons, List.map_cons, List.map_cons, List.map_nil, hX, hY, hZ]
  refine (eval_guardDdhOracle_ok hO hC.ddh (gdhFProg cfg S b) f0 X Y Z).conseq rfl
    fun eq e0 c0 ⟨h0, hq, hS, hBk, hH⟩ =>
      ⟨by rw [h0], (CostLe.add_call ⟨hq, hS, hBk, hH⟩).mono (Nat.le_refl 1)
        (by rw [Nat.add_right_comm 32]; exact Nat.add_le_add_right (by decide : 32 + 5 ≤ 37) _)
        (Nat.le_refl _) (Nat.le_refl _)⟩

/-! ## 1. `56` `computePosFn` -/

/-- Monadic specification matching `computePosFn` (`56`) and `computeTwoSideOrPairPos`. -/
@[expose] def computePosSpec
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (sk1 sk2 pk1 pk2 : Bytes) : OracleComp (unifSpec + W) FgPoS :=
  if !sk1.isEmpty then do
    let z ← emitPrim (.x25519 sk1 pk2)
    let c ← emitPrim (.isCanonical z)
    pure (.secret z c)
  else if !sk2.isEmpty then do
    let z ← emitPrim (.x25519 sk2 pk1)
    let c ← emitPrim (.isCanonical z)
    pure (.secret z c)
  else do
    let w1 ← emitPrim (.pow8 pk1)
    let w2 ← emitPrim (.pow8 pk2)
    pure (.pair pk1 pk2 w1 w2)

private theorem eval_computePos_secretBranch
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {vSk vPk : FVar} {sk pk : Bytes} {env : FEnv} {fuel : Nat}
    (hFuel : 1 ≤ fuel) (hvSk : env vSk = .bytes sk) (hvPk : env vPk = .bytes pk) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel
      (seqList [.call 7 (cryptoBaseId + idPrimX25519) [vSk, vPk],
        .call 8 (cryptoBaseId + idPrimIsCanonical) [7], .mkTuple 7 [7, 8], .mkTag 0 0 7])
      env
      (do let z ← emitPrim (.x25519 sk pk); let c ← emitPrim (.isCanonical z); pure (.secret z c))
      (fun pos e' c => e' 0 = fgPoSToFVal pos ∧ c.q ≤ 2 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → fgPoSBytesLe maxB pos) ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
          sk.length ≤ maxB → pk.length ≤ maxB →
          CostLe c 2 (2 * primUnitStep (cS + 2) maxB + 12) (2 * primUnitBulk cB maxB)
            (2 * primUnitHeap (cH + 3) maxB + 12))) := by
  refine evalOk_seq_k (eval_call_prim hO hC cfg S b (dst := 7) (args := [vSk, vPk]) (env := env)
    (.x25519 sk pk) hFuel rfl (by simp only [List.map_cons, List.map_nil, hvSk, hvPk, primQueryArgs]))
    fun z e1 c1 ⟨he1, hSup, hq1, hB1⟩ => ?_
  subst he1
  refine evalOk_seq_k (eval_call_prim hO hC cfg S b (dst := 8) (args := [7]) (.isCanonical z) hFuel rfl rfl)
    fun bCan e2 c2 ⟨he2, _, hq2, hB2⟩ => ?_
  subst he2
  refine EvalOk.of_evalPureBlock (s := seqList [.mkTuple 7 [7, 8], .mkTag 0 0 7]) (c := { steps := 4, heap := 7 }) rfl
    ⟨rfl, by simp only [fcost_add_q, Nat.add_zero]; exact Nat.add_le_add hq1 hq2,
      fun hSh hM => len14_le_maxB (shortAns_x25519_len (hSh (.x25519 sk pk) z hSup)) hM,
      fun {maxB} hSh hM hSk hPk => by
        have hZ := len14_le_maxB (shortAns_x25519_len (hSh (.x25519 sk pk) z hSup)) hM
        exact ((hB1 hM (primCap_x25519_le hSk hPk)).add ((hB2 hM (primCap_isCanonical_le hZ)).add (CostLe.of_sh 4 7))).poly_mono
          [primUnitStep (cS + 2) maxB, primUnitBulk cB maxB, primUnitHeap (cH + 3) maxB]
          (q1 := 1 + (1 + 0)) (q2 := 2)
          (s1 := (nv 0 + 4) + ((nv 0 + 3) + 4)) (s2 := 2 * nv 0 + 12)
          (b1 := nv 1 + (nv 1 + 0)) (b2 := 2 * nv 1)
          (h1 := nv 2 + (nv 2 + 7)) (h2 := 2 * nv 2 + 12)⟩

theorem eval_computePosFn
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    (sk1 sk2 pk1 pk2 : Bytes) {fuel : Nat} (hFuel : 1 ≤ fuel) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel computePosFn.body
      (mkCalleeEnv [.bytes sk1, .bytes sk2, .bytes pk1, .bytes pk2])
      (computePosSpec emitPrim sk1 sk2 pk1 pk2)
      (fun pos e' c => e' 0 = fgPoSToFVal pos ∧ c.q ≤ 2 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
          pk1.length ≤ maxB → pk2.length ≤ maxB → fgPoSBytesLe maxB pos) ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
          sk1.length ≤ maxB → sk2.length ≤ maxB → pk1.length ≤ maxB → pk2.length ≤ maxB →
          CostLe c 2 (2 * primUnitStep (cS + 2) maxB + 24) (2 * primUnitBulk cB maxB)
            (2 * primUnitHeap (cH + 3) maxB + 32))) := by
  cases sk1 with
  | cons a1 as1 =>
    refine EvalOk.peel_prefix (n := 4) (cPre := { steps := 4, heap := 8 }) rfl ?_
    refine EvalOk.ifTrue_true rfl ?_
    refine (eval_computePos_secretBranch hO hC cfg S b hFuel rfl rfl).conseq rfl
      fun pos e' c ⟨h0, hq, hPosB, hCB⟩ =>
        ⟨h0, by simp only [fcost_add_q, Nat.zero_add]; exact hq,
          fun hSh hM _ _ => hPosB hSh hM,
          fun {maxB} hSh hM hSk1 _ _ hPk2 =>
            ((CostLe.of_sh 4 8).add (CostLe.of_step1.add (hCB hSh hM hSk1 hPk2))).poly_mono
              [primUnitStep (cS + 2) maxB, primUnitBulk cB maxB, primUnitHeap (cH + 3) maxB]
              (q1 := 0 + (0 + 2)) (q2 := 2) (s1 := 4 + (1 + (2 * nv 0 + 12))) (s2 := 2 * nv 0 + 24)
              (b1 := 0 + (0 + 2 * nv 1)) (b2 := 2 * nv 1) (h1 := 8 + (0 + (2 * nv 2 + 12))) (h2 := 2 * nv 2 + 32)⟩
  | nil =>
    refine EvalOk.peel_prefix (n := 4) (cPre := { steps := 4, heap := 8 }) rfl ?_
    refine EvalOk.ifTrue_false rfl ?_
    cases sk2 with
    | cons a2 as2 =>
      refine EvalOk.peel_prefix (n := 3) (cPre := { steps := 3, heap := 6 }) rfl ?_
      refine EvalOk.ifTrue_true rfl ?_
      refine (eval_computePos_secretBranch hO hC cfg S b hFuel rfl rfl).conseq rfl
        fun pos e' c ⟨h0, hq, hPosB, hCB⟩ =>
          ⟨h0, by simp only [fcost_add_q, Nat.zero_add]; exact hq,
            fun hSh hM _ _ => hPosB hSh hM,
            fun {maxB} hSh hM _ hSk2 hPk1 _ =>
              ((CostLe.of_sh 4 8).add (CostLe.of_step1.add ((CostLe.of_sh 3 6).add (CostLe.of_step1.add (hCB hSh hM hSk2 hPk1))))).poly_mono
                [primUnitStep (cS + 2) maxB, primUnitBulk cB maxB, primUnitHeap (cH + 3) maxB]
                (q1 := 0 + (0 + (0 + (0 + 2)))) (q2 := 2)
                (s1 := 4 + (1 + (3 + (1 + (2 * nv 0 + 12))))) (s2 := 2 * nv 0 + 24)
                (b1 := 0 + (0 + (0 + (0 + 2 * nv 1)))) (b2 := 2 * nv 1)
                (h1 := 8 + (0 + (6 + (0 + (2 * nv 2 + 12))))) (h2 := 2 * nv 2 + 32)⟩
    | nil =>
      refine EvalOk.peel_prefix (n := 3) (cPre := { steps := 3, heap := 6 }) rfl ?_
      refine EvalOk.ifTrue_false rfl ?_
      refine evalOk_seq_k (eval_call_prim hO hC cfg S b (dst := 7) (args := [2]) (.pow8 pk1) hFuel rfl rfl)
        fun w1 e3 c3 ⟨he3, hSup1, hq3, hB3⟩ => ?_
      subst he3
      refine evalOk_seq_k (eval_call_prim hO hC cfg S b (dst := 8) (args := [3]) (.pow8 pk2) hFuel rfl rfl)
        fun w2 e4 c4 ⟨he4, hSup2, hq4, hB4⟩ => ?_
      subst he4
      refine EvalOk.of_evalPureBlock (s := seqList [.mkTuple 7 [2, 3, 7, 8], .mkTag 0 1 7]) (c := { steps := 6, heap := 9 }) rfl
        ⟨rfl, by simp only [fcost_add_q, Nat.zero_add, Nat.add_zero]; exact Nat.add_le_add hq3 hq4,
          fun hSh hM hPk1 hPk2 => ⟨hPk1, hPk2,
            len14_le_maxB (shortAns_pow8_len (hSh (.pow8 pk1) w1 hSup1)) hM,
            len14_le_maxB (shortAns_pow8_len (hSh (.pow8 pk2) w2 hSup2)) hM⟩,
          fun {maxB} _ hM _ _ hPk1 hPk2 =>
            ((CostLe.of_sh 4 8).add (CostLe.of_step1.add ((CostLe.of_sh 3 6).add (CostLe.of_step1.add
              ((hB3 hM (primCap_pow8_le hPk1)).add ((hB4 hM (primCap_pow8_le hPk2)).add (CostLe.of_sh 6 9))))))).poly_mono
              [primUnitStep (cS + 2) maxB, primUnitBulk cB maxB, primUnitHeap (cH + 3) maxB]
              (q1 := 0 + (0 + (0 + (0 + (1 + (1 + 0)))))) (q2 := 2)
              (s1 := 4 + (1 + (3 + (1 + ((nv 0 + 3) + ((nv 0 + 3) + 6)))))) (s2 := 2 * nv 0 + 24)
              (b1 := 0 + (0 + (0 + (0 + (nv 1 + (nv 1 + 0)))))) (b2 := 2 * nv 1)
              (h1 := 8 + (0 + (6 + (0 + (nv 2 + (nv 2 + 9)))))) (h2 := 2 * nv 2 + 32)⟩

/-! ## 2. `57` `ddhEqFn` -/

/-- Bulk-comparison length cap on the left `FgPoS` operand of `ddhEqFn`. -/
@[expose] def posLenCap : FgPoS → Nat
  | .secret z _ => z.length
  | .pair _ _ w1 w2 => w1.length + w2.length

theorem posLenCap_le_of_bytesLe {B : Nat} : ∀ {p : FgPoS}, fgPoSBytesLe B p → posLenCap p ≤ 2 * B
  | .secret _ _, hz => Nat.le_trans hz (by rw [two_mul_eq]; exact Nat.le_add_right B B)
  | .pair _ _ _ _, ⟨_, _, hw1, hw2⟩ => by rw [two_mul_eq]; exact Nat.add_le_add hw1 hw2

/-- Monadic specification matching `ddhEqFn` (`57`) using `guardDdhSpec`. -/
@[expose] def ddhEqSpec
    (emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool) :
    FgPoS → FgPoS → OracleComp (unifSpec + W) Bool
  | .secret z1 _, .secret z2 _ => pure (z1 == z2)
  | .pair _ _ w1 w2, .pair _ _ w3 w4 =>
    pure ((w1 == w3 && w2 == w4) || (w1 == w4 && w2 == w3))
  | .pair pk1 pk2 _ _, .secret z isCanon =>
    if isCanon then guardDdhSpec emitDdh pk1 pk2 z else pure false
  | .secret z isCanon, .pair pk1 pk2 _ _ =>
    if isCanon then guardDdhSpec emitDdh pk1 pk2 z else pure false

private theorem eval_ddhEq_guardBranch
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {vSec vPair : FVar} {z pk1 pk2 w1 w2 : Bytes} {isCanon : Bool} {env : FEnv} {fuel : Nat}
    (hFuel : 1 ≤ fuel) (hvP7 : vPair ≠ 7) (hvP8 : vPair ≠ 8)
    (hvSec : env vSec = fgPoSToFVal (.secret z isCanon))
    (hvPair : env vPair = fgPoSToFVal (.pair pk1 pk2 w1 w2)) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel
      (seqList [.getPay 7 vSec, .getField 8 7 1,
        .ifTrue 8 (seqList [.getField 7 7 0, .getPay 9 vPair, .getField 10 9 0, .getField 11 9 1,
          .call 0 idGdhGuardDdh [10, 11, 7]]) (.constBool 0 false)])
      env
      (if isCanon then guardDdhSpec emitDdh pk1 pk2 z else pure false)
      (fun eq e' c => e' 0 = .bool eq ∧
        CostLe c 1 (48 + 1740 * cS) (1740 * cB) (56 + 1740 * cH)) := by
  have hPre : evalPurePrefix 2
      (seqList [.getPay 7 vSec, .getField 8 7 1,
        .ifTrue 8 (seqList [.getField 7 7 0, .getPay 9 vPair, .getField 10 9 0, .getField 11 9 1,
          .call 0 idGdhGuardDdh [10, 11, 7]]) (.constBool 0 false)]) env {} =
      some (.ifTrue 8 (seqList [.getField 7 7 0, .getPay 9 vPair, .getField 10 9 0, .getField 11 9 1,
        .call 0 idGdhGuardDdh [10, 11, 7]]) (.constBool 0 false),
        Function.update (Function.update env 7 (.tuple [.bytes z, .bool isCanon])) 8 (.bool isCanon),
        { steps := 2 }) := by
    rw [env_eq_update hvSec]; simp only [seqList, evalPurePrefix, evalPureBlock, evalPureAtom,
      fgPoSToFVal, Function.update_self, Option.map_some, List.getElem?_cons_zero, List.getElem?_cons_succ]; rfl
  refine EvalOk.peel_prefix hPre ?_
  cases isCanon with
  | false =>
    refine EvalOk.ifTrue_false (by rw [Function.update_self])
      (EvalOk.of_evalPureBlock (s := .constBool 0 false) rfl ⟨rfl,
        by decide, Nat.le_trans (by decide : 4 ≤ 48) (Nat.le_add_right 48 _),
        Nat.zero_le _, Nat.le_trans (by decide : 2 ≤ 56) (Nat.le_add_right 56 _)⟩)
  | true =>
    refine EvalOk.ifTrue_true (by rw [Function.update_self]) ?_
    have hPair1 : Function.update (Function.update env 7 (.tuple [.bytes z, .bool true])) 8 (.bool true) vPair =
        fgPoSToFVal (.pair pk1 pk2 w1 w2) := by
      rw [Function.update_of_ne hvP8, Function.update_of_ne hvP7, hvPair]
    have hPre2 : evalPurePrefix 4
        (seqList [.getField 7 7 0, .getPay 9 vPair, .getField 10 9 0, .getField 11 9 1,
          .call 0 idGdhGuardDdh [10, 11, 7]])
        (Function.update (Function.update env 7 (.tuple [.bytes z, .bool true])) 8 (.bool true)) {} =
        some (.call 0 idGdhGuardDdh [10, 11, 7],
          Function.update (Function.update (Function.update (Function.update
            (Function.update (Function.update env 7 (.tuple [.bytes z, .bool true])) 8 (.bool true))
            7 (.bytes z)) 9 (.tuple [.bytes pk1, .bytes pk2, .bytes w1, .bytes w2]))
            10 (.bytes pk1)) 11 (.bytes pk2), { steps := 4 }) := by
      simp only [seqList, evalPurePrefix, evalPureBlock, evalPureAtom, fgPoSToFVal,
        Function.update_of_ne hvP7, hPair1, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte,
        Option.map_some, List.getElem?_cons_zero, List.getElem?_cons_succ]; rfl
    refine EvalOk.peel_prefix hPre2 ?_
    refine (eval_call_guardDdh hO hC cfg S b hFuel rfl rfl rfl).conseq rfl
      fun eq e3 c3 ⟨he3, hc3⟩ => ⟨by rw [he3, Function.update_self],
        ((CostLe.of_stepk 2).add (CostLe.of_step1.add ((CostLe.of_stepk 4).add hc3))).poly_mono [cS, cB, cH]
          (q1 := 0 + (0 + (0 + 1))) (q2 := 1)
          (s1 := 2 + (1 + (4 + (37 + 1740 * nv 0)))) (s2 := 48 + 1740 * nv 0)
          (b1 := 0 + (0 + (0 + 1740 * nv 1))) (b2 := 1740 * nv 1)
          (h1 := 0 + (0 + (0 + (50 + 1740 * nv 2)))) (h2 := 56 + 1740 * nv 2)⟩

private theorem eval_ddhEq_pairElse {p : FProg} {fuel : Nat} {w1 w2 w3 w4 : Bytes} {env : FEnv}
    (h9 : env 9 = .bytes w1) (h10 : env 10 = .bytes w2)
    (h11 : env 11 = .bytes w3) (h12 : env 12 = .bytes w4) :
    EvalOk oracleSem p fuel
      (seqList [.bytesEq 6 9 12, .ifTrue 6 (.bytesEq 6 10 11) .skip, .mov 0 6]) env
      (pure (w1 == w4 && w2 == w3))
      (fun eq e' c => e' 0 = .bool eq ∧ CostLe c 0 5 (w1.length + w2.length) 4) := by
  let e0 := Function.update (Function.update (Function.update (Function.update env 9 (.bytes w1))
    10 (.bytes w2)) 11 (.bytes w3)) 12 (.bytes w4)
  have hE : env = e0 := env_patch (env_patch (env_patch (env_patch rfl h9) h10) h11) h12
  rw [hE]
  refine EvalOk.seq_pureBlock (evalPureBlock_bytesEq (e := e0) rfl rfl) ?_
  by_cases h14 : w1 = w4
  · refine EvalOk.seq_pureBlock (evalPureBlock_ifTrue_true (by rw [Function.update_self, decide_eq_true h14])
      (evalPureBlock_bytesEq rfl rfl)) ?_
    refine EvalOk.of_evalPureBlock (s := .mov 0 6) rfl
      ⟨by simp only [Function.update_self, beq_iff_eq.mpr h14, Bool.true_and]; cases h23 : (w2 == w3) <;> simp_all,
       by simp only [fcost_add_q]; decide, by simp only [fcost_add_steps]; decide,
       by simp only [fcost_add_bulk, Nat.zero_add, Nat.add_zero]; exact Nat.add_le_add (Nat.min_le_left _ _) (Nat.min_le_left _ _),
       by simp only [fcost_add_heap]; decide⟩
  · refine EvalOk.seq_pureBlock (evalPureBlock_ifTrue_false (by rw [Function.update_self, decide_eq_false h14])
      (k := {}) rfl) ?_
    refine EvalOk.of_evalPureBlock (s := .mov 0 6) rfl
      ⟨by simp only [Function.update_self, beq_false_of_ne h14, Bool.false_and, decide_eq_false h14],
       by simp only [fcost_add_q]; decide, by simp only [fcost_add_steps]; decide,
       by simp only [fcost_add_bulk, Nat.add_zero]; exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_add_right _ _),
       by simp only [fcost_add_heap]; decide⟩

theorem eval_ddhEqFn
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    (p1 p2 : FgPoS) {fuel : Nat} (hFuel : 1 ≤ fuel) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel ddhEqFn.body
      (mkCalleeEnv [fgPoSToFVal p1, fgPoSToFVal p2])
      (ddhEqSpec emitDdh p1 p2)
      (fun eq e' c => e' 0 = .bool eq ∧
        CostLe c 1 (56 + 1740 * cS) (1740 * cB + 2 * posLenCap p1) (72 + 1740 * cH)) := by
  cases p1 with
  | secret z1 c1' =>
    cases p2 with
    | secret z2 c2' =>
      refine EvalOk.peel_prefix (n := 5) (cPre := { steps := 5, heap := 10 }) rfl ?_
      refine EvalOk.ifTrue_true rfl (EvalOk.ifTrue_true rfl ?_)
      refine EvalOk.peel_prefix (n := 4) (cPre := { steps := 4 }) rfl ?_
      refine EvalOk.of_evalPureBlock (evalPureBlock_bytesEq rfl rfl)
        ⟨by cases h : (z1 == z2) <;> simp_all,
          by simp only [fcost_add_q]; decide,
          by simp only [fcost_add_steps]; exact Nat.le_trans (by decide : 12 ≤ 56) (Nat.le_add_right 56 _),
          by simp only [fcost_add_bulk, Nat.zero_add, posLenCap, two_mul_eq]
             exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_trans (Nat.le_add_right z1.length z1.length) (Nat.le_add_left _ _)),
          by simp only [fcost_add_heap]; exact Nat.le_trans (by decide : 12 ≤ 72) (Nat.le_add_right 72 _)⟩
    | pair pk1 pk2 w1 w2 =>
      refine EvalOk.peel_prefix (n := 5) (cPre := { steps := 5, heap := 10 }) rfl ?_
      refine EvalOk.ifTrue_true rfl (EvalOk.ifTrue_false rfl ?_)
      refine (eval_ddhEq_guardBranch hO hC cfg S b hFuel (by decide) (by decide) rfl rfl).conseq rfl
        fun eq e' c ⟨h0, hc⟩ => ⟨h0,
          ((CostLe.of_sh 5 10).add (CostLe.of_step1.add (CostLe.of_step1.add hc))).poly_mono [cS, cB, cH, posLenCap (.secret z1 c1')]
            (q1 := 0 + (0 + (0 + 1))) (q2 := 1)
            (s1 := 5 + (1 + (1 + (48 + 1740 * nv 0)))) (s2 := 56 + 1740 * nv 0)
            (b1 := 0 + (0 + (0 + 1740 * nv 1))) (b2 := 1740 * nv 1 + 2 * nv 3)
            (h1 := 10 + (0 + (0 + (56 + 1740 * nv 2)))) (h2 := 72 + 1740 * nv 2)⟩
  | pair pk1 pk2 w1 w2 =>
    cases p2 with
    | secret z2 c2' =>
      refine EvalOk.peel_prefix (n := 5) (cPre := { steps := 5, heap := 10 }) rfl ?_
      refine EvalOk.ifTrue_false rfl (EvalOk.ifTrue_true rfl ?_)
      refine (eval_ddhEq_guardBranch hO hC cfg S b hFuel (by decide) (by decide) rfl rfl).conseq rfl
        fun eq e' c ⟨h0, hc⟩ => ⟨h0,
          ((CostLe.of_sh 5 10).add (CostLe.of_step1.add (CostLe.of_step1.add hc))).poly_mono [cS, cB, cH, posLenCap (.pair pk1 pk2 w1 w2)]
            (q1 := 0 + (0 + (0 + 1))) (q2 := 1)
            (s1 := 5 + (1 + (1 + (48 + 1740 * nv 0)))) (s2 := 56 + 1740 * nv 0)
            (b1 := 0 + (0 + (0 + 1740 * nv 1))) (b2 := 1740 * nv 1 + 2 * nv 3)
            (h1 := 10 + (0 + (0 + (56 + 1740 * nv 2)))) (h2 := 72 + 1740 * nv 2)⟩
    | pair pk3 pk4 w3 w4 =>
      refine EvalOk.peel_prefix (n := 5) (cPre := { steps := 5, heap := 10 }) rfl ?_
      refine EvalOk.ifTrue_false rfl (EvalOk.ifTrue_false rfl ?_)
      refine EvalOk.peel_prefix (n := 6) (cPre := { steps := 6 }) rfl ?_
      refine EvalOk.seq_pureBlock (evalPureBlock_bytesEq rfl rfl) ?_
      have hcMid : CostLe { steps := 1, bulk := min w1.length w3.length, heap := 2 } 0 1 w1.length 2 :=
        ⟨Nat.le_refl 0, Nat.le_refl 1, Nat.min_le_left _ _, Nat.le_refl 2⟩
      by_cases h13 : w1 = w3
      · refine EvalOk.seq_pureBlock (evalPureBlock_ifTrue_true (by rw [Function.update_self, decide_eq_true h13])
          (evalPureBlock_bytesEq rfl rfl)) ?_
        have hcM2 : CostLe ({ steps := 1 } + { steps := 1, bulk := min w2.length w4.length, heap := 2 }) 0 2 w2.length 2 :=
          ⟨by simp only [fcost_add_q]; decide, by simp only [fcost_add_steps]; decide,
           by simp only [fcost_add_bulk, Nat.zero_add]; exact Nat.min_le_left _ _, by simp only [fcost_add_heap]; decide⟩
        by_cases h24 : w2 = w4
        · simp only [ddhEqSpec, beq_iff_eq.mpr h13, beq_iff_eq.mpr h24, Bool.and_self, Bool.true_or]
          refine EvalOk.ifTrue_true (by rw [Function.update_self, decide_eq_true h24])
            (EvalOk.of_evalPureBlock (s := .constBool 0 true) rfl ⟨rfl,
              ((CostLe.of_sh 5 10).add (CostLe.of_step1.add (CostLe.of_step1.add ((CostLe.of_stepk 6).add
                (hcMid.add (hcM2.add (CostLe.of_step1.add (CostLe.of_sh 1 2)))))))).poly_mono [cS, cB, cH, w1.length, w2.length]
                (q1 := 0 + (0 + (0 + (0 + (0 + (0 + (0 + 0))))))) (q2 := 1)
                (s1 := 5 + (1 + (1 + (6 + (1 + (2 + (1 + 1))))))) (s2 := 56 + 1740 * nv 0)
                (b1 := 0 + (0 + (0 + (0 + (nv 3 + (nv 4 + (0 + 0))))))) (b2 := 1740 * nv 1 + 2 * (nv 3 + nv 4))
                (h1 := 10 + (0 + (0 + (0 + (2 + (2 + (0 + 2))))))) (h2 := 72 + 1740 * nv 2)⟩)
        · simp only [ddhEqSpec, beq_iff_eq.mpr h13, beq_false_of_ne h24, Bool.and_false, Bool.false_or]
          refine EvalOk.ifTrue_false (by rw [Function.update_self, decide_eq_false h24])
            ((eval_ddhEq_pairElse (w1 := w1) (w2 := w2) (w3 := w3) (w4 := w4) rfl rfl rfl rfl).conseq rfl
              fun _ _ _ ⟨h40, hc4⟩ => ⟨h40,
                ((CostLe.of_sh 5 10).add (CostLe.of_step1.add (CostLe.of_step1.add ((CostLe.of_stepk 6).add
                  (hcMid.add (hcM2.add (CostLe.of_step1.add hc4))))))).poly_mono [cS, cB, cH, w1.length, w2.length]
                  (q1 := 0 + (0 + (0 + (0 + (0 + (0 + (0 + 0))))))) (q2 := 1)
                  (s1 := 5 + (1 + (1 + (6 + (1 + (2 + (1 + 5))))))) (s2 := 56 + 1740 * nv 0)
                  (b1 := 0 + (0 + (0 + (0 + (nv 3 + (nv 4 + (0 + (nv 3 + nv 4)))))))) (b2 := 1740 * nv 1 + 2 * (nv 3 + nv 4))
                  (h1 := 10 + (0 + (0 + (0 + (2 + (2 + (0 + 4))))))) (h2 := 72 + 1740 * nv 2)⟩)
      · refine EvalOk.seq_pureBlock (evalPureBlock_ifTrue_false (by rw [Function.update_self, decide_eq_false h13])
          (k := {}) rfl) ?_
        simp only [ddhEqSpec, beq_false_of_ne h13, Bool.false_and, Bool.false_or]
        refine EvalOk.ifTrue_false (by rw [Function.update_self, decide_eq_false h13])
          ((eval_ddhEq_pairElse (w1 := w1) (w2 := w2) (w3 := w3) (w4 := w4) rfl rfl rfl rfl).conseq rfl
            fun _ _ _ ⟨h40, hc4⟩ => ⟨h40,
              ((CostLe.of_sh 5 10).add (CostLe.of_step1.add (CostLe.of_step1.add ((CostLe.of_stepk 6).add
                (hcMid.add ((CostLe.of_step1.add CostLe.of_zero).add (CostLe.of_step1.add hc4))))))).poly_mono [cS, cB, cH, w1.length, w2.length]
                (q1 := 0 + (0 + (0 + (0 + (0 + (0 + 0 + (0 + 0))))))) (q2 := 1)
                (s1 := 5 + (1 + (1 + (6 + (1 + (1 + 0 + (1 + 5))))))) (s2 := 56 + 1740 * nv 0)
                (b1 := 0 + (0 + (0 + (0 + (nv 3 + (0 + 0 + (0 + (nv 3 + nv 4)))))))) (b2 := 1740 * nv 1 + 2 * (nv 3 + nv 4))
                (h1 := 10 + (0 + (0 + (0 + (2 + (0 + 0 + (0 + 4))))))) (h2 := 72 + 1740 * nv 2)⟩)

/-! ## 3. `58` `fgEntryMatchesFn` -/

/-- Bulk-comparison length cap on an optional `FgPoS`. -/
@[expose] def optPosLenCap : Option FgPoS → Nat
  | none => 0
  | some p => posLenCap p

/-- Total bulk-comparison cap of a patch query `(pos1, pos2, pos3, pos4?, ss)`. -/
@[expose] def fgQueryCap (pos1 pos2 pos3 : FgPoS) (pos4? : Option FgPoS) (ss : Bytes) : Nat :=
  ss.length + posLenCap pos1 + posLenCap pos2 + posLenCap pos3 + optPosLenCap pos4?

theorem fgQueryCap_le_of_bytesLe {B : Nat} {pos1 pos2 pos3 : FgPoS} {pos4? : Option FgPoS} {ss : Bytes}
    (h1 : fgPoSBytesLe B pos1) (h2 : fgPoSBytesLe B pos2) (h3 : fgPoSBytesLe B pos3)
    (h4 : ∀ p, pos4? = some p → fgPoSBytesLe B p) (hSs : ss.length ≤ B) :
    fgQueryCap pos1 pos2 pos3 pos4? ss ≤ 9 * B := by
  have hp4 : optPosLenCap pos4? ≤ 2 * B := by
    cases pos4? with
    | none => exact Nat.zero_le _
    | some p => exact posLenCap_le_of_bytesLe (h4 p rfl)
  have hSum := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hSs
    (posLenCap_le_of_bytesLe h1)) (posLenCap_le_of_bytesLe h2)) (posLenCap_le_of_bytesLe h3)) hp4
  have hEq : B + 2 * B + 2 * B + 2 * B + 2 * B = 9 * B := by
    rw [Nat.add_comm B (2 * B), ← Nat.succ_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
  rwa [hEq] at hSum

/-- On RO queries (all slices `≤ 32` bytes), `fgQueryCap ≤ 160` independently of `maxB`. -/
theorem fgQueryCap_ro_le {z1 z2 z3 ss : Bytes} {c1 c2 c3 : Bool} {pos4? : Option FgPoS}
    (h1 : z1.length ≤ 32) (h2 : z2.length ≤ 32) (h3 : z3.length ≤ 32) (hSs : ss.length ≤ 32)
    (h4 : ∀ p, pos4? = some p → posLenCap p ≤ 32) :
    fgQueryCap (.secret z1 c1) (.secret z2 c2) (.secret z3 c3) pos4? ss ≤ 160 := by
  have hp4 : optPosLenCap pos4? ≤ 32 := by
    cases pos4? with
    | none => exact Nat.zero_le _
    | some p => exact h4 p rfl
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hSs h1) h2) h3) hp4

/-- Monadic specification matching the optional `pos4?` equality check in `fgEntryMatchesFn`. -/
@[expose] def ddhEqOptSpec
    (emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool) :
    Option FgPoS → Option FgPoS → OracleComp (unifSpec + W) Bool
  | none, none => pure true
  | some p1, some p2 => ddhEqSpec emitDdh p1 p2
  | _, _ => pure false

/-- Monadic specification matching `fgEntryMatchesFn` (`58`) and `fgEntryMatches`. -/
@[expose] def fgEntryMatchesSpec
    (emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool)
    (pos1 pos2 pos3 : FgPoS) (pos4? : Option FgPoS) (ss : Bytes)
    (e : FgPatchEntry) : OracleComp (unifSpec + W) Bool := do
  if ss != e.ss then
    return false
  let b1 ← ddhEqSpec emitDdh pos1 e.pos1
  let b2 ← ddhEqSpec emitDdh pos2 e.pos2
  let b3 ← ddhEqSpec emitDdh pos3 e.pos3
  let b4 ← ddhEqOptSpec emitDdh pos4? e.pos4?
  return (b1 && b2 && b3 && b4)

private theorem eval_call_ddhEq
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {dst v1 v2 : FVar} {p1 p2 : FgPoS} {env : FEnv} {fuel : Nat}
    (hFuel : 2 ≤ fuel) (hv1 : env v1 = fgPoSToFVal p1) (hv2 : env v2 = fgPoSToFVal p2) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel (.call dst idDdhEq [v1, v2]) env
      (ddhEqSpec emitDdh p1 p2)
      (fun eq e' c => e' = Function.update env dst (.bool eq) ∧
        CostLe c 1 (60 + 1740 * cS) (1740 * cB + 2 * posLenCap p1) (72 + 1740 * cH)) := by
  obtain ⟨f0, rfl⟩ : ∃ f0, fuel = f0 + 1 :=
    ⟨fuel - 1, (Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 2) hFuel)).symm⟩
  refine EvalOk.call (gdhFProg_get_ddhEq cfg S b) rfl ?_
  rw [List.map_cons, List.map_cons, List.map_nil, hv1, hv2]
  refine (eval_ddhEqFn hO hC cfg S b p1 p2 (Nat.le_of_succ_le_succ hFuel)).conseq rfl
    fun eq e0 c0 ⟨h0, hc0⟩ => ⟨by rw [h0], hc0.add_call.mono (Nat.le_refl 1)
      (by rw [Nat.add_right_comm 56]; exact Nat.add_le_add_right (by decide : 56 + 4 ≤ 60) _)
      (Nat.le_refl _) (Nat.le_refl _)⟩

private def optCheckBody : FStmt :=
  .ifTrue 7 (.natOp 12 .eq 13 14) (seqList [.constNat 14 1, .natOp 7 .eq 13 14,
    .ifTrue 7 (seqList [.getPay 13 3, .getPay 14 8, .call 12 idDdhEq [13, 14]])
      (.constBool 12 false)])

private def and4Body : FStmt :=
  .ifTrue 9 (.ifTrue 10 (.ifTrue 11 (.mov 0 12) (.constBool 0 false)) (.constBool 0 false))
    (.constBool 0 false)

private theorem eval_fgEntryMatches_optPart
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {pos4? e4? : Option FgPoS} {b1 b2 b3 : Bool} {env : FEnv} {fuel : Nat}
    (hFuel : 2 ≤ fuel)
    (h3 : env 3 = optToFVal fgPoSToFVal pos4?) (h8 : env 8 = optToFVal fgPoSToFVal e4?)
    (h9 : env 9 = .bool b1) (h10 : env 10 = .bool b2) (h11 : env 11 = .bool b3) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel
      (seqList [.getTag 12 3, .getTag 13 8, .constNat 14 0, .natOp 7 .eq 12 14,
        optCheckBody, and4Body])
      env
      (do let b4 ← ddhEqOptSpec emitDdh pos4? e4?; pure (b1 && b2 && b3 && b4))
      (fun eq e' c => e' 0 = .bool eq ∧
        CostLe c 1 (76 + 1740 * cS) (1740 * cB + 2 * optPosLenCap pos4?) (88 + 1740 * cH)) := by
  have hFin : ∀ (b4 : Bool) {envF : FEnv},
      envF 9 = .bool b1 → envF 10 = .bool b2 → envF 11 = .bool b3 → envF 12 = .bool b4 →
      EvalOk oracleSem (gdhFProg cfg S b) fuel and4Body envF (pure (b1 && b2 && b3 && b4))
        (fun eq e' c => e' 0 = .bool eq ∧ CostLe c 0 4 0 4) := by
    intro b4 envF hf9 hf10 hf11 hf12
    rw [env_patch (env_patch (env_patch (env_patch rfl hf9) hf10) hf11) hf12]
    cases b1 <;> cases b2 <;> cases b3 <;>
      exact EvalOk.of_evalPureBlock rfl ⟨rfl, by decide, by decide, by decide, by decide⟩
  have hE := env_patch (env_patch (env_patch (env_patch (env_patch rfl h3) h8) h9) h10) h11
  cases pos4? with
  | none =>
    cases e4? with
    | none =>
      refine EvalOk.peel_prefix (n := 5) (cPre := { steps := 6, heap := 10 }) (by rw [hE]; rfl) ?_
      refine (hFin true rfl rfl rfl rfl).conseq (by simp only [ddhEqOptSpec, pure_bind]) fun _ _ _ ⟨h20, hc2⟩ => ⟨h20,
        ((CostLe.of_sh 6 10).add hc2).poly_mono [cS, cB, cH]
          (q1 := 0 + 0) (q2 := 1) (s1 := 6 + 4) (s2 := 76 + 1740 * nv 0)
          (b1 := 0 + 0) (b2 := 1740 * nv 1 + 2 * 0) (h1 := 10 + 4) (h2 := 88 + 1740 * nv 2)⟩
    | some e4 =>
      refine EvalOk.peel_prefix (n := 5) (cPre := { steps := 6, heap := 10 }) (by rw [hE]; rfl) ?_
      refine (hFin false rfl rfl rfl rfl).conseq (by simp only [ddhEqOptSpec, pure_bind]) fun _ _ _ ⟨h20, hc2⟩ => ⟨h20,
        ((CostLe.of_sh 6 10).add hc2).poly_mono [cS, cB, cH]
          (q1 := 0 + 0) (q2 := 1) (s1 := 6 + 4) (s2 := 76 + 1740 * nv 0)
          (b1 := 0 + 0) (b2 := 1740 * nv 1 + 2 * 0) (h1 := 10 + 4) (h2 := 88 + 1740 * nv 2)⟩
  | some p4 =>
    cases e4? with
    | none =>
      refine EvalOk.peel_prefix (n := 5) (cPre := { steps := 9, heap := 14 }) (by rw [hE]; rfl) ?_
      refine (hFin false rfl rfl rfl rfl).conseq (by simp only [ddhEqOptSpec, pure_bind]) fun _ _ _ ⟨h20, hc2⟩ => ⟨h20,
        ((CostLe.of_sh 9 14).add hc2).poly_mono [cS, cB, cH, posLenCap p4]
          (q1 := 0 + 0) (q2 := 1) (s1 := 9 + 4) (s2 := 76 + 1740 * nv 0)
          (b1 := 0 + 0) (b2 := 1740 * nv 1 + 2 * nv 3) (h1 := 14 + 4) (h2 := 88 + 1740 * nv 2)⟩
    | some e4 =>
      refine EvalOk.peel_prefix (n := 4) (cPre := { steps := 4, heap := 8 }) (by rw [hE]; rfl) ?_
      refine evalOk_seq_k (post1 := fun b4 e2 c2 =>
          e2 9 = .bool b1 ∧ e2 10 = .bool b2 ∧ e2 11 = .bool b3 ∧ e2 12 = .bool b4 ∧
          CostLe c2 1 (66 + 1740 * cS) (1740 * cB + 2 * posLenCap p4) (76 + 1740 * cH)) ?_ ?_
      · refine EvalOk.ifTrue_false rfl (EvalOk.peel_prefix (n := 2) (cPre := { steps := 2, heap := 4 }) rfl
          (EvalOk.ifTrue_true rfl (EvalOk.peel_prefix (n := 2) (cPre := { steps := 2 }) rfl ?_)))
        refine (eval_call_ddhEq hO hC cfg S b hFuel rfl rfl).conseq rfl fun b4 e4 c4 ⟨he4, hc4⟩ =>
          ⟨by rw [he4]; rfl, by rw [he4]; rfl, by rw [he4]; rfl, by rw [he4]; rfl,
            (CostLe.of_step1.add ((CostLe.of_sh 2 4).add (CostLe.of_step1.add ((CostLe.of_stepk 2).add hc4)))).poly_mono
              [cS, cB, cH, posLenCap p4]
              (q1 := 0 + (0 + (0 + (0 + 1)))) (q2 := 1)
              (s1 := 1 + (2 + (1 + (2 + (60 + 1740 * nv 0))))) (s2 := 66 + 1740 * nv 0)
              (b1 := 0 + (0 + (0 + (0 + (1740 * nv 1 + 2 * nv 3))))) (b2 := 1740 * nv 1 + 2 * nv 3)
              (h1 := 0 + (4 + (0 + (0 + (72 + 1740 * nv 2))))) (h2 := 76 + 1740 * nv 2)⟩
      · intro b4 e2 c2 ⟨h29, h210, h211, h212, hc2⟩
        refine (hFin b4 h29 h210 h211 h212).conseq rfl fun _ _ _ ⟨h30, hc3⟩ => ⟨h30,
          ((CostLe.of_sh 4 8).add (hc2.add hc3)).poly_mono [cS, cB, cH, posLenCap p4]
            (q1 := 0 + (1 + 0)) (q2 := 1)
            (s1 := 4 + ((66 + 1740 * nv 0) + 4)) (s2 := 76 + 1740 * nv 0)
            (b1 := 0 + ((1740 * nv 1 + 2 * nv 3) + 0)) (b2 := 1740 * nv 1 + 2 * nv 3)
            (h1 := 8 + ((76 + 1740 * nv 2) + 4)) (h2 := 88 + 1740 * nv 2)⟩

theorem eval_fgEntryMatchesFn
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    (pos1 pos2 pos3 : FgPoS) (pos4? : Option FgPoS) (ss : Bytes) (e : FgPatchEntry)
    {fuel : Nat} (hFuel : 2 ≤ fuel) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel fgEntryMatchesFn.body
      (mkCalleeEnv [fgPoSToFVal pos1, fgPoSToFVal pos2, fgPoSToFVal pos3,
        optToFVal fgPoSToFVal pos4?, .bytes ss, fgPatchEntryToFVal e])
      (fgEntryMatchesSpec emitDdh pos1 pos2 pos3 pos4? ss e)
      (fun eq e' c => e' 0 = .bool eq ∧
        CostLe c 4 (280 + 6960 * cS)
          (6960 * cB + 2 * fgQueryCap pos1 pos2 pos3 pos4? ss)
          (312 + 6960 * cH)) := by
  refine EvalOk.peel_prefix (n := 1) (cPre := { steps := 1 }) rfl ?_
  refine EvalOk.seq_pureBlock (evalPureBlock_bytesEq rfl rfl) ?_
  have hcSs : CostLe { steps := 1, bulk := min ss.length e.ss.length, heap := 2 } 0 1 ss.length 2 :=
    ⟨Nat.le_refl 0, Nat.le_refl 1, Nat.min_le_left _ _, Nat.le_refl 2⟩
  by_cases hSs : ss = e.ss
  · have hNe : (ss != e.ss) = false := by simp [bne, beq_iff_eq.mpr hSs]
    simp only [fgEntryMatchesSpec, hNe, Bool.false_eq_true, ↓reduceIte]
    refine EvalOk.ifTrue_true (by rw [Function.update_self, decide_eq_true hSs])
      (EvalOk.peel_prefix (n := 1) (cPre := { steps := 1 }) rfl ?_)
    refine evalOk_seq_k (eval_call_ddhEq hO hC cfg S b hFuel rfl rfl) fun b1 _ cA ⟨heA, hcA⟩ => ?_
    subst heA
    refine EvalOk.peel_prefix (n := 1) (cPre := { steps := 1 }) rfl ?_
    refine evalOk_seq_k (eval_call_ddhEq hO hC cfg S b hFuel rfl rfl) fun b2 _ cB_ ⟨heB, hcB⟩ => ?_
    subst heB
    refine EvalOk.peel_prefix (n := 1) (cPre := { steps := 1 }) rfl ?_
    refine evalOk_seq_k (eval_call_ddhEq hO hC cfg S b hFuel rfl rfl) fun b3 _ cC ⟨heC, hcC⟩ => ?_
    subst heC
    refine EvalOk.peel_prefix (n := 1) (cPre := { steps := 1 }) rfl ?_
    refine (eval_fgEntryMatches_optPart hO hC cfg S b hFuel rfl rfl rfl rfl rfl).conseq rfl
      fun eq _ cO ⟨h0, hcO⟩ => ⟨h0,
        (CostLe.of_step1.add (hcSs.add (CostLe.of_step1.add (CostLe.of_step1.add (hcA.add
          (CostLe.of_step1.add (hcB.add (CostLe.of_step1.add (hcC.add (CostLe.of_step1.add hcO)))))))))).poly_mono
          [cS, cB, cH, ss.length, posLenCap pos1, posLenCap pos2, posLenCap pos3, optPosLenCap pos4?]
          (q1 := 0 + (0 + (0 + (0 + (1 + (0 + (1 + (0 + (1 + (0 + 1)))))))))) (q2 := 4)
          (s1 := 1 + (1 + (1 + (1 + ((60 + 1740 * nv 0) + (1 + ((60 + 1740 * nv 0) +
            (1 + ((60 + 1740 * nv 0) + (1 + (76 + 1740 * nv 0)))))))))))
          (s2 := 280 + 6960 * nv 0)
          (b1 := 0 + (nv 3 + (0 + (0 + ((1740 * nv 1 + 2 * nv 4) + (0 + ((1740 * nv 1 + 2 * nv 5) +
            (0 + ((1740 * nv 1 + 2 * nv 6) + (0 + (1740 * nv 1 + 2 * nv 7)))))))))))
          (b2 := 6960 * nv 1 + 2 * (nv 3 + nv 4 + nv 5 + nv 6 + nv 7))
          (h1 := 0 + (2 + (0 + (0 + ((72 + 1740 * nv 2) + (0 + ((72 + 1740 * nv 2) +
            (0 + ((72 + 1740 * nv 2) + (0 + (88 + 1740 * nv 2)))))))))))
          (h2 := 312 + 6960 * nv 2)⟩
  · have hNe : (ss != e.ss) = true := by simp [bne, beq_false_of_ne hSs]
    simp only [fgEntryMatchesSpec, hNe, ↓reduceIte]
    refine EvalOk.ifTrue_false (by rw [Function.update_self, decide_eq_false hSs])
      (EvalOk.of_evalPureBlock (s := .constBool 0 false) rfl ⟨rfl,
      (CostLe.of_step1.add (hcSs.add (CostLe.of_step1.add (CostLe.of_sh 1 2)))).poly_mono
        [cS, cB, cH, ss.length, posLenCap pos1, posLenCap pos2, posLenCap pos3, optPosLenCap pos4?]
        (q1 := 0 + (0 + (0 + 0))) (q2 := 4)
        (s1 := 1 + (1 + (1 + 1))) (s2 := 280 + 6960 * nv 0)
        (b1 := 0 + (nv 3 + (0 + 0))) (b2 := 6960 * nv 1 + 2 * (nv 3 + nv 4 + nv 5 + nv 6 + nv 7))
        (h1 := 0 + (2 + (0 + 2))) (h2 := 312 + 6960 * nv 2)⟩)

/-! ## 4. `59` `fgFindMatchFn` -/

/-- Monadic specification matching `fgFindMatchFn` (`59`) and `findMGdh (fgEntryMatches ...)`. -/
@[expose] def fgFindMatchSpec
    (emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool)
    (pos1 pos2 pos3 : FgPoS) (pos4? : Option FgPoS) (ss : Bytes) :
    List FgPatchEntry → OracleComp (unifSpec + W) (Option DRKey)
  | [] => pure none
  | e :: rest => do
    if ← fgEntryMatchesSpec emitDdh pos1 pos2 pos3 pos4? ss e then
      pure (some e.dk)
    else
      fgFindMatchSpec emitDdh pos1 pos2 pos3 pos4? ss rest

private def fgFindMatchBody : FStmt :=
  seqList [.head 9 6, .tail 6 6, .call 10 idFgEntryMatches [0, 1, 2, 3, 4, 9],
    .ifTrue 10 (seqList [.getField 9 9 5, .mkTag 8 1 9, .constBool 7 false])
      (seqList [.isNil 7 6, .boolNot 7 7])]

private theorem eval_fgFindMatch_loop
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    (pos1 pos2 pos3 : FgPoS) (pos4? : Option FgPoS) (ss : Bytes) :
    ∀ (L : List FgPatchEntry) (env : FEnv) (fuel : Nat),
      L.length + 3 ≤ fuel →
      env 0 = fgPoSToFVal pos1 → env 1 = fgPoSToFVal pos2 → env 2 = fgPoSToFVal pos3 →
      env 3 = optToFVal fgPoSToFVal pos4? → env 4 = .bytes ss →
      env 6 = .list (L.map fgPatchEntryToFVal) → env 7 = .bool (!L.isEmpty) →
      env 8 = .tagged 0 .unit →
      EvalOk oracleSem (gdhFProg cfg S b) fuel (.whileTrue 7 fgFindMatchBody) env
        (fgFindMatchSpec emitDdh pos1 pos2 pos3 pos4? ss L)
        (fun res e' c => e' 8 = optToFVal drKeyToFVal res ∧
          (∀ dk, res = some dk → ∃ e ∈ L, e.dk = dk) ∧
          CostLe c (4 * L.length)
            (L.length * (6960 * cS + 300) + 2)
            (L.length * (6960 * cB + 2 * fgQueryCap pos1 pos2 pos3 pos4? ss))
            (L.length * (6960 * cH + 324)))
  | [], env, fuel, _, _, _, _, _, _, _, h7, h8 =>
    EvalOk.whileTrue_false (by simp only [List.isEmpty_nil, Bool.not_true] at h7; exact h7)
      ⟨h8, (fun _ h => nomatch h),
        ⟨Nat.le_refl 0, Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_add_left 2 _), Nat.zero_le _, Nat.zero_le _⟩⟩
  | hd :: tl, env, fuel, hFuel, h0, h1, h2, h3, h4, h6, h7, h8 => by
    obtain ⟨f0, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (by decide : 1 ≤ 3) (Nat.le_trans (Nat.le_add_left 3 _) hFuel))
    have hf0 : tl.length + 3 ≤ f0 := Nat.le_of_succ_le_succ hFuel
    obtain ⟨f1, hf1⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (by decide : 1 ≤ 3) (Nat.le_trans (Nat.le_add_left 3 _) hf0))
    have hf1_2 : 2 ≤ f1 := Nat.le_of_succ_le_succ (by rw [hf1] at hf0; exact Nat.le_trans (Nat.le_add_left 3 _) hf0)
    have hE := env_patch (env_patch (env_patch (env_patch (env_patch (env_patch (env_patch rfl h0) h1) h2) h3) h4) h6) h8
    have hStepBody : EvalOk oracleSem (gdhFProg cfg S b) f0 fgFindMatchBody env
        (fgEntryMatchesSpec emitDdh pos1 pos2 pos3 pos4? ss hd)
        (fun matched e2 c2 =>
          e2 0 = fgPoSToFVal pos1 ∧ e2 1 = fgPoSToFVal pos2 ∧ e2 2 = fgPoSToFVal pos3 ∧
          e2 3 = optToFVal fgPoSToFVal pos4? ∧ e2 4 = .bytes ss ∧
          e2 6 = .list (tl.map fgPatchEntryToFVal) ∧
          (matched = true → e2 7 = .bool false ∧ e2 8 = .tagged 1 (drKeyToFVal hd.dk)) ∧
          (matched = false → e2 7 = .bool (!tl.isEmpty) ∧ e2 8 = .tagged 0 .unit) ∧
          CostLe c2 4 (6960 * cS + 298) (6960 * cB + 2 * fgQueryCap pos1 pos2 pos3 pos4? ss)
            (6960 * cH + 324)) := by
      refine EvalOk.peel_prefix (n := 2) (cPre := { steps := 2 }) (by rw [hE]; rfl) ?_
      rw [hf1]
      refine (evalOk_seq_call (gdhFProg_get_fgEntryMatches cfg S b) rfl rfl
        (eval_fgEntryMatchesFn hO hC cfg S b pos1 pos2 pos3 pos4? ss hd hf1_2)
        fun matched e0 c0 ⟨h0', hc0⟩ => ?_).conseq (bind_pure _) fun _ _ _ h => h
      rw [h0']
      cases matched with
      | true =>
        exact EvalOk.of_evalPureBlock (c := { steps := 4, heap := 5 }) rfl
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun h => Bool.noConfusion h,
            ((CostLe.of_stepk 2).add (((CostLe.of_stepk 8).add hc0).add (CostLe.of_sh 4 5))).poly_mono
              [cS, cB, cH, fgQueryCap pos1 pos2 pos3 pos4? ss]
              (q1 := 0 + (0 + 4 + 0)) (q2 := 4)
              (s1 := 2 + (8 + (280 + 6960 * nv 0) + 4)) (s2 := 6960 * nv 0 + 298)
              (b1 := 0 + (0 + (6960 * nv 1 + 2 * nv 3) + 0)) (b2 := 6960 * nv 1 + 2 * nv 3)
              (h1 := 0 + (0 + (312 + 6960 * nv 2) + 5)) (h2 := 6960 * nv 2 + 324)⟩
      | false =>
        exact EvalOk.of_evalPureBlock (c := { steps := 3, heap := 4 }) rfl
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun h => Bool.noConfusion h,
            fun _ => ⟨by simp only [List.isEmpty_map]; rfl, rfl⟩,
            ((CostLe.of_stepk 2).add (((CostLe.of_stepk 8).add hc0).add (CostLe.of_sh 3 4))).poly_mono
              [cS, cB, cH, fgQueryCap pos1 pos2 pos3 pos4? ss]
              (q1 := 0 + (0 + 4 + 0)) (q2 := 4)
              (s1 := 2 + (8 + (280 + 6960 * nv 0) + 3)) (s2 := 6960 * nv 0 + 298)
              (b1 := 0 + (0 + (6960 * nv 1 + 2 * nv 3) + 0)) (b2 := 6960 * nv 1 + 2 * nv 3)
              (h1 := 0 + (0 + (312 + 6960 * nv 2) + 4)) (h2 := 6960 * nv 2 + 324)⟩
    refine evalOk_whileTrue_k h7 hStepBody fun matched e2 c2 ⟨h20, h21, h22, h23, h24, h26, hT, hF, hc2⟩ => ?_
    cases matched with
    | true =>
      exact EvalOk.whileTrue_false (hT rfl).1
        ⟨(hT rfl).2, fun dk hdk => ⟨hd, List.Mem.head _, Option.some.inj hdk⟩,
          ((CostLe.of_step1.add hc2).add CostLe.of_step1).poly_mono
            [tl.length, cS, cB, cH, fgQueryCap pos1 pos2 pos3 pos4? ss]
            (q1 := 0 + 4 + 0) (q2 := 4 * (nv 0 + 1))
            (s1 := 1 + (6960 * nv 1 + 298) + 1) (s2 := (nv 0 + 1) * (6960 * nv 1 + 300) + 2)
            (b1 := 0 + (6960 * nv 2 + 2 * nv 4) + 0) (b2 := (nv 0 + 1) * (6960 * nv 2 + 2 * nv 4))
            (h1 := 0 + (6960 * nv 3 + 324) + 0) (h2 := (nv 0 + 1) * (6960 * nv 3 + 324))⟩
    | false =>
      refine (eval_fgFindMatch_loop hO hC cfg S b pos1 pos2 pos3 pos4? ss tl e2 f0 hf0
        h20 h21 h22 h23 h24 h26 (hF rfl).1 (hF rfl).2).conseq rfl fun res e' c3 ⟨h8', hMem, hc3⟩ =>
        ⟨h8', fun dk hdk => let ⟨e, he, heq⟩ := hMem dk hdk; ⟨e, List.Mem.tail _ he, heq⟩,
          ((CostLe.of_step1.add hc2).add hc3).poly_mono
            [tl.length, cS, cB, cH, fgQueryCap pos1 pos2 pos3 pos4? ss]
            (q1 := 0 + 4 + 4 * nv 0) (q2 := 4 * (nv 0 + 1))
            (s1 := 1 + (6960 * nv 1 + 298) + (nv 0 * (6960 * nv 1 + 300) + 2))
            (s2 := (nv 0 + 1) * (6960 * nv 1 + 300) + 2)
            (b1 := 0 + (6960 * nv 2 + 2 * nv 4) + nv 0 * (6960 * nv 2 + 2 * nv 4))
            (b2 := (nv 0 + 1) * (6960 * nv 2 + 2 * nv 4))
            (h1 := 0 + (6960 * nv 3 + 324) + nv 0 * (6960 * nv 3 + 324))
            (h2 := (nv 0 + 1) * (6960 * nv 3 + 324))⟩

theorem eval_fgFindMatchFn
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    (pos1 pos2 pos3 : FgPoS) (pos4? : Option FgPoS) (ss : Bytes) (L : List FgPatchEntry)
    {fuel : Nat} (hFuel : L.length + 3 ≤ fuel) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel fgFindMatchFn.body
      (mkCalleeEnv [fgPoSToFVal pos1, fgPoSToFVal pos2, fgPoSToFVal pos3,
        optToFVal fgPoSToFVal pos4?, .bytes ss, .list (L.map fgPatchEntryToFVal)])
      (fgFindMatchSpec emitDdh pos1 pos2 pos3 pos4? ss L)
      (fun res e' c => e' 0 = optToFVal drKeyToFVal res ∧
        (∀ dk, res = some dk → ∃ e ∈ L, e.dk = dk) ∧
        CostLe c (4 * L.length)
          (L.length * (6960 * cS + 300) + 12)
          (L.length * (6960 * cB + 2 * fgQueryCap pos1 pos2 pos3 pos4? ss))
          (L.length * (6960 * cH + 324) + 12)) := by
  refine EvalOk.peel_prefix (n := 5) (cPre := { steps := 5, heap := 8 }) rfl ?_
  refine (evalOk_seq_k (eval_fgFindMatch_loop hO hC cfg S b pos1 pos2 pos3 pos4? ss L _ fuel hFuel
      rfl rfl rfl rfl rfl rfl (by simp only [List.isEmpty_map]; rfl) rfl)
    fun res e2 c2 ⟨h28, hMem, hc2⟩ =>
      EvalOk.of_evalPureBlock (s := .mov 0 8) rfl ⟨by rw [Function.update_self, h28], hMem,
        ((CostLe.of_sh 5 8).add (hc2.add CostLe.of_step1)).poly_mono
          [L.length, cS, cB, cH, fgQueryCap pos1 pos2 pos3 pos4? ss]
          (q1 := 0 + (4 * nv 0 + 0)) (q2 := 4 * nv 0)
          (s1 := 5 + ((nv 0 * (6960 * nv 1 + 300) + 2) + 1)) (s2 := nv 0 * (6960 * nv 1 + 300) + 12)
          (b1 := 0 + (nv 0 * (6960 * nv 2 + 2 * nv 4) + 0)) (b2 := nv 0 * (6960 * nv 2 + 2 * nv 4))
          (h1 := 8 + (nv 0 * (6960 * nv 3 + 324) + 0)) (h2 := nv 0 * (6960 * nv 3 + 324) + 12)⟩).conseq
    (bind_pure _) fun _ _ _ h => h

end Helpers

end

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalPatchHelpers
