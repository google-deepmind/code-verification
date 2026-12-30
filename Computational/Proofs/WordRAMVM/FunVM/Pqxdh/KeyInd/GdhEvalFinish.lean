/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalCdhScan -- proof-setup: allow-public-import

/-!
# Evaluation Proofs for GDH Finish (`64`, `80`)

Proves `EvalOk` with exact `Nat` step/bulk/query/heap bounds for:
* `64` `scanRespDh1Fn` (`scanRespDh1Spec`, `q ≤ 2 * rs.length`, output `≤ 2 ^ 14` under `EmitShort`)
* `80` `gdhFinishFn` (`gdhFinishSpec`, `q ≤ mOff + 4 * mOn`, output `≤ 2 ^ 14` under `EmitShort`,
  zero `maxB` multiplier on `mOff`)
-/

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalFinish

public section

open _root_.SignalPqxdh (Bytes DdhQuery KeyIndRespEntry PrimQuery QueryBudget Setup SigQuery SpkBundleEntry primSpec)
open _root_.SignalPqxdh.Security.FgGapDh (respBundleKey)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FBinOp FCost FEnv FStmt FVal OracleHandler mkCalleeEnv)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Avl (seqList)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (bytesPairToFVal idPrimX25519 optToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib (HandlesSigDdhOracle guardDdhSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg (cryptoBaseId)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase (EvalOk evalPureBlock evalPurePrefix initSessToFVal respSessToFVal shortAns_x25519_len spkEntryToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPureHelpers (eval_findSpkByKeyFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers (EmitShort fcost_add_q primCap_x25519_le primUnitBulk primUnitHeap primUnitStep)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhProg (GdhCfg effMode gdhFProg gdhFinishFn idFindDdhCand idGdhFindSpkByKey idGdhGuardDdh idScanInitDh1 idScanRespDh1 idSpkPows scanRespDh1Fn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalBase (GdhVMInv GdhVMState GdhVMStructInv NExpr SigDdhCostBounded env_patch evalOk_seq_call evalOk_seq_call_pure evalOk_seq_k evalOk_whileTrue_k gdhFProg_get_findDdhCand gdhFProg_get_findSpkByKey gdhFProg_get_scanInitDh1 gdhFProg_get_scanRespDh1 gdhFProg_get_spkPows gdhVMStateToFVal nv)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalCoreHelpers (CostLe)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalPatchHelpers (eval_call_guardDdh eval_call_prim)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalCdhScan (eval_findDdhCandFn eval_scanInitDh1Fn eval_spkPowsFn findDdhCandSpec scanInitDh1Spec spkPowsSpec)

variable {ι : Type} {W : OracleSpec ι}
  {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
  {emitSig : (q : SigQuery) → OracleComp (unifSpec + W) Bytes}
  {emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool}
  {oracleSem : OracleHandler W}
  {qCostPrim : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost}
  {qCostSig : (q : SigQuery) → Bytes → Nat → Nat → FCost}
  {qCostDdh : (q : DdhQuery) → Bool → Nat → Nat → FCost}
  {cS cB cH : Nat}

/-! ## 1. `64`: `scanRespDh1Fn` -/

/-- Monadic specification matching `scanRespDh1Fn` (`64`). -/
@[expose] def scanRespDh1Spec
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool)
    {S : Setup} (spks : List ((Nat × Nat) × SpkBundleEntry)) (U V : Bytes) :
    List (KeyIndRespEntry S) → OracleComp (unifSpec + W) (Option Bytes)
  | [] => pure none
  | r :: rs => do
    let spkSk := match spks.find? (fun e => e.1 == respBundleKey r.sid) with
      | some (_, b) => b.spkSk
      | none => []
    let z ← emitPrim (.x25519 spkSk r.hdr.ikAPk)
    if ← guardDdhSpec emitDdh U V z then pure (some z)
    else scanRespDh1Spec emitPrim emitDdh spks U V rs

private def scanRespDh1Tail2 : FStmt :=
  seqList [.call 10 (cryptoBaseId + idPrimX25519) [8, 9], .call 11 idGdhGuardDdh [0, 1, 10],
    .ifTrue 11 (seqList [.mkTag 6 1 10, .constBool 5 false]) (seqList [.isNil 5 4, .boolNot 5 5])]

private def scanRespDh1Tail1 : FStmt :=
  seqList [.call 8 idGdhFindSpkByKey [2, 10, 11], .getTag 9 8, .constNat 12 1, .natOp 13 .eq 9 12,
    .ifTrue 13 (seqList [.getPay 8 8, .getField 8 8 2]) (.constBytesLit 8 []), .getField 9 7 5,
    .call 10 (cryptoBaseId + idPrimX25519) [8, 9], .call 11 idGdhGuardDdh [0, 1, 10],
    .ifTrue 11 (seqList [.mkTag 6 1 10, .constBool 5 false]) (seqList [.isNil 5 4, .boolNot 5 5])]

private def scanRespDh1Body : FStmt :=
  seqList [.head 7 4, .tail 4 4, .getField 8 7 0, .getTag 9 8, .getPay 8 8, .getField 10 8 0,
    .constNat 11 2, .natOp 12 .lt 9 11,
    .ifTrue 12 (.constNat 11 0) (seqList [.getField 11 8 1, .getField 11 11 0]),
    .call 8 idGdhFindSpkByKey [2, 10, 11], .getTag 9 8, .constNat 12 1, .natOp 13 .eq 9 12,
    .ifTrue 13 (seqList [.getPay 8 8, .getField 8 8 2]) (.constBytesLit 8 []), .getField 9 7 5,
    .call 10 (cryptoBaseId + idPrimX25519) [8, 9], .call 11 idGdhGuardDdh [0, 1, 10],
    .ifTrue 11 (seqList [.mkTag 6 1 10, .constBool 5 false]) (seqList [.isNil 5 4, .boolNot 5 5])]

private theorem eval_scanRespDh1_prefix1 {S : Setup}
    (r : KeyIndRespEntry S) (rs : List (KeyIndRespEntry S)) (env : FEnv)
    (h4 : env 4 = .list ((r :: rs).map respSessToFVal)) :
    ∃ e1 c1, evalPurePrefix 9 scanRespDh1Body env {} = some (scanRespDh1Tail1, e1, c1) ∧
      e1 0 = env 0 ∧ e1 1 = env 1 ∧ e1 2 = env 2 ∧ e1 4 = .list (rs.map respSessToFVal) ∧
      e1 6 = env 6 ∧ e1 7 = respSessToFVal r ∧
      e1 10 = .nat (respBundleKey r.sid).1 ∧ e1 11 = .nat (respBundleKey r.sid).2 ∧
      CostLe c1 0 11 0 8 := by
  rw [env_patch rfl h4]
  rcases r with ⟨sid, _, _, _, _, _, _, _, _, _, _⟩
  cases sid
  · exact ⟨_, { steps := 10, heap := 8 }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide⟩
  · exact ⟨_, { steps := 10, heap := 8 }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide⟩
  · exact ⟨_, { steps := 11, heap := 6 }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide⟩
  · exact ⟨_, { steps := 11, heap := 6 }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide⟩

private def optSpkSk : Option ((Nat × Nat) × SpkBundleEntry) → Bytes
  | none => [] | some (_, b) => b.spkSk

private theorem eval_scanRespDh1_prefix2 {S : Setup}
    (found : Option ((Nat × Nat) × SpkBundleEntry)) (r : KeyIndRespEntry S) (env : FEnv)
    (h7 : env 7 = respSessToFVal r)
    (h8 : env 8 = optToFVal (fun e => spkEntryToFVal e.1 e.2) found) :
    ∃ e2 c2, evalPurePrefix 5
      (seqList [.getTag 9 8, .constNat 12 1, .natOp 13 .eq 9 12,
        .ifTrue 13 (seqList [.getPay 8 8, .getField 8 8 2]) (.constBytesLit 8 []),
        .getField 9 7 5, .call 10 (cryptoBaseId + idPrimX25519) [8, 9],
        .call 11 idGdhGuardDdh [0, 1, 10],
        .ifTrue 11 (seqList [.mkTag 6 1 10, .constBool 5 false])
          (seqList [.isNil 5 4, .boolNot 5 5])]) env {} =
      some (scanRespDh1Tail2, e2, c2) ∧
      e2 0 = env 0 ∧ e2 1 = env 1 ∧ e2 2 = env 2 ∧ e2 4 = env 4 ∧ e2 6 = env 6 ∧
      e2 8 = .bytes (optSpkSk found) ∧ e2 9 = .bytes r.hdr.ikAPk ∧ CostLe c2 0 7 0 8 := by
  rw [env_patch (env_patch rfl h7) h8]
  cases found with
  | none =>
    exact ⟨_, { steps := 6, heap := 8 }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide⟩
  | some p =>
    exact ⟨_, { steps := 7, heap := 6 }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide⟩

private theorem find_spk_len_le {spks : List ((Nat × Nat) × SpkBundleEntry)} {k : Nat × Nat}
    {maxB : Nat} (hSpks : ∀ e ∈ spks, e.2.spkSk.length ≤ maxB) :
    (match spks.find? (fun e : (Nat × Nat) × SpkBundleEntry => e.1 == k) with
      | some (_, b) => b.spkSk
      | none => []).length ≤ maxB := by
  cases hF : spks.find? (fun e : (Nat × Nat) × SpkBundleEntry => e.1 == k) with
  | none => exact Nat.zero_le _
  | some p => exact hSpks p (List.mem_of_find?_eq_some hF)

private theorem eval_scanRespDh1_body
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    (spks : List ((Nat × Nat) × SpkBundleEntry)) (U V : Bytes)
    (r : KeyIndRespEntry S) (rs : List (KeyIndRespEntry S)) (env : FEnv) {f0 : Nat}
    (hfSpk1 : spks.length + 1 ≤ f0)
    (h0 : env 0 = .bytes U) (h1 : env 1 = .bytes V)
    (h2 : env 2 = .list (spks.map fun e => spkEntryToFVal e.1 e.2))
    (h4 : env 4 = .list ((r :: rs).map respSessToFVal))
    (h6 : env 6 = .tagged 0 .unit) :
    let spkSk := match spks.find? (fun e => e.1 == respBundleKey r.sid) with
      | some (_, b) => b.spkSk
      | none => []
    EvalOk oracleSem (gdhFProg cfg S b) f0 scanRespDh1Body env
      (do let z ← emitPrim (.x25519 spkSk r.hdr.ikAPk)
          let ok ← guardDdhSpec emitDdh U V z
          pure (z, ok))
      (fun p eB cB' =>
        eB 0 = .bytes U ∧ eB 1 = .bytes V ∧
        eB 2 = .list (spks.map fun e => spkEntryToFVal e.1 e.2) ∧
        eB 4 = .list (rs.map respSessToFVal) ∧
        eB 5 = .bool (if p.2 then false else !rs.isEmpty) ∧
        eB 6 = (if p.2 then .tagged 1 (.bytes p.1) else .tagged 0 .unit) ∧
        p.1 ∈ support (emitPrim (.x25519 spkSk r.hdr.ikAPk)) ∧
        cB'.q ≤ 2 ∧
        (∀ {maxB : Nat}, 2 ^ 17 ≤ maxB →
          (∀ e ∈ spks, e.2.spkSk.length ≤ maxB) → r.hdr.ikAPk.length ≤ maxB →
          CostLe cB' 2 (primUnitStep (cS + 2) maxB + 1740 * cS + 14 * spks.length + 83)
            (primUnitBulk cB maxB + 1740 * cB)
            (primUnitHeap (cH + 3) maxB + 1740 * cH + 16 * spks.length + 88))) := by
  intro spkSk
  obtain ⟨f1, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 1 _) hfSpk1)
  have hfSpk : spks.length ≤ f1 := Nat.le_of_succ_le_succ hfSpk1
  have hf0ge1 : 1 ≤ f1 + 1 := Nat.succ_le_succ (Nat.zero_le f1)
  let found := spks.find? (fun e => e.1 == respBundleKey r.sid)
  have hSkEq : optSpkSk found = spkSk := by
    dsimp only [found, spkSk]; cases spks.find? (fun e => e.1 == respBundleKey r.sid) <;> rfl
  rcases eval_scanRespDh1_prefix1 r rs env h4 with
    ⟨e1, c1, hP1, he10, he11, he12, he14, he16, he17, he110, he111, hc1⟩
  refine EvalOk.peel_prefix hP1 ?_
  rcases eval_findSpkByKeyFn (oracleSem := oracleSem) (p := gdhFProg cfg S b)
      spks (respBundleKey r.sid).1 (respBundleKey r.sid).2 hfSpk with
    ⟨eF, cF, hEF, hF0, hFs, hFb, hFq, hFh⟩
  have hCF : CostLe cF 0 (14 * spks.length + 10) 0 (16 * spks.length + 12) :=
    ⟨Nat.le_of_eq hFq, hFs, Nat.le_of_eq hFb, hFh⟩
  refine evalOk_seq_call_pure (gdhFProg_get_findSpkByKey cfg S b) rfl
    (by simp only [List.map_cons, List.map_nil, he12, h2, he110, he111]; exact hEF) ?_
  rw [hF0]
  rcases eval_scanRespDh1_prefix2 found r (Function.update e1 8 (optToFVal (fun e => spkEntryToFVal e.1 e.2) found))
    (by rw [Function.update_of_ne (by decide), he17]) (by rw [Function.update_self]) with
    ⟨e3, c2, hP2, he30, he31, he32, he34, he36, he38, he39, hc2⟩
  refine EvalOk.peel_prefix hP2 ?_
  rw [env_patch (env_patch (env_patch (env_patch (env_patch (env_patch (env_patch rfl
    (by rw [he30, Function.update_of_ne (by decide), he10, h0] : e3 0 = .bytes U))
    (by rw [he31, Function.update_of_ne (by decide), he11, h1] : e3 1 = .bytes V))
    (by rw [he32, Function.update_of_ne (by decide), he12, h2] : e3 2 = _))
    (by rw [he34, Function.update_of_ne (by decide), he14] : e3 4 = _))
    (by rw [he36, Function.update_of_ne (by decide), he16, h6] : e3 6 = .tagged 0 .unit))
    (by rw [he38, hSkEq] : e3 8 = .bytes spkSk)) he39]
  refine evalOk_seq_k (eval_call_prim hO hC cfg S b (dst := 10) (args := [8, 9])
    (.x25519 spkSk r.hdr.ikAPk) hf0ge1 rfl rfl) fun z e4 cX ⟨he4, hzMem, hqX, hcX⟩ => ?_
  subst he4
  refine evalOk_seq_k (eval_call_guardDdh hO hC cfg S b (dst := 11) (vX := 0) (vY := 1) (vZ := 10)
    hf0ge1 rfl rfl rfl) fun ok e5 cD ⟨he5, hcD⟩ => ?_
  subst he5
  cases ok
  · refine EvalOk.of_evalPureBlock (c := { steps := 3, heap := 4 }) rfl ?_
    refine ⟨rfl, rfl, rfl, rfl, by simp only [Function.update_self, List.isEmpty_map]; rfl, rfl, hzMem,
      by simp only [fcost_add_q, hc1.q_eq_zero, hCF.q_eq_zero, hc2.q_eq_zero, Nat.zero_add, Nat.add_zero]
         exact Nat.add_le_add hqX hcD.1,
      fun {maxB} hB hSpks hIk =>
        (hc1.add (((CostLe.of_stepk 5).add hCF).add (hc2.add
          ((hcX hB (primCap_x25519_le (find_spk_len_le hSpks) hIk)).add (hcD.add (CostLe.of_sh 3 4)))))).poly_mono
          [spks.length, cS, cB, cH, primUnitStep (cS + 2) maxB, primUnitBulk cB maxB, primUnitHeap (cH + 3) maxB]
          (q1 := 0 + (0 + 0 + (0 + (1 + (1 + 0))))) (q2 := 2)
          (s1 := 11 + (5 + (14 * nv 0 + 10) + (7 + ((nv 4 + 4) + ((37 + 1740 * nv 1) + 3)))))
          (s2 := nv 4 + 1740 * nv 1 + 14 * nv 0 + 83)
          (b1 := 0 + (0 + 0 + (0 + (nv 5 + (1740 * nv 2 + 0))))) (b2 := nv 5 + 1740 * nv 2)
          (h1 := 8 + (0 + (16 * nv 0 + 12) + (8 + (nv 6 + ((50 + 1740 * nv 3) + 4)))))
          (h2 := nv 6 + 1740 * nv 3 + 16 * nv 0 + 88)⟩
  · refine EvalOk.of_evalPureBlock (c := { steps := 3, heap := 5 }) rfl ?_
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, hzMem,
      by simp only [fcost_add_q, hc1.q_eq_zero, hCF.q_eq_zero, hc2.q_eq_zero, Nat.zero_add, Nat.add_zero]
         exact Nat.add_le_add hqX hcD.1,
      fun {maxB} hB hSpks hIk =>
        (hc1.add (((CostLe.of_stepk 5).add hCF).add (hc2.add
          ((hcX hB (primCap_x25519_le (find_spk_len_le hSpks) hIk)).add (hcD.add (CostLe.of_sh 3 5)))))).poly_mono
          [spks.length, cS, cB, cH, primUnitStep (cS + 2) maxB, primUnitBulk cB maxB, primUnitHeap (cH + 3) maxB]
          (q1 := 0 + (0 + 0 + (0 + (1 + (1 + 0))))) (q2 := 2)
          (s1 := 11 + (5 + (14 * nv 0 + 10) + (7 + ((nv 4 + 4) + ((37 + 1740 * nv 1) + 3)))))
          (s2 := nv 4 + 1740 * nv 1 + 14 * nv 0 + 83)
          (b1 := 0 + (0 + 0 + (0 + (nv 5 + (1740 * nv 2 + 0))))) (b2 := nv 5 + 1740 * nv 2)
          (h1 := 8 + (0 + (16 * nv 0 + 12) + (8 + (nv 6 + ((50 + 1740 * nv 3) + 5)))))
          (h2 := nv 6 + 1740 * nv 3 + 16 * nv 0 + 88)⟩

private theorem eval_scanRespDh1_loop
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    (spks : List ((Nat × Nat) × SpkBundleEntry)) (U V : Bytes) :
    ∀ (rs : List (KeyIndRespEntry S)) (env : FEnv) (fuel : Nat),
      rs.length + spks.length + 1 ≤ fuel →
      env 0 = .bytes U → env 1 = .bytes V →
      env 2 = .list (spks.map fun e => spkEntryToFVal e.1 e.2) →
      env 4 = .list (rs.map respSessToFVal) →
      env 5 = .bool (!rs.isEmpty) → env 6 = .tagged 0 .unit →
      EvalOk oracleSem (gdhFProg cfg S b) fuel (.whileTrue 5 scanRespDh1Body) env
        (scanRespDh1Spec emitPrim emitDdh spks U V rs)
        (fun res e' c => e' 6 = optToFVal FVal.bytes res ∧ c.q ≤ 2 * rs.length ∧
          (∀ z, EmitShort emitPrim → res = some z → z.length ≤ 2 ^ 14) ∧
          (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
            (∀ e ∈ spks, e.2.spkSk.length ≤ maxB) →
            (∀ r ∈ rs, r.hdr.ikAPk.length ≤ maxB) →
            CostLe c (2 * rs.length)
              (rs.length * (primUnitStep (cS + 2) maxB + 1740 * cS + 14 * spks.length + 84) + 1)
              (rs.length * (primUnitBulk cB maxB + 1740 * cB))
              (rs.length * (primUnitHeap (cH + 3) maxB + 1740 * cH + 16 * spks.length + 88) + 2)))
  | [], env, fuel, _, _, _, _, _, h5, h6 => by
    simp only [List.isEmpty_nil] at h5
    exact EvalOk.whileTrue_false h5 ⟨h6, Nat.le_refl 0, (fun _ _ h => nomatch h), fun _ _ _ _ => by
      simp only [List.length_nil, Nat.mul_zero, Nat.zero_mul, Nat.zero_add]
      exact ⟨Nat.le_refl 0, Nat.le_refl 1, Nat.le_refl 0, by decide⟩⟩
  | r :: rs, env, fuel, hFuel, h0, h1, h2, h4, h5, h6 => by
    simp only [List.isEmpty_cons, Bool.not_false] at h5
    obtain ⟨f0, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 1 _) hFuel)
    have hf0 : rs.length + spks.length + 1 ≤ f0 := by
      rw [List.length_cons, Nat.add_right_comm rs.length 1, Nat.add_right_comm _ 1] at hFuel
      exact Nat.le_of_succ_le_succ hFuel
    have hfSpk1 : spks.length + 1 ≤ f0 :=
      Nat.le_trans (Nat.add_le_add_right (Nat.le_add_left spks.length rs.length) 1) hf0
    refine (evalOk_whileTrue_k h5 (eval_scanRespDh1_body hO hC cfg S b spks U V r rs env hfSpk1 h0 h1 h2 h4 h6)
      (comp2 := fun p => if p.2 then pure (some p.1) else scanRespDh1Spec emitPrim emitDdh spks U V rs)
      fun ⟨z, ok⟩ eB cB' ⟨he0, he1, he2, he4, he5, he6, hzMem, hq1, hc1⟩ => ?_).conseq
      (by simp only [scanRespDh1Spec, bind_assoc, pure_bind]) fun _ _ _ h => h
    cases ok with
    | true =>
      simp only [↓reduceIte] at he5 he6 ⊢
      exact EvalOk.whileTrue_false he5 ⟨he6,
        by simp only [fcost_add_q, Nat.zero_add, Nat.add_zero, List.length_cons, Nat.mul_succ]
           exact Nat.le_trans hq1 (Nat.le_add_left 2 _),
        fun z' hSh hEq => by cases hEq; exact shortAns_x25519_len (hSh (.x25519 _ _) z hzMem),
        fun {maxB} _ hB hSpks hRs =>
          ((CostLe.of_step1.add (hc1 hB hSpks (hRs r (List.mem_cons_self ..)))).add CostLe.of_step1).poly_mono
            [rs.length, spks.length, cS, cB, cH,
             primUnitStep (cS + 2) maxB, primUnitBulk cB maxB, primUnitHeap (cH + 3) maxB]
            (q1 := 0 + 2 + 0) (q2 := 2 * (nv 0 + 1))
            (s1 := 1 + (nv 5 + 1740 * nv 2 + 14 * nv 1 + 83) + 1)
            (s2 := (nv 0 + 1) * (nv 5 + 1740 * nv 2 + 14 * nv 1 + 84) + 1)
            (b1 := 0 + (nv 6 + 1740 * nv 3) + 0) (b2 := (nv 0 + 1) * (nv 6 + 1740 * nv 3))
            (h1 := 0 + (nv 7 + 1740 * nv 4 + 16 * nv 1 + 88) + 0)
            (h2 := (nv 0 + 1) * (nv 7 + 1740 * nv 4 + 16 * nv 1 + 88) + 2)⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at he5 he6 ⊢
      exact (eval_scanRespDh1_loop hO hC cfg S b spks U V rs eB f0 hf0 he0 he1 he2 he4 he5 he6).conseq rfl
        fun res e' c2 ⟨he6', hq2, hLen2, hc2⟩ =>
          ⟨he6',
           by simp only [fcost_add_q, Nat.zero_add, List.length_cons, Nat.mul_succ, Nat.add_comm (2 * rs.length)]
              exact Nat.add_le_add hq1 hq2,
           hLen2, fun {maxB} hSh hB hSpks hRs =>
             ((CostLe.of_step1.add (hc1 hB hSpks (hRs r (List.mem_cons_self ..)))).add
               (hc2 hSh hB hSpks (fun x hx => hRs x (List.mem_cons_of_mem r hx)))).poly_mono
               [rs.length, spks.length, cS, cB, cH,
                primUnitStep (cS + 2) maxB, primUnitBulk cB maxB, primUnitHeap (cH + 3) maxB]
               (q1 := 0 + 2 + 2 * nv 0) (q2 := 2 * (nv 0 + 1))
               (s1 := 1 + (nv 5 + 1740 * nv 2 + 14 * nv 1 + 83) +
                 (nv 0 * (nv 5 + 1740 * nv 2 + 14 * nv 1 + 84) + 1))
               (s2 := (nv 0 + 1) * (nv 5 + 1740 * nv 2 + 14 * nv 1 + 84) + 1)
               (b1 := 0 + (nv 6 + 1740 * nv 3) + nv 0 * (nv 6 + 1740 * nv 3))
               (b2 := (nv 0 + 1) * (nv 6 + 1740 * nv 3))
               (h1 := 0 + (nv 7 + 1740 * nv 4 + 16 * nv 1 + 88) +
                 (nv 0 * (nv 7 + 1740 * nv 4 + 16 * nv 1 + 88) + 2))
               (h2 := (nv 0 + 1) * (nv 7 + 1740 * nv 4 + 16 * nv 1 + 88) + 2)⟩

/-- Evaluation theorem for `64` (`scanRespDh1Fn`). -/
theorem eval_scanRespDh1Fn
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    (spks : List ((Nat × Nat) × SpkBundleEntry)) (U V : Bytes) (rs : List (KeyIndRespEntry S))
    {fuel : Nat} (hFuel : rs.length + spks.length + 1 ≤ fuel) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel scanRespDh1Fn.body
      (mkCalleeEnv [.bytes U, .bytes V, .list (spks.map fun e => spkEntryToFVal e.1 e.2),
        .list (rs.map respSessToFVal)])
      (scanRespDh1Spec emitPrim emitDdh spks U V rs)
      (fun res e' c => e' 0 = optToFVal FVal.bytes res ∧ c.q ≤ 2 * rs.length ∧
        (∀ z, EmitShort emitPrim → res = some z → z.length ≤ 2 ^ 14) ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
          (∀ e ∈ spks, e.2.spkSk.length ≤ maxB) →
          (∀ r ∈ rs, r.hdr.ikAPk.length ≤ maxB) →
          CostLe c (2 * rs.length)
            (rs.length * (primUnitStep (cS + 2) maxB + 1740 * cS + 14 * spks.length + 84) + 10)
            (rs.length * (primUnitBulk cB maxB + 1740 * cB))
            (rs.length * (primUnitHeap (cH + 3) maxB + 1740 * cH + 16 * spks.length + 88) + 10))) := by
  refine EvalOk.peel_prefix (n := 5) (cPre := { steps := 5, heap := 8 }) rfl ?_
  refine (evalOk_seq_k (comp2 := pure)
    (eval_scanRespDh1_loop hO hC cfg S b spks U V rs _ fuel hFuel rfl rfl rfl rfl
      (by simp only [Function.update_self, List.isEmpty_map]) rfl)
    fun res e2 c2 ⟨he6', hq2, hLen2, hc2⟩ => ?_).conseq (bind_pure _) fun _ _ _ h => h
  refine EvalOk.of_evalPureBlock (s := .mov 0 6) (c := { steps := 1 }) rfl ?_
  exact ⟨by rw [Function.update_self, he6'],
    by simp only [fcost_add_q, Nat.zero_add, Nat.add_zero]; exact hq2, hLen2,
    fun {maxB} hSh hB hSpks hRs =>
      ((CostLe.of_sh 5 8).add ((hc2 hSh hB hSpks hRs).add CostLe.of_step1)).poly_mono
        [rs.length, spks.length, cS, cB, cH,
         primUnitStep (cS + 2) maxB, primUnitBulk cB maxB, primUnitHeap (cH + 3) maxB]
        (q1 := 0 + (2 * nv 0 + 0)) (q2 := 2 * nv 0)
        (s1 := 5 + ((nv 0 * (nv 5 + 1740 * nv 2 + 14 * nv 1 + 84) + 1) + 1))
        (s2 := nv 0 * (nv 5 + 1740 * nv 2 + 14 * nv 1 + 84) + 10)
        (b1 := 0 + (nv 0 * (nv 6 + 1740 * nv 3) + 0)) (b2 := nv 0 * (nv 6 + 1740 * nv 3))
        (h1 := 8 + ((nv 0 * (nv 7 + 1740 * nv 4 + 16 * nv 1 + 88) + 2) + 0))
        (h2 := nv 0 * (nv 7 + 1740 * nv 4 + 16 * nv 1 + 88) + 10)⟩

/-! ## 2. `80`: `gdhFinishFn` -/

/-- Monadic specification matching `gdhFinishFn` (`80`). -/
@[expose] def gdhFinishSpec
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool)
    (cfg : GdhCfg) {S : Setup} (vs : GdhVMState S) : OracleComp (unifSpec + W) Bytes := do
  match ← findDdhCandSpec emitDdh vs.U vs.V vs.advCands with
  | some z => pure z
  | none =>
    if effMode cfg.mode == 0 then
      let spkPows ← spkPowsSpec emitPrim vs.stA.st1.sim.base.spkBundles
      match ← scanInitDh1Spec emitPrim emitDdh spkPows vs.stA.st1.sim.advKeyPows vs.U vs.V
          vs.stA.st1.sim.base.sessions with
      | some z => pure z
      | none =>
        match ← scanRespDh1Spec emitPrim emitDdh vs.stA.st1.sim.base.spkBundles vs.U vs.V
            vs.stA.st1.sim.base.respSessions with
        | some z => pure z
        | none => pure (List.replicate 32 0)
    else
      pure (List.replicate 32 0)

private def zeroBytes32Stmt : FStmt := seqList [.constNat 10 32, .constZeroBytes 0 10]
private def finishRespBranchStmt : FStmt :=
  seqList [.getField 6 0 5, .call 6 idScanRespDh1 [3, 4, 9, 6],
    .getTag 7 6, .natOp 7 .eq 7 8, .ifTrue 7 (.getPay 0 6) zeroBytes32Stmt]
private def finishMode0Stmt : FStmt :=
  seqList [.getField 9 0 2, .call 10 idSpkPows [9], .getField 11 0 10,
    .getField 6 0 4, .call 6 idScanInitDh1 [3, 4, 10, 11, 6], .getTag 7 6, .natOp 7 .eq 7 8,
    .ifTrue 7 (.getPay 0 6) finishRespBranchStmt]

private theorem len32_le_2p14 {n : Nat} (h : n ≤ 32) : n ≤ 2 ^ 14 :=
  Nat.le_trans h (by decide : 32 ≤ 2 ^ 14)

private theorem mode0_cost_combine {c1 c2 c3 : FCost} {spks adv ss rs mOn maxB cS cB cH sO hO : Nat}
    (hSpk : spks ≤ mOn) (hAdv : adv ≤ mOn) (hSum : ss + rs ≤ mOn)
    (hsO : sO ≤ 60) (hhO : hO ≤ 44)
    (hc1 : CostLe c1 spks (spks * (primUnitStep (cS + 2) maxB + 22) + 20)
      (spks * primUnitBulk cB maxB) (spks * (primUnitHeap (cH + 3) maxB + 20) + 20))
    (hc2 : CostLe c2 (3 * ss)
      (ss * (2 * primUnitStep (cS + 2) maxB + 1740 * cS + 11 * spks + 11 * adv + 100) + 10)
      (ss * (2 * primUnitBulk cB maxB + 1740 * cB + 2 ^ 14 * spks + 2 ^ 14 * adv))
      (ss * (2 * primUnitHeap (cH + 3) maxB + 1740 * cH + 11 * spks + 11 * adv + 112) + 10))
    (hc3 : CostLe c3 (2 * rs)
      (rs * (primUnitStep (cS + 2) maxB + 1740 * cS + 14 * spks + 84) + 10)
      (rs * (primUnitBulk cB maxB + 1740 * cB))
      (rs * (primUnitHeap (cH + 3) maxB + 1740 * cH + 16 * spks + 88) + 10))
    {cOvr : FCost} (hcOvr : CostLe cOvr 0 sO 0 hO) :
    CostLe (cOvr + (c1 + (c2 + c3))) (4 * mOn)
      (mOn * (3 * primUnitStep (cS + 2) maxB + 1740 * cS + 22 * mOn + 122) + 100)
      (mOn * (3 * primUnitBulk cB maxB + 1740 * cB + 2 ^ 15 * mOn))
      (mOn * (3 * primUnitHeap (cH + 3) maxB + 1740 * cH + 22 * mOn + 132) + 84) := by
  have hOvr' := hcOvr.mono (Nat.le_refl 0) hsO (Nat.le_refl 0) hhO
  have hc1' := hc1.mono hSpk
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hSpk) 20)
    (Nat.mul_le_mul_right _ hSpk)
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hSpk) 20)
  have hc2' := hc2.mono (Nat.le_refl _)
    (Nat.add_le_add_right (Nat.mul_le_mul_left ss
      (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 11 hSpk) _)
        (Nat.mul_le_mul_left 11 hAdv)) 100)) 10)
    (Nat.mul_le_mul_left ss
      (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left (2 ^ 14) hSpk) _)
        (Nat.mul_le_mul_left (2 ^ 14) hAdv)))
    (Nat.add_le_add_right (Nat.mul_le_mul_left ss
      (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 11 hSpk) _)
        (Nat.mul_le_mul_left 11 hAdv)) 112)) 10)
  have hc3' := hc3.mono (Nat.le_refl _)
    (Nat.add_le_add_right (Nat.mul_le_mul_left rs
      (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 14 hSpk) _) 84)) 10)
    (Nat.le_refl _)
    (Nat.add_le_add_right (Nat.mul_le_mul_left rs
      (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 16 hSpk) _) 88)) 10)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hSum
  rw [hd] at hc1' hc2' hc3' ⊢
  exact (hOvr'.add (hc1'.add (hc2'.add hc3'))).poly_mono
    [ss, rs, d, cS, cB, cH,
     primUnitStep (cS + 2) maxB, primUnitBulk cB maxB, primUnitHeap (cH + 3) maxB]
    (q1 := 0 + ((nv 0 + nv 1 + nv 2) + (3 * nv 0 + 2 * nv 1))) (q2 := 4 * (nv 0 + nv 1 + nv 2))
    (s1 := 60 + (((nv 0 + nv 1 + nv 2) * (nv 6 + 22) + 20) +
      ((nv 0 * (2 * nv 6 + 1740 * nv 3 + 11 * (nv 0 + nv 1 + nv 2) + 11 * (nv 0 + nv 1 + nv 2) + 100) + 10) +
       (nv 1 * (nv 6 + 1740 * nv 3 + 14 * (nv 0 + nv 1 + nv 2) + 84) + 10))))
    (s2 := (nv 0 + nv 1 + nv 2) * (3 * nv 6 + 1740 * nv 3 + 22 * (nv 0 + nv 1 + nv 2) + 122) + 100)
    (b1 := 0 + ((nv 0 + nv 1 + nv 2) * nv 7 +
      (nv 0 * (2 * nv 7 + 1740 * nv 4 + 16384 * (nv 0 + nv 1 + nv 2) + 16384 * (nv 0 + nv 1 + nv 2)) +
       nv 1 * (nv 7 + 1740 * nv 4))))
    (b2 := (nv 0 + nv 1 + nv 2) * (3 * nv 7 + 1740 * nv 4 + 32768 * (nv 0 + nv 1 + nv 2)))
    (h1 := 44 + (((nv 0 + nv 1 + nv 2) * (nv 8 + 20) + 20) +
      ((nv 0 * (2 * nv 8 + 1740 * nv 5 + 11 * (nv 0 + nv 1 + nv 2) + 11 * (nv 0 + nv 1 + nv 2) + 112) + 10) +
       (nv 1 * (nv 8 + 1740 * nv 5 + 16 * (nv 0 + nv 1 + nv 2) + 88) + 10))))
    (h2 := (nv 0 + nv 1 + nv 2) * (3 * nv 8 + 1740 * nv 5 + 22 * (nv 0 + nv 1 + nv 2) + 132) + 84)

private theorem eval_gdhFinish_mode0
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {mOn mOff fuel : Nat} (hFuel : mOff + 2 * mOn + 4 ≤ fuel)
    (vs : GdhVMState S) (hSt : GdhVMStructInv S mOn mOff vs)
    (env : FEnv)
    (h0 : env 0 = gdhVMStateToFVal vs) (h3 : env 3 = .bytes vs.U)
    (h4 : env 4 = .bytes vs.V) (h8 : env 8 = .nat 1) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel finishMode0Stmt env
      (do
        let spkPows ← spkPowsSpec emitPrim vs.stA.st1.sim.base.spkBundles
        match ← scanInitDh1Spec emitPrim emitDdh spkPows vs.stA.st1.sim.advKeyPows vs.U vs.V
            vs.stA.st1.sim.base.sessions with
        | some z => pure z
        | none =>
          match ← scanRespDh1Spec emitPrim emitDdh vs.stA.st1.sim.base.spkBundles vs.U vs.V
              vs.stA.st1.sim.base.respSessions with
          | some z => pure z
          | none => pure (List.replicate 32 0))
      (fun res e' c => e' 0 = .bytes res ∧ c.q ≤ 4 * mOn ∧
        (EmitShort emitPrim → res.length ≤ 2 ^ 14) ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → GdhVMInv S mOn mOff maxB vs →
          CostLe c (4 * mOn)
            (mOn * (3 * primUnitStep (cS + 2) maxB + 1740 * cS + 22 * mOn + 122) + 100)
            (mOn * (3 * primUnitBulk cB maxB + 1740 * cB + 2 ^ 15 * mOn))
            (mOn * (3 * primUnitHeap (cH + 3) maxB + 1740 * cH + 22 * mOn + 132) + 84))) := by
  let spks := vs.stA.st1.sim.base.spkBundles
  let advPows := vs.stA.st1.sim.advKeyPows
  let ss := vs.stA.st1.sim.base.sessions
  let rs := vs.stA.st1.sim.base.respSessions
  obtain ⟨f0, rfl⟩ := Nat.exists_eq_add_of_le'
    (Nat.le_trans (by decide : 1 ≤ 4) (Nat.le_trans (Nat.le_add_left 4 _) hFuel))
  have hf0 : 2 * mOn + 3 ≤ f0 := Nat.le_of_succ_le_succ
    (Nat.le_trans (Nat.le_add_left _ mOff) (by simpa only [Nat.add_assoc] using hFuel))
  have hfSpk : spks.length + 2 ≤ f0 :=
    Nat.le_trans (Nat.add_le_add_right hSt.spkLen 2)
      (Nat.le_trans (Nat.add_le_add (by rw [Nat.two_mul]; exact Nat.le_add_left mOn mOn) (by decide)) hf0)
  have hfResp : rs.length + spks.length + 1 ≤ f0 :=
    Nat.le_trans (Nat.add_le_add_right (by rw [Nat.two_mul]; exact Nat.add_le_add hSt.respLen hSt.spkLen) 1)
      (Nat.le_trans (Nat.add_le_add_left (by decide : 1 ≤ 3) (2 * mOn)) hf0)
  rw [env_patch (env_patch (env_patch (env_patch rfl h0) h3) h4) h8]
  refine EvalOk.peel_prefix (n := 1) (cPre := { steps := 1 }) rfl ?_
  refine evalOk_seq_call (gdhFProg_get_spkPows cfg S b) rfl rfl
    (eval_spkPowsFn hO hC cfg S b spks hfSpk)
    fun spkPows e1 c1 ⟨h10, hSpkPowLen, hq1, hSpkPowBytes, hc1⟩ => ?_
  rw [h10]
  have hfInit : ss.length + max spkPows.length advPows.length + 2 ≤ f0 :=
    Nat.le_trans (Nat.add_le_add_right (by
      rw [Nat.two_mul]
      exact Nat.add_le_add hSt.sessLen (Nat.max_le.mpr ⟨by rw [hSpkPowLen]; exact hSt.spkLen, hSt.advPowsLen⟩)) 2)
      (Nat.le_trans (Nat.add_le_add_left (by decide : 2 ≤ 3) (2 * mOn)) hf0)
  refine EvalOk.peel_prefix (n := 2) (cPre := { steps := 2 }) rfl ?_
  refine evalOk_seq_call (gdhFProg_get_scanInitDh1 cfg S b) rfl rfl
    (eval_scanInitDh1Fn hO hC cfg S b spkPows advPows vs.U vs.V ss hfInit)
    fun init? e2 c2 ⟨h20, hq2, hLen2, hc2⟩ => ?_
  rw [h20]
  cases init? with
  | some z =>
    refine EvalOk.of_evalPureBlock (c := { steps := 4, heap := 4 }) rfl ?_
    refine ⟨rfl,
      by simp only [fcost_add_q, Nat.zero_add, Nat.add_zero]
         obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hSt.sessSumLen
         have hq := Nat.add_le_add (Nat.le_trans hq1 hSt.spkLen) hq2
         rw [hd] at hq ⊢
         exact Nat.le_trans hq (NExpr.le_of_check [ss.length, rs.length, d]
           ((nv 0 + nv 1 + nv 2) + 3 * nv 0) (4 * (nv 0 + nv 1 + nv 2))),
      fun hSh => hLen2 z hSh rfl,
      fun {maxB} hSh hInv => ?_⟩
    have hC1 := hc1 hInv.maxBGe (fun e he => (hInv.spkBytes e he).2.1)
    have hC2 := hc2 hSh hInv.maxBGe
      (fun p hp => (hSpkPowBytes hSh hInv.maxBGe (fun e he => (hInv.spkBytes e he).1) p hp).1)
      (fun p hp => (hInv.advPowsBytes p hp).1)
      (fun s hs => ⟨(hInv.sessBytes s hs).2.1, (hInv.sessBytes s hs).2.2.2.2.1⟩)
    rw [hSpkPowLen] at hC2
    have hEq : { steps := 1 } + ({ steps := [9].length + 2 } + c1 +
        ({ steps := 2 } + ({ steps := [3, 4, 10, 11, 6].length + 2 } + c2 + { steps := 4, heap := 4 }))) =
        ({ steps := 17, heap := 4 } : FCost) + (c1 + (c2 + ({} : FCost))) := by
      rcases c1 with ⟨s1, b1, q1, h1⟩; rcases c2 with ⟨s2, b2, q2, h2⟩
      dsimp only [HAdd.hAdd, Add.add, FCost.add, List.length_cons, List.length_nil]
      congr 1
      · exact NExpr.eq_of_check [s1, s2] (1 + (3 + nv 0 + (2 + (7 + nv 1 + 4)))) (17 + (nv 0 + (nv 1 + 0)))
      · exact NExpr.eq_of_check [b1, b2] (0 + (0 + nv 0 + (0 + (0 + nv 1 + 0)))) (0 + (nv 0 + (nv 1 + 0)))
      · exact NExpr.eq_of_check [q1, q2] (0 + (0 + nv 0 + (0 + (0 + nv 1 + 0)))) (0 + (nv 0 + (nv 1 + 0)))
      · exact NExpr.eq_of_check [h1, h2] (0 + (0 + nv 0 + (0 + (0 + nv 1 + 4)))) (4 + (nv 0 + (nv 1 + 0)))
    exact CostLe.of_eq hEq (mode0_cost_combine hSt.spkLen hSt.advPowsLen hSt.sessSumLen (by decide) (by decide)
      hC1 hC2 (CostLe.zero_any _ _ _ _) (CostLe.of_sh 17 4))
  | none =>
    refine EvalOk.peel_prefix (n := 2) (cPre := { steps := 2, heap := 4 }) rfl (EvalOk.ifTrue_false rfl ?_)
    refine EvalOk.peel_prefix (n := 1) (cPre := { steps := 1 }) rfl ?_
    refine evalOk_seq_call (gdhFProg_get_scanRespDh1 cfg S b) rfl rfl
      (eval_scanRespDh1Fn hO hC cfg S b spks vs.U vs.V rs hfResp)
      fun resp? e3 c3 ⟨h30, hq3, hLen3, hc3⟩ => ?_
    rw [h30]
    have hQ : c1.q + (c2.q + c3.q) ≤ 4 * mOn := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hSt.sessSumLen
      have hq := Nat.add_le_add (Nat.le_trans hq1 hSt.spkLen) (Nat.add_le_add hq2 hq3)
      rw [hd] at hq ⊢
      exact Nat.le_trans hq (NExpr.le_of_check [ss.length, rs.length, d]
        ((nv 0 + nv 1 + nv 2) + (3 * nv 0 + 2 * nv 1)) (4 * (nv 0 + nv 1 + nv 2)))
    cases resp? with
    | some z =>
      refine EvalOk.of_evalPureBlock (c := { steps := 4, heap := 4 }) rfl ?_
      refine ⟨rfl, by simp only [fcost_add_q, Nat.zero_add, Nat.add_zero]; exact hQ,
        fun hSh => hLen3 z hSh rfl, fun {maxB} hSh hInv => ?_⟩
      have hC1 := hc1 hInv.maxBGe (fun e he => (hInv.spkBytes e he).2.1)
      have hC2 := hc2 hSh hInv.maxBGe
        (fun p hp => (hSpkPowBytes hSh hInv.maxBGe (fun e he => (hInv.spkBytes e he).1) p hp).1)
        (fun p hp => (hInv.advPowsBytes p hp).1)
        (fun s hs => ⟨(hInv.sessBytes s hs).2.1, (hInv.sessBytes s hs).2.2.2.2.1⟩)
      rw [hSpkPowLen] at hC2
      have hC3 := hc3 hSh hInv.maxBGe (fun e he => (hInv.spkBytes e he).1)
        (fun r hr => (hInv.respBytes r hr).2.2.2.2.1)
      have hEq : { steps := 1 } + ({ steps := [9].length + 2 } + c1 +
          ({ steps := 2 } + ({ steps := [3, 4, 10, 11, 6].length + 2 } + c2 +
            ({ steps := 2, heap := 4 } + ({ steps := 1 } + ({ steps := 1 } +
              ({ steps := [3, 4, 9, 6].length + 2 } + c3 + { steps := 4, heap := 4 }))))))) =
          ({ steps := 27, heap := 8 } : FCost) + (c1 + (c2 + c3)) := by
        rcases c1 with ⟨s1, b1, q1, h1⟩; rcases c2 with ⟨s2, b2, q2, h2⟩; rcases c3 with ⟨s3, b3, q3, h3⟩
        dsimp only [HAdd.hAdd, Add.add, FCost.add, List.length_cons, List.length_nil]
        congr 1
        · exact NExpr.eq_of_check [s1, s2, s3] (1 + (3 + nv 0 + (2 + (7 + nv 1 + (2 + (1 + (1 + (6 + nv 2 + 4)))))))) (27 + (nv 0 + (nv 1 + nv 2)))
        · exact NExpr.eq_of_check [b1, b2, b3] (0 + (0 + nv 0 + (0 + (0 + nv 1 + (0 + (0 + (0 + (0 + nv 2 + 0)))))))) (0 + (nv 0 + (nv 1 + nv 2)))
        · exact NExpr.eq_of_check [q1, q2, q3] (0 + (0 + nv 0 + (0 + (0 + nv 1 + (0 + (0 + (0 + (0 + nv 2 + 0)))))))) (0 + (nv 0 + (nv 1 + nv 2)))
        · exact NExpr.eq_of_check [h1, h2, h3] (0 + (0 + nv 0 + (0 + (0 + nv 1 + (4 + (0 + (0 + (0 + nv 2 + 4)))))))) (8 + (nv 0 + (nv 1 + nv 2)))
      exact CostLe.of_eq hEq (mode0_cost_combine hSt.spkLen hSt.advPowsLen hSt.sessSumLen (by decide) (by decide)
        hC1 hC2 hC3 (CostLe.of_sh 27 8))
    | none =>
      refine EvalOk.of_evalPureBlock (c := { steps := 37, heap := 40 }) rfl ?_
      refine ⟨rfl, by simp only [fcost_add_q, Nat.zero_add, Nat.add_zero]; exact hQ,
        fun _ => len32_le_2p14 (by decide), fun {maxB} hSh hInv => ?_⟩
      have hC1 := hc1 hInv.maxBGe (fun e he => (hInv.spkBytes e he).2.1)
      have hC2 := hc2 hSh hInv.maxBGe
        (fun p hp => (hSpkPowBytes hSh hInv.maxBGe (fun e he => (hInv.spkBytes e he).1) p hp).1)
        (fun p hp => (hInv.advPowsBytes p hp).1)
        (fun s hs => ⟨(hInv.sessBytes s hs).2.1, (hInv.sessBytes s hs).2.2.2.2.1⟩)
      rw [hSpkPowLen] at hC2
      have hC3 := hc3 hSh hInv.maxBGe (fun e he => (hInv.spkBytes e he).1)
        (fun r hr => (hInv.respBytes r hr).2.2.2.2.1)
      have hEq : { steps := 1 } + ({ steps := [9].length + 2 } + c1 +
          ({ steps := 2 } + ({ steps := [3, 4, 10, 11, 6].length + 2 } + c2 +
            ({ steps := 2, heap := 4 } + ({ steps := 1 } + ({ steps := 1 } +
              ({ steps := [3, 4, 9, 6].length + 2 } + c3 + { steps := 37, heap := 40 }))))))) =
          ({ steps := 60, heap := 44 } : FCost) + (c1 + (c2 + c3)) := by
        rcases c1 with ⟨s1, b1, q1, h1⟩; rcases c2 with ⟨s2, b2, q2, h2⟩; rcases c3 with ⟨s3, b3, q3, h3⟩
        dsimp only [HAdd.hAdd, Add.add, FCost.add, List.length_cons, List.length_nil]
        congr 1
        · exact NExpr.eq_of_check [s1, s2, s3] (1 + (3 + nv 0 + (2 + (7 + nv 1 + (2 + (1 + (1 + (6 + nv 2 + 37)))))))) (60 + (nv 0 + (nv 1 + nv 2)))
        · exact NExpr.eq_of_check [b1, b2, b3] (0 + (0 + nv 0 + (0 + (0 + nv 1 + (0 + (0 + (0 + (0 + nv 2 + 0)))))))) (0 + (nv 0 + (nv 1 + nv 2)))
        · exact NExpr.eq_of_check [q1, q2, q3] (0 + (0 + nv 0 + (0 + (0 + nv 1 + (0 + (0 + (0 + (0 + nv 2 + 0)))))))) (0 + (nv 0 + (nv 1 + nv 2)))
        · exact NExpr.eq_of_check [h1, h2, h3] (0 + (0 + nv 0 + (0 + (0 + nv 1 + (4 + (0 + (0 + (0 + nv 2 + 40)))))))) (44 + (nv 0 + (nv 1 + nv 2)))
      exact CostLe.of_eq hEq (mode0_cost_combine hSt.spkLen hSt.advPowsLen hSt.sessSumLen (by decide) (by decide)
        hC1 hC2 hC3 (CostLe.of_sh 60 44))

/-- Evaluation theorem for `80` (`gdhFinishFn`). -/
theorem eval_gdhFinishFn
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {mOn mOff fuel : Nat} (hFuel : mOff + 2 * mOn + 4 ≤ fuel)
    (vs : GdhVMState S) (hSt : GdhVMStructInv S mOn mOff vs) (aOut : Bool) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel (gdhFinishFn (effMode cfg.mode)).body
      (mkCalleeEnv [gdhVMStateToFVal vs, .bool aOut])
      (gdhFinishSpec emitPrim emitDdh cfg vs)
      (fun res e' c => e' 0 = .bytes res ∧
        c.q ≤ mOff + (if effMode cfg.mode == 0 then 4 * mOn else 0) ∧
        (EmitShort emitPrim → res.length ≤ 2 ^ 14) ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → GdhVMInv S mOn mOff maxB vs →
          CostLe c (mOff + 4 * mOn)
            (mOff * (44 + 1740 * cS) +
              mOn * (3 * primUnitStep (cS + 2) maxB + 1740 * cS + 22 * mOn + 122) + 128)
            (mOff * (1740 * cB) +
              mOn * (3 * primUnitBulk cB maxB + 1740 * cB + 2 ^ 15 * mOn))
            (mOff * (60 + 1740 * cH) +
              mOn * (3 * primUnitHeap (cH + 3) maxB + 1740 * cH + 22 * mOn + 132) + 112))) := by
  obtain ⟨f0, hfEq⟩ := Nat.exists_eq_add_of_le'
    (Nat.le_trans (by decide : 1 ≤ 4) (Nat.le_trans (Nat.le_add_left 4 _) hFuel))
  have hfCand : vs.advCands.length + 1 ≤ f0 := Nat.le_of_succ_le_succ
    (Nat.le_trans (Nat.add_le_add (Nat.le_trans hSt.advCandsLen (Nat.le_add_right mOff (2 * mOn))) (by decide : 2 ≤ 4))
      (by rw [← Nat.add_one, ← hfEq]; exact hFuel))
  refine EvalOk.peel_prefix (n := 4) (cPre := { steps := 4 }) rfl ?_
  rw [hfEq]
  refine evalOk_seq_call (gdhFProg_get_findDdhCand cfg S b) rfl rfl
    (eval_findDdhCandFn hO hC cfg S b vs.U vs.V vs.advCands hfCand)
    fun cand? e2 c2 ⟨h20, hMem, hc2⟩ => ?_
  rw [h20]
  have hc2' : CostLe c2 mOff (mOff * (44 + 1740 * cS) + 10) (mOff * (1740 * cB)) (mOff * (60 + 1740 * cH) + 10) :=
    hc2.mono hSt.advCandsLen
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ hSt.advCandsLen) 10)
      (Nat.mul_le_mul_right _ hSt.advCandsLen)
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ hSt.advCandsLen) 10)
  cases cand? with
  | some z =>
    refine EvalOk.of_evalPureBlock (c := { steps := 5, heap := 6 }) rfl ?_
    refine ⟨rfl,
      by simp only [fcost_add_q, Nat.zero_add, Nat.add_zero]; exact Nat.le_trans hc2'.1 (Nat.le_add_right _ _),
      fun _ => len32_le_2p14 (hSt.advCandsBytes z (hMem z rfl)),
      fun {maxB} _ _ =>
        ((CostLe.of_stepk 4).add (((CostLe.of_stepk 5).add hc2').add (CostLe.of_sh 5 6))).poly_mono
          [mOff, mOn, cS, cB, cH,
           primUnitStep (cS + 2) maxB, primUnitBulk cB maxB, primUnitHeap (cH + 3) maxB]
          (q1 := 0 + (0 + nv 0 + 0)) (q2 := nv 0 + 4 * nv 1)
          (s1 := 4 + (5 + (nv 0 * (44 + 1740 * nv 2) + 10) + 5))
          (s2 := nv 0 * (44 + 1740 * nv 2) + nv 1 * (3 * nv 5 + 1740 * nv 2 + 22 * nv 1 + 122) + 128)
          (b1 := 0 + (0 + nv 0 * (1740 * nv 3) + 0))
          (b2 := nv 0 * (1740 * nv 3) + nv 1 * (3 * nv 6 + 1740 * nv 3 + 32768 * nv 1))
          (h1 := 0 + (0 + (nv 0 * (60 + 1740 * nv 4) + 10) + 6))
          (h2 := nv 0 * (60 + 1740 * nv 4) + nv 1 * (3 * nv 7 + 1740 * nv 4 + 22 * nv 1 + 132) + 112)⟩
  | none =>
    refine EvalOk.peel_prefix (n := 3) (cPre := { steps := 3, heap := 6 }) rfl (EvalOk.ifTrue_false rfl ?_)
    refine EvalOk.peel_prefix (n := 3) (cPre := { steps := 3, heap := 6 }) rfl ?_
    cases hMode : (effMode cfg.mode == 0) with
    | true =>
      have hEq0 : effMode cfg.mode = 0 := Nat.eq_of_beq_eq_true hMode
      simp only [↓reduceIte]
      refine EvalOk.ifTrue_true (by simp only [Function.update_self, FBinOp.eval, hEq0]; rfl) ?_
      refine (eval_gdhFinish_mode0 hO hC cfg S b (by rw [← hfEq]; exact hFuel) vs hSt _ rfl rfl rfl rfl).conseq rfl
        fun res e' cM ⟨he0', hqM, hLen', hcM⟩ =>
          ⟨he0', by simp only [fcost_add_q, Nat.zero_add]; exact Nat.add_le_add hc2'.1 hqM, hLen',
           fun {maxB} hSh hInv =>
             ((CostLe.of_stepk 4).add (((CostLe.of_stepk 5).add hc2').add ((CostLe.of_sh 3 6).add
               (CostLe.of_step1.add ((CostLe.of_sh 3 6).add (CostLe.of_step1.add (hcM hSh hInv))))))).poly_mono
               [mOff, mOn, cS, cB, cH,
                primUnitStep (cS + 2) maxB, primUnitBulk cB maxB, primUnitHeap (cH + 3) maxB]
               (q1 := 0 + (0 + nv 0 + (0 + (0 + (0 + (0 + 4 * nv 1)))))) (q2 := nv 0 + 4 * nv 1)
               (s1 := 4 + (5 + (nv 0 * (44 + 1740 * nv 2) + 10) +
                 (3 + (1 + (3 + (1 + (nv 1 * (3 * nv 5 + 1740 * nv 2 + 22 * nv 1 + 122) + 100)))))))
               (s2 := nv 0 * (44 + 1740 * nv 2) + nv 1 * (3 * nv 5 + 1740 * nv 2 + 22 * nv 1 + 122) + 128)
               (b1 := 0 + (0 + nv 0 * (1740 * nv 3) +
                 (0 + (0 + (0 + (0 + nv 1 * (3 * nv 6 + 1740 * nv 3 + 32768 * nv 1)))))))
               (b2 := nv 0 * (1740 * nv 3) + nv 1 * (3 * nv 6 + 1740 * nv 3 + 32768 * nv 1))
               (h1 := 0 + (0 + (nv 0 * (60 + 1740 * nv 4) + 10) +
                 (6 + (0 + (6 + (0 + (nv 1 * (3 * nv 7 + 1740 * nv 4 + 22 * nv 1 + 132) + 84)))))))
               (h2 := nv 0 * (60 + 1740 * nv 4) + nv 1 * (3 * nv 7 + 1740 * nv 4 + 22 * nv 1 + 132) + 112)⟩
    | false =>
      have hNe0 : effMode cfg.mode ≠ 0 := by intro h; rw [h] at hMode; cases hMode
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      refine EvalOk.ifTrue_false (by simp only [Function.update_self, FBinOp.eval, decide_eq_false hNe0]) ?_
      refine EvalOk.of_evalPureBlock (c := { steps := 34, heap := 36 }) rfl ?_
      exact ⟨rfl, by simp only [fcost_add_q, Nat.zero_add, Nat.add_zero]; exact hc2'.1,
        fun _ => len32_le_2p14 (by decide),
        fun {maxB} _ _ =>
          ((CostLe.of_stepk 4).add (((CostLe.of_stepk 5).add hc2').add ((CostLe.of_sh 3 6).add
            (CostLe.of_step1.add ((CostLe.of_sh 3 6).add (CostLe.of_step1.add (CostLe.of_sh 34 36))))))).poly_mono
            [mOff, mOn, cS, cB, cH,
             primUnitStep (cS + 2) maxB, primUnitBulk cB maxB, primUnitHeap (cH + 3) maxB]
            (q1 := 0 + (0 + nv 0 + (0 + (0 + (0 + (0 + 0)))))) (q2 := nv 0 + 4 * nv 1)
            (s1 := 4 + (5 + (nv 0 * (44 + 1740 * nv 2) + 10) + (3 + (1 + (3 + (1 + 34))))))
            (s2 := nv 0 * (44 + 1740 * nv 2) + nv 1 * (3 * nv 5 + 1740 * nv 2 + 22 * nv 1 + 122) + 128)
            (b1 := 0 + (0 + nv 0 * (1740 * nv 3) + (0 + (0 + (0 + (0 + 0))))))
            (b2 := nv 0 * (1740 * nv 3) + nv 1 * (3 * nv 6 + 1740 * nv 3 + 32768 * nv 1))
            (h1 := 0 + (0 + (nv 0 * (60 + 1740 * nv 4) + 10) + (6 + (0 + (6 + (0 + 36))))))
            (h2 := nv 0 * (60 + 1740 * nv 4) + nv 1 * (3 * nv 7 + 1740 * nv 4 + 22 * nv 1 + 132) + 112)⟩

end
end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalFinish
