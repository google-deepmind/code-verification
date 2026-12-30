/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalAcceptTail -- proof-setup: allow-public-import
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalInitFinish
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalRoHelpers
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalPatchHelpers
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalKeyHandlers

/-! # Pure `FunVM` Evaluation of `gdhAcceptFinishFn` (`71`)

Proves `eval_gdhAcceptFinishFn` (`71`) by stepping the `pack` unpack prefix, `computePos`
for DH1–DH3, conditional DH4 (`computePos` when `opkMode = true`, `isCanonical` when
`opkMode = false`, `none` when `isOpk = false`), `fgFindMatchFn`, optional `sampleDRKey96`
+ `fgL`/`fgSessL` update, and delegating to `GdhEvalAcceptTail.eval_acceptFinishTail`.
-/

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalAcceptFinish

open _root_.SignalPqxdh (Bytes DRKey HandshakeHdr KeyIndResponse OpkEntry PrimQuery DdhQuery
  SigQuery PrincipalEntry QueryBudget SessionId Setup SpkBundleEntry primSpec)
open _root_.SignalPqxdh.Security.FgGapDh (FgPatchEntry FgPoS)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FBinOp FCost FEnv FStmt FVal OracleHandler
  evalPureAtom mkCalleeEnv)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Avl (seqList)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (drKeyToFVal idPrimIsCanonical
  idSampleDRKey96 optToFVal primAnsToFVal primQueryArgs sampleDRKey96VM)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib (HandlesSigDdhOracle)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg (cryptoBaseId handshakeHdrToFVal
  keyIndRespToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase (EvalOk evalPureBlock
  evalPurePrefix hdrBytesLe opkEntryToFVal prinEntryToFVal spkEntryToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers (EmitShort fcost_add_q
  primCap_isCanonical_le primUnitBulk primUnitHeap primUnitStep)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEntryEval (respBytesLe)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhProg (GdhCfg gdhAcceptFinishFn gdhFProg
  idComputePos idFgFindMatch)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalBase (GdhVMInv GdhVMState
  GdhVMStructInv NExpr SigDdhCostBounded env_patch fgEntryBytesLe fgPatchEntryToFVal fgPoSBytesLe
  fgPoSToFVal gdhVMStateToFVal nv)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalCoreHelpers (CostLe)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalPatchHelpers (computePosSpec
  eval_call_prim fgQueryCap_le_of_bytesLe)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalRoHelpers (eval_call_sampleDRKey96_gdh)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalInitTail (applyOptFgEntry
  eval_call_computePos_gdh pushInitFgEntry)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalInitFinish (evalOk_seq_post
  eval_call_fgFindMatch_gdh)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalAcceptTail (GdhRespUsedInv
  acceptFinishTailStmt eval_acceptFinishTail gdhAcceptFinishSpec)

public section

section AcceptFinish

variable {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
variable {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
variable {emitSig : (q : SigQuery) → OracleComp (unifSpec + W) Bytes}
variable {emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool}
variable {qCostPrim : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost}
variable {qCostSig : (q : SigQuery) → Bytes → Nat → Nat → FCost}
variable {qCostDdh : (q : DdhQuery) → Bool → Nat → Nat → FCost} {cS cB cH : Nat}

private def acceptAfterPatchStmt : FStmt :=
  .seq (.getTag 9 17) (.seq (.constNat 6 1) (.seq (.natOp 9 .eq 9 6)
    (.seq (.ifTrue 9 (.getPay 17 17) (seqList [
      .call 17 (cryptoBaseId + idSampleDRKey96) [], .mkTuple 20 [20, 21, 18, 23, 10, 17],
      .mkCons 12 20 12, .setField 0 0 11 12, .getField 12 0 12, .mkCons 12 20 12,
      .setField 0 0 12 12])) acceptFinishTailStmt)))

private def acceptPos4Stmt (opkMode : Bool) : FStmt :=
  .ifTrue 1
    (seqList [.constBool 23 opkMode,
      .ifTrue 23
        (seqList [.getField 12 8 3, .getField 23 8 4, .call 23 idComputePos [17, 12, 13, 23],
          .mkTag 23 1 23])
        (seqList [.getField 12 2 8, .call 23 (cryptoBaseId + idPrimIsCanonical) [12],
          .mkTuple 23 [12, 23], .mkTag 23 0 23, .mkTag 23 1 23])])
    (seqList [.constUnit 23, .mkTag 23 0 23])

private def acceptAfterPos1Stmt (opkMode : Bool) : FStmt :=
  .seq (.getField 21 6 1) (.seq (.getField 22 6 2) (.seq (.call 21 idComputePos [17, 21, 13, 22])
    (.seq (.call 18 idComputePos [17, 18, 13, 19])
      (.seq (acceptPos4Stmt opkMode)
        (.seq (.getField 12 0 11)
          (.seq (.call 17 idFgFindMatch [20, 21, 18, 23, 10, 12]) acceptAfterPatchStmt))))))

private theorem eval_acceptFinish_pre20 (opkMode : Bool) {S : Setup} (vs : GdhVMState S)
    (isOpk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv) (thirdVal : Nat)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (vO : FVal) (hdr : HandshakeHdr)
    (ss dh4Check : Bytes) (senderHonest : Bool) :
    let pack : FVal := .tuple [.nat k.val, .nat j.val, .nat thirdVal,
      prinEntryToFVal k.val kEntry, spkEntryToFVal (k.val, j.val) bEntry, vO,
      handshakeHdrToFVal hdr, .bytes ss, .bytes dh4Check, .bool senderHonest]
    ∃ e1 c1, evalPurePrefix 20 (gdhAcceptFinishFn opkMode).body
      (mkCalleeEnv [gdhVMStateToFVal vs, .bool isOpk, pack]) {} =
      some (.seq (.call 20 idComputePos [17, 18, 11, 19]) (acceptAfterPos1Stmt opkMode), e1, c1) ∧
      e1 0 = gdhVMStateToFVal vs ∧ e1 1 = .bool isOpk ∧ e1 2 = pack ∧
      e1 3 = .nat k.val ∧ e1 4 = .nat j.val ∧ e1 5 = .nat thirdVal ∧
      e1 6 = prinEntryToFVal k.val kEntry ∧ e1 7 = spkEntryToFVal (k.val, j.val) bEntry ∧
      e1 8 = vO ∧ e1 10 = .bytes ss ∧ e1 11 = .bytes hdr.ikAPk ∧ e1 13 = .bytes hdr.ekAPk ∧
      e1 14 = .nat hdr.spkId.toNat ∧ e1 15 = .nat hdr.pqspkId.toNat ∧ e1 16 = .bytes hdr.kemCt ∧
      e1 17 = .bytes [] ∧ e1 18 = .bytes bEntry.spkSk ∧ e1 19 = .bytes bEntry.spkPk ∧
      CostLe c1 0 20 0 2 :=
  ⟨_, { steps := 20, heap := 2 }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide⟩

private theorem eval_acceptPos4
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget) {fuel : Nat}
    (opkMode isOpk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv) (thirdVal : Nat)
    (oEntry? : Option OpkEntry) (ekAPk dh4Check : Bytes) (hFuel : 2 ≤ fuel) {env : FEnv}
    (h1 : env 1 = .bool isOpk)
    (h2 : ∃ fs, env 2 = .tuple fs ∧ fs[8]? = some (.bytes dh4Check))
    (h8 : isOpk = true → ∃ oe, oEntry? = some oe ∧ env 8 = opkEntryToFVal (k.val, j.val, thirdVal) oe)
    (h13 : env 13 = .bytes ekAPk) (h17 : env 17 = .bytes []) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel (acceptPos4Stmt opkMode) env
      (if isOpk then
        if opkMode then do
          let oe := oEntry?.getD ⟨[], [], false⟩
          let p4 ← computePosSpec emitPrim [] oe.opkSk ekAPk oe.opkPk
          pure (some p4)
        else do
          let c4 ← emitPrim (.isCanonical dh4Check)
          pure (some (.secret dh4Check c4))
      else pure none)
      (fun pos4? e' c =>
        e' 23 = optToFVal fgPoSToFVal pos4? ∧ (∀ v, v ≠ 12 → v ≠ 23 → e' v = env v) ∧ c.q ≤ 2 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → ekAPk.length ≤ maxB →
          dh4Check.length ≤ maxB →
          (∀ oe, isOpk = true → oEntry? = some oe → oe.opkSk.length ≤ maxB ∧ oe.opkPk.length ≤ maxB) →
          (∀ p, pos4? = some p → fgPoSBytesLe maxB p) ∧
          CostLe c 2 (2 * primUnitStep (cS + 2) maxB + 40)
            (2 * primUnitBulk cB maxB) (2 * primUnitHeap (cH + 3) maxB + 40))) := by
  have hFuel1 : 1 ≤ fuel := Nat.le_trans (by decide : 1 ≤ 2) hFuel
  dsimp only [acceptPos4Stmt]
  cases isOpk with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine EvalOk.ifTrue_false h1 ?_
    refine EvalOk.of_evalPureBlock (c := { steps := 2, heap := 4 }) rfl ?_
    exact ⟨rfl, fun v _ h23 => by simp only [Function.update_apply, h23, ↓reduceIte], by decide,
      fun _ _ _ _ _ => ⟨(fun _ hp => nomatch hp),
        by decide, Nat.le_trans (by decide : 3 ≤ 40) (Nat.le_add_left _ _),
        Nat.zero_le _, Nat.le_trans (by decide : 4 ≤ 40) (Nat.le_add_left _ _)⟩⟩
  | true =>
    simp only [↓reduceIte]
    refine EvalOk.ifTrue_true h1 ?_
    refine EvalOk.peel_prefix (n := 1) (cPre := { steps := 1, heap := 2 }) rfl ?_
    cases opkMode with
    | true =>
      simp only [↓reduceIte]
      rcases h8 rfl with ⟨oe, rfl, h8v⟩
      simp only [Option.getD_some]
      refine EvalOk.ifTrue_true rfl ?_
      have hGF : evalPurePrefix 2 (seqList [.getField 12 8 3, .getField 23 8 4,
            .call 23 idComputePos [17, 12, 13, 23], .mkTag 23 1 23])
          (Function.update env 23 (.bool true)) {} =
          some (.seq (.call 23 idComputePos [17, 12, 13, 23]) (.mkTag 23 1 23),
            Function.update (Function.update (Function.update env 23 (.bool true))
              12 (.bytes oe.opkSk)) 23 (.bytes oe.opkPk), { steps := 2 }) := by
        simp only [seqList, evalPurePrefix, evalPureBlock, evalPureAtom, Function.update_apply,
          Nat.reduceEqDiff, ↓reduceIte, h8v, opkEntryToFVal, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.map_some, HAdd.hAdd, Add.add, FCost.add]
      refine EvalOk.peel_prefix hGF ?_
      refine evalOk_seq_post (eval_call_computePos_gdh (oracleSem := oracleSem) hO hC cfg S b
        (dst := 23) (vSk1 := 17) (vSk2 := 12) (vPk1 := 13) (vPk2 := 23) hFuel
        (by simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h17])
        (by simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte])
        (by simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h13])
        (by simp only [Function.update_apply, ↓reduceIte])) ?_
      intro p4 e2 cPos ⟨he2, hqPos, hPosB, hCPos⟩
      subst he2
      refine EvalOk.of_evalPureBlock (c := { steps := 1, heap := 3 }) rfl ?_
      refine ⟨rfl, fun v h12 h23 => by simp only [Function.update_apply, h12, h23, ↓reduceIte],
        by simpa only [fcost_add_q, Nat.zero_add, Nat.add_zero] using hqPos, fun {maxB} hES hB hEkB _ hOeB => ?_⟩
      rcases hOeB oe trivial rfl with ⟨hSkB, hPkB⟩
      exact ⟨(fun p hp => by cases hp; exact hPosB hES hB hEkB hPkB),
        (CostLe.of_step1.add ((CostLe.of_sh 1 2).add (CostLe.of_step1.add ((CostLe.of_stepk 2).add
          ((hCPos hES hB (Nat.zero_le _) hSkB hEkB hPkB).add (CostLe.of_sh 1 3)))))).poly_mono
          [primUnitStep (cS + 2) maxB, primUnitBulk cB maxB, primUnitHeap (cH + 3) maxB]
          (q1 := 0 + (0 + (0 + (0 + (2 + 0))))) (q2 := 2)
          (s1 := 1 + (1 + (1 + (2 + (2 * nv 0 + 32 + 1))))) (s2 := 2 * nv 0 + 40)
          (b1 := 0 + (0 + (0 + (0 + (2 * nv 1 + 0))))) (b2 := 2 * nv 1)
          (h1 := 0 + (2 + (0 + (0 + (2 * nv 2 + 32 + 3))))) (h2 := 2 * nv 2 + 40)⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases h2 with ⟨fs, h2t, h28⟩
      refine EvalOk.ifTrue_false rfl ?_
      have hGF : evalPureBlock (.getField 12 2 8) (Function.update env 23 (.bool false)) =
          some (Function.update (Function.update env 23 (.bool false)) 12 (.bytes dh4Check), { steps := 1 }) := by
        simp only [evalPureBlock, evalPureAtom, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte,
          h2t, h28, Option.map_some]
      refine EvalOk.seq_pureBlock hGF ?_
      refine evalOk_seq_post (eval_call_prim (oracleSem := oracleSem) hO hC cfg S b
        (.isCanonical dh4Check) hFuel1 rfl
        (by simp only [List.map_cons, List.map_nil, primQueryArgs, Function.update_apply, ↓reduceIte])) ?_
      intro c4 e2 cCan ⟨he2, _, hqCan, hCCan⟩
      subst he2
      refine EvalOk.of_evalPureBlock (c := { steps := 5, heap := 10 }) rfl ?_
      exact ⟨rfl, fun v h12 h23 => by simp only [Function.update_apply, h12, h23, ↓reduceIte],
        by simp only [fcost_add_q, Nat.zero_add, Nat.add_zero]; exact Nat.le_trans hqCan (by decide),
        fun {maxB} _ hB _ hDh4B _ => ⟨(fun p hp => by cases hp; exact hDh4B),
          (CostLe.of_step1.add ((CostLe.of_sh 1 2).add (CostLe.of_step1.add (CostLe.of_step1.add
            ((hCCan hB (primCap_isCanonical_le hDh4B)).add (CostLe.of_sh 5 10)))))).poly_mono
            [primUnitStep (cS + 2) maxB, primUnitBulk cB maxB, primUnitHeap (cH + 3) maxB]
            (q1 := 0 + (0 + (0 + (0 + (1 + 0))))) (q2 := 2)
            (s1 := 1 + (1 + (1 + (1 + (nv 0 + 3 + 5))))) (s2 := 2 * nv 0 + 40)
            (b1 := 0 + (0 + (0 + (0 + (nv 1 + 0))))) (b2 := 2 * nv 1)
            (h1 := 0 + (2 + (0 + (0 + (nv 2 + 10))))) (h2 := 2 * nv 2 + 40)⟩⟩

private theorem eval_acceptPatchStep (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {mOn mOff fuel : Nat}
    (vs : GdhVMState S) (pos1 pos2 pos3 : FgPoS) (pos4? : Option FgPoS) (ss : Bytes)
    (hit? : Option DRKey) (hHitMem : ∀ dk, hit? = some dk → ∃ e ∈ vs.stA.st1.sim.fgL, e.dk = dk)
    (hSt : GdhVMStructInv S mOn mOff vs) (hFuel1 : 1 ≤ fuel) {env : FEnv}
    (h0 : env 0 = gdhVMStateToFVal vs) (h9 : env 9 = .bool hit?.isSome)
    (h10 : env 10 = .bytes ss)
    (h12 : env 12 = .list (vs.stA.st1.sim.fgL.map fgPatchEntryToFVal))
    (h17 : env 17 = optToFVal drKeyToFVal hit?) (h18 : env 18 = fgPoSToFVal pos3)
    (h20 : env 20 = fgPoSToFVal pos1) (h21 : env 21 = fgPoSToFVal pos2)
    (h23 : env 23 = optToFVal fgPoSToFVal pos4?) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel
      (.ifTrue 9 (.getPay 17 17) (seqList [
        .call 17 (cryptoBaseId + idSampleDRKey96) [], .mkTuple 20 [20, 21, 18, 23, 10, 17],
        .mkCons 12 20 12, .setField 0 0 11 12, .getField 12 0 12, .mkCons 12 20 12,
        .setField 0 0 12 12])) env
      (match hit? with
        | some dk => pure (dk, (none : Option FgPatchEntry))
        | none => do
          let dk ← sampleDRKey96VM (W := W)
          pure (dk, some (⟨pos1, pos2, pos3, pos4?, ss, dk⟩ : FgPatchEntry)))
      (fun res e' c =>
        e' 0 = gdhVMStateToFVal (applyOptFgEntry vs res.2) ∧
        e' 17 = drKeyToFVal res.1 ∧
        (∀ v, v ≠ 0 → v ≠ 12 → v ≠ 17 → v ≠ 20 → e' v = env v) ∧
        res.1.rootKey.length = 32 ∧ res.1.chainKey.length = 32 ∧ res.1.pqrKey.length = 32 ∧
        (∀ e, res.2 = some e →
          e.dk.rootKey.length = 32 ∧ e.dk.chainKey.length = 32 ∧ e.dk.pqrKey.length = 32 ∧
          (∀ {maxB}, fgPoSBytesLe maxB pos1 → fgPoSBytesLe maxB pos2 → fgPoSBytesLe maxB pos3 →
            (∀ p, pos4? = some p → fgPoSBytesLe maxB p) → ss.length ≤ maxB → fgEntryBytesLe maxB e)) ∧
        CostLe c 0 123 32 164) := by
  cases hit? with
  | some dk =>
    refine EvalOk.ifTrue_true h9 ?_
    rcases hHitMem dk rfl with ⟨e0, he0, rfl⟩
    have hDk32 := hSt.fgLDkLen e0 he0
    rw [env_patch (env_patch rfl h0) h17]
    refine EvalOk.of_evalPureBlock (c := { steps := 1 }) rfl ?_
    exact ⟨rfl, rfl, fun v _ _ h17' _ => by simp only [Function.update_apply, h17', ↓reduceIte],
      hDk32.1, hDk32.2.1, hDk32.2.2, (fun _ h => nomatch h), by decide, by decide, by decide, by decide⟩
  | none =>
    refine EvalOk.ifTrue_false h9 ?_
    dsimp only [seqList]
    refine evalOk_seq_post (eval_call_sampleDRKey96_gdh (oracleSem := oracleSem) cfg S b hFuel1)
      fun dk e2 cS ⟨he2, hR, hC', hP, hCS⟩ => ?_
    subst he2
    rw [env_patch (env_patch (env_patch (env_patch (env_patch (env_patch (env_patch rfl
      h0) h10) h12) h18) h20) h21) h23]
    refine EvalOk.of_evalPureBlock (c := { steps := 12, bulk := 32, heap := 50 }) rfl ?_
    exact ⟨rfl, rfl, fun v h0' h12' h17' h20' => by simp only [Function.update_apply, h0', h12', h17', h20', ↓reduceIte],
      hR, hC', hP, (fun e he => by
        cases he; exact ⟨hR, hC', hP, fun h1B h2B h3B h4B hSsB => ⟨h1B, h2B, h3B, h4B, hSsB, hR, hC', hP⟩⟩),
      (CostLe.of_step1.add (hCS.add (CostLe.of_step (s := 12) (b := 32) (h := 50)))).mono
        (by decide) (by decide) (by decide) (by decide)⟩

private theorem acceptFinish_cost_combine {cPre cP1 c2 cP2 cP3 cP4 cGet cFM cPt cTail : FCost}
    {mOn mOff maxB cS cB cH : Nat}
    (hPre : CostLe cPre 0 20 0 2)
    (hP1 : CostLe cP1 2 (2 * primUnitStep (cS + 2) maxB + 32) (2 * primUnitBulk cB maxB) (2 * primUnitHeap (cH + 3) maxB + 32))
    (h2 : CostLe c2 0 2 0 0)
    (hP2 : CostLe cP2 2 (2 * primUnitStep (cS + 2) maxB + 32) (2 * primUnitBulk cB maxB) (2 * primUnitHeap (cH + 3) maxB + 32))
    (hP3 : CostLe cP3 2 (2 * primUnitStep (cS + 2) maxB + 32) (2 * primUnitBulk cB maxB) (2 * primUnitHeap (cH + 3) maxB + 32))
    (hP4 : CostLe cP4 2 (2 * primUnitStep (cS + 2) maxB + 40) (2 * primUnitBulk cB maxB) (2 * primUnitHeap (cH + 3) maxB + 40))
    (hGet : CostLe cGet 0 1 0 0)
    (hFM : CostLe cFM (4 * (mOff + mOn)) ((mOff + mOn) * (6960 * cS + 300) + 20)
      ((mOff + mOn) * (6960 * cB + 18 * maxB)) ((mOff + mOn) * (6960 * cH + 324) + 12))
    (hPt : CostLe cPt 0 126 32 170)
    (hTail : CostLe cTail (8 * mOn) (8 * mOn * primUnitStep (cS + 2) maxB + 130 * mOn + 240)
      (8 * mOn * primUnitBulk cB maxB + 8 * mOn * maxB + 96)
      (8 * mOn * primUnitHeap (cH + 3) maxB + 134 * mOn + 320)) :
    CostLe (cPre + (cP1 + (c2 + (cP2 + (cP3 + (cP4 + (cGet + (cFM + (cPt + cTail)))))))))
      (4 * mOff + 12 * mOn + 8)
      ((8 * mOn + 8) * primUnitStep (cS + 2) maxB + (mOff + mOn) * (6960 * cS + 300) + 130 * mOn + 560)
      ((8 * mOn + 8) * primUnitBulk cB maxB + (mOff + mOn) * (6960 * cB + 18 * maxB) + 8 * mOn * maxB + 128)
      ((8 * mOn + 8) * primUnitHeap (cH + 3) maxB + (mOff + mOn) * (6960 * cH + 324) + 134 * mOn + 660) :=
  (hPre.add (hP1.add (h2.add (hP2.add (hP3.add (hP4.add (hGet.add (hFM.add (hPt.add hTail))))))))).poly_mono
    [mOn, mOff, maxB, cS, cB, cH, primUnitStep (cS + 2) maxB, primUnitBulk cB maxB, primUnitHeap (cH + 3) maxB]
    (q1 := 0 + (2 + (0 + (2 + (2 + (2 + (0 + (4 * (nv 1 + nv 0) + (0 + 8 * nv 0)))))))))
    (q2 := 4 * nv 1 + 12 * nv 0 + 8)
    (s1 := 20 + ((2 * nv 6 + 32) + (2 + ((2 * nv 6 + 32) + ((2 * nv 6 + 32) + ((2 * nv 6 + 40) +
      (1 + (((nv 1 + nv 0) * (6960 * nv 3 + 300) + 20) + (126 + (8 * nv 0 * nv 6 + 130 * nv 0 + 240))))))))))
    (s2 := (8 * nv 0 + 8) * nv 6 + (nv 1 + nv 0) * (6960 * nv 3 + 300) + 130 * nv 0 + 560)
    (b1 := 0 + (2 * nv 7 + (0 + (2 * nv 7 + (2 * nv 7 + (2 * nv 7 + (0 + ((nv 1 + nv 0) * (6960 * nv 4 + 18 * nv 2) +
      (32 + (8 * nv 0 * nv 7 + 8 * nv 0 * nv 2 + 96))))))))))
    (b2 := (8 * nv 0 + 8) * nv 7 + (nv 1 + nv 0) * (6960 * nv 4 + 18 * nv 2) + 8 * nv 0 * nv 2 + 128)
    (h1 := 2 + ((2 * nv 8 + 32) + (0 + ((2 * nv 8 + 32) + ((2 * nv 8 + 32) + ((2 * nv 8 + 40) +
      (0 + (((nv 1 + nv 0) * (6960 * nv 5 + 324) + 12) + (170 + (8 * nv 0 * nv 8 + 134 * nv 0 + 320))))))))))
    (h2 := (8 * nv 0 + 8) * nv 8 + (nv 1 + nv 0) * (6960 * nv 5 + 324) + 134 * nv 0 + 660)

/-- Exact evaluation theorem for `gdhAcceptFinishFn opkMode` (`71`). -/
theorem eval_gdhAcceptFinishFn
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {mOn mOff fuel : Nat} (vs : GdhVMState S) (isOpk : Bool)
    (k : Fin S.N_id) (j : Fin S.N_recv) (thirdVal : Nat) (sid : SessionId S)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (oEntry? : Option OpkEntry)
    (vO : FVal) (hdr : HandshakeHdr) (ss dh4Check : Bytes) (senderHonest : Bool)
    (hSidInfo : (isOpk = true → ∃ o : Fin S.N_opk, thirdVal = o.val ∧ sid = .recvOPK k j o) ∧
      (isOpk = false → ∃ l : Fin S.N_no_opk, thirdVal = l.val ∧ sid = .recvNoOPK k j l))
    (hOVal : isOpk = true → ∃ oe, oEntry? = some oe ∧ vO = opkEntryToFVal (k.val, j.val, thirdVal) oe)
    (hNoSid : ∀ r ∈ vs.stA.st1.sim.base.respSessions, r.sid ≠ sid)
    (hSt : GdhVMStructInv S mOn mOff vs) (hRU : GdhRespUsedInv vs)
    (hFuel : mOff + mOn + 4 ≤ fuel) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel (gdhAcceptFinishFn cfg.opkMode).body
      (mkCalleeEnv [gdhVMStateToFVal vs, .bool isOpk,
        .tuple [.nat k.val, .nat j.val, .nat thirdVal,
          prinEntryToFVal k.val kEntry, spkEntryToFVal (k.val, j.val) bEntry, vO,
          handshakeHdrToFVal hdr, .bytes ss, .bytes dh4Check, .bool senderHonest]])
      (gdhAcceptFinishSpec emitPrim emitDdh cfg.opkMode vs isOpk k j thirdVal sid kEntry bEntry
        oEntry? hdr ss dh4Check senderHonest)
      (fun res e' c =>
        e' 0 = .tuple [gdhVMStateToFVal res.2, keyIndRespToFVal res.1] ∧
        GdhVMStructInv S (mOn + 1) mOff res.2 ∧ GdhRespUsedInv res.2 ∧
        c.q ≤ 4 * mOff + 12 * mOn + 8 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → GdhVMInv S mOn mOff maxB vs →
          kEntry.secIKA0.length ≤ maxB → kEntry.ikAPk.length ≤ maxB →
          bEntry.spkSk.length ≤ maxB → bEntry.spkPk.length ≤ maxB → bEntry.pqspkPk.length ≤ maxB →
          (∀ oe, isOpk = true → oEntry? = some oe → oe.opkSk.length ≤ maxB ∧ oe.opkPk.length ≤ maxB) →
          hdrBytesLe maxB hdr → ss.length ≤ maxB → dh4Check.length ≤ maxB →
          GdhVMInv S (mOn + 1) mOff maxB res.2 ∧ respBytesLe maxB res.1 ∧
          CostLe c (4 * mOff + 12 * mOn + 8)
            ((8 * mOn + 8) * primUnitStep (cS + 2) maxB + (mOff + mOn) * (6960 * cS + 300) + 130 * mOn + 560)
            ((8 * mOn + 8) * primUnitBulk cB maxB + (mOff + mOn) * (6960 * cB + 18 * maxB) + 8 * mOn * maxB + 128)
            ((8 * mOn + 8) * primUnitHeap (cH + 3) maxB + (mOff + mOn) * (6960 * cH + 324) + 134 * mOn + 660))) := by
  have hFgLe : vs.stA.st1.sim.fgL.length ≤ mOff + mOn :=
    Nat.le_trans hSt.fgLLen (Nat.add_le_add_left hSt.fgSess_len_le_mOn mOff)
  have hFuelOn4 : mOn + 4 ≤ fuel :=
    Nat.le_trans (Nat.add_le_add_right (Nat.le_add_left mOn mOff) 4) hFuel
  have hFuelFg : vs.stA.st1.sim.fgL.length + 4 ≤ fuel :=
    Nat.le_trans (Nat.add_le_add_right hFgLe 4) hFuel
  have hFuel2 : 2 ≤ fuel := Nat.le_trans (by decide : 2 ≤ 4) (Nat.le_trans (Nat.le_add_left 4 mOn) hFuelOn4)
  have hFuel1 : 1 ≤ fuel := Nat.le_trans (by decide) hFuel2
  rcases eval_acceptFinish_pre20 cfg.opkMode vs isOpk k j thirdVal kEntry bEntry vO hdr ss dh4Check
    senderHonest with ⟨e1, cPre, hPre, h10, h11, h12, h13, h14, h15, h16, h17, h18, h110, h111,
    h113, h114, h115, h116, h117, h118, h119, hcPre⟩
  refine EvalOk.peel_prefix hPre ?_
  dsimp only [gdhAcceptFinishSpec]
  refine evalOk_seq_post (eval_call_computePos_gdh (oracleSem := oracleSem) hO hC cfg S b
    (dst := 20) (vSk1 := 17) (vSk2 := 18) (vPk1 := 11) (vPk2 := 19) hFuel2 h117 h118 h111 h119) ?_
  intro pos1 e2 cP1 ⟨he2, hqP1, hP1B, hCP1⟩
  dsimp only [acceptAfterPos1Stmt]
  have hGetK : evalPurePrefix 2 (.seq (.getField 21 6 1) (.seq (.getField 22 6 2)
        (.seq (.call 21 idComputePos [17, 21, 13, 22])
          (.seq (.call 18 idComputePos [17, 18, 13, 19])
            (.seq (acceptPos4Stmt cfg.opkMode) (.seq (.getField 12 0 11)
              (.seq (.call 17 idFgFindMatch [20, 21, 18, 23, 10, 12]) acceptAfterPatchStmt))))))) e2 {} =
      some (.seq (.call 21 idComputePos [17, 21, 13, 22])
          (.seq (.call 18 idComputePos [17, 18, 13, 19])
            (.seq (acceptPos4Stmt cfg.opkMode) (.seq (.getField 12 0 11)
              (.seq (.call 17 idFgFindMatch [20, 21, 18, 23, 10, 12]) acceptAfterPatchStmt)))),
        Function.update (Function.update e2 21 (.bytes kEntry.secIKA0)) 22 (.bytes kEntry.ikAPk),
        { steps := 2 }) := by
    have h26 : e2 6 = prinEntryToFVal k.val kEntry := by
      simp only [he2, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h16]
    simp only [evalPurePrefix, evalPureBlock, evalPureAtom, h26, prinEntryToFVal,
      Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.map_some, HAdd.hAdd, Add.add, FCost.add]
  refine EvalOk.peel_prefix hGetK ?_
  let e3 := Function.update (Function.update e2 21 (.bytes kEntry.secIKA0)) 22 (.bytes kEntry.ikAPk)
  refine evalOk_seq_post (eval_call_computePos_gdh (oracleSem := oracleSem) hO hC cfg S b
    (dst := 21) (vSk1 := 17) (vSk2 := 21) (vPk1 := 13) (vPk2 := 22) hFuel2
    (by simp only [he2, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h117])
    (by simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte])
    (by simp only [he2, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h113])
    (by simp only [Function.update_apply, ↓reduceIte])) ?_
  intro pos2 e4 cP2 ⟨he4, hqP2, hP2B, hCP2⟩
  refine evalOk_seq_post (eval_call_computePos_gdh (oracleSem := oracleSem) hO hC cfg S b
    (dst := 18) (vSk1 := 17) (vSk2 := 18) (vPk1 := 13) (vPk2 := 19) hFuel2
    (by simp only [he4, he2, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h117])
    (by simp only [he4, he2, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h118])
    (by simp only [he4, he2, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h113])
    (by simp only [he4, he2, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h119])) ?_
  intro pos3 e5 cP3 ⟨he5, hqP3, hP3B, hCP3⟩
  have h5Pres : ∀ v, v ≠ 18 → v ≠ 20 → v ≠ 21 → v ≠ 22 → e5 v = e1 v := fun v h18' h20' h21' h22' => by
    simp only [he5, he4, he2, Function.update_apply, h18', h20', h21', h22', ↓reduceIte]
  refine EvalOk.conseq (comp :=
      (if isOpk then
        if cfg.opkMode then do
          let oe := oEntry?.getD ⟨[], [], false⟩
          let p4 ← computePosSpec emitPrim [] oe.opkSk hdr.ekAPk oe.opkPk
          pure (some p4)
        else do
          let c4 ← emitPrim (.isCanonical dh4Check)
          pure (some (.secret dh4Check c4))
      else pure none) >>= fun pos4? =>
        GdhEvalPatchHelpers.fgFindMatchSpec emitDdh pos1 pos2 pos3 pos4? ss vs.stA.st1.sim.fgL >>= fun hit? =>
          (match hit? with
            | some dk => pure (dk, (none : Option FgPatchEntry))
            | none => do
              let dk ← sampleDRKey96VM (W := W)
              pure (dk, some (⟨pos1, pos2, pos3, pos4?, ss, dk⟩ : FgPatchEntry))) >>= fun p => do
            let vs1 := applyOptFgEntry vs p.2
            let opkPk? : Option Bytes := if isOpk then oEntry?.map OpkEntry.opkPk else none
            let rInit : _root_.SignalPqxdh.KeyIndRespEntry S :=
              { sid := sid, respIkPk := kEntry.ikAPk, spkPk := bEntry.spkPk, opkPk? := opkPk?,
                pqspkPk := bEntry.pqspkPk, hdr := hdr, senderHonest := senderHonest,
                drKeyReal := p.1, drKeyRand := p.1, tested := false, revealed := false }
            let partner? ← ShcrPartnerRoHelpers.findPartnerSpec emitPrim ShcrPartnerRoHelpers.PartnerFields.ofInit
              vs1.stA.st1.sim.base.sessions (ShcrPartnerRoHelpers.PartnerFields.ofResp rInit)
            let dkRand ← match partner? with | some s => pure s.drKeyRand | none => sampleDRKey96VM (W := W)
            let rEntry := { rInit with drKeyRand := dkRand }
            pure (if senderHonest then .acceptFreshResp else .drKeyResp p.1,
              GdhEvalAcceptTail.pushAcceptRespState vs1 isOpk k j thirdVal hdr rEntry))
    ?_ (by
      cases isOpk with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
        apply congrArg (Bind.bind _); funext hit?
        cases hit? with
        | some _ => simp only [pure_bind]; apply congrArg (Bind.bind _); funext p; cases p <;> rfl
        | none => simp only [bind_assoc, pure_bind]; apply congrArg (Bind.bind _); funext _; apply congrArg (Bind.bind _); funext p; cases p <;> rfl
      | true =>
        cases cfg.opkMode <;> simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind] <;>
          (apply congrArg (Bind.bind _); funext _; apply congrArg (Bind.bind _); funext hit?;
           cases hit? with
           | some _ => simp only [pure_bind]; apply congrArg (Bind.bind _); funext p; cases p <;> rfl
           | none => simp only [bind_assoc, pure_bind]; apply congrArg (Bind.bind _); funext _; apply congrArg (Bind.bind _); funext p; cases p <;> rfl))
    (fun _ _ _ h => h)
  refine evalOk_seq_post (eval_acceptPos4 (oracleSem := oracleSem) hO hC cfg S b cfg.opkMode isOpk
    k j thirdVal oEntry? hdr.ekAPk dh4Check hFuel2 (env := e5)
    (by rw [h5Pres 1 (by decide) (by decide) (by decide) (by decide), h11])
    ⟨_, by rw [h5Pres 2 (by decide) (by decide) (by decide) (by decide), h12], rfl⟩
    (fun h => by rcases hOVal h with ⟨oe, hOe, hvO⟩; exact ⟨oe, hOe, by rw [h5Pres 8 (by decide) (by decide) (by decide) (by decide), h18, hvO]⟩)
    (by rw [h5Pres 13 (by decide) (by decide) (by decide) (by decide), h113])
    (by rw [h5Pres 17 (by decide) (by decide) (by decide) (by decide), h117])) ?_
  intro pos4? e6 cP4 ⟨h623, h6Pres, hqP4, hCP4⟩
  have h6E1 : ∀ v, v ≠ 12 → v ≠ 18 → v ≠ 20 → v ≠ 21 → v ≠ 22 → v ≠ 23 → e6 v = e1 v :=
    fun v h12' h18' h20' h21' h22' h23' => by
      rw [h6Pres v h12' h23', h5Pres v h18' h20' h21' h22']
  have hGetFg : evalPureBlock (.getField 12 0 11) e6 =
      some (Function.update e6 12 (.list (vs.stA.st1.sim.fgL.map fgPatchEntryToFVal)), { steps := 1 }) := by
    have h60 : e6 0 = gdhVMStateToFVal vs := by
      rw [h6E1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h10]
    rw [env_patch rfl h60]; rfl
  refine EvalOk.seq_pureBlock hGetFg ?_
  refine evalOk_seq_post (eval_call_fgFindMatch_gdh (oracleSem := oracleSem) hO hC cfg S b
    (dst := 17) (v1 := 20) (v2 := 21) (v3 := 18) (v4 := 23) (vSs := 10) (vL := 12) hFuelFg
    (by simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; rw [h6Pres 20 (by decide) (by decide)]; simp only [he5, he4, he2, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte])
    (by simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; rw [h6Pres 21 (by decide) (by decide)]; simp only [he5, he4, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte])
    (by simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; rw [h6Pres 18 (by decide) (by decide)]; simp only [he5, Function.update_apply, ↓reduceIte])
    (by simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h623])
    (by simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; rw [h6E1 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h110])
    (by simp only [Function.update_apply, ↓reduceIte])) ?_
  intro hit? e7 cFM ⟨he7, hHitMem, hcFM⟩
  dsimp only [acceptAfterPatchStmt]
  have h7E6 : ∀ v, v ≠ 12 → v ≠ 17 → e7 v = e6 v := fun v h12' h17' => by
    simp only [he7, Function.update_apply, h12', h17', ↓reduceIte]
  have hTag : evalPurePrefix 3
      (.seq (.getTag 9 17) (.seq (.constNat 6 1) (.seq (.natOp 9 .eq 9 6)
        (.seq (.ifTrue 9 (.getPay 17 17) (seqList [
          .call 17 (cryptoBaseId + idSampleDRKey96) [], .mkTuple 20 [20, 21, 18, 23, 10, 17],
          .mkCons 12 20 12, .setField 0 0 11 12, .getField 12 0 12, .mkCons 12 20 12,
          .setField 0 0 12 12])) acceptFinishTailStmt)))) e7 {} =
      some (.seq (.ifTrue 9 (.getPay 17 17) (seqList [
          .call 17 (cryptoBaseId + idSampleDRKey96) [], .mkTuple 20 [20, 21, 18, 23, 10, 17],
          .mkCons 12 20 12, .setField 0 0 11 12, .getField 12 0 12, .mkCons 12 20 12,
          .setField 0 0 12 12])) acceptFinishTailStmt,
        Function.update (Function.update (Function.update e7 9 (.nat (if hit?.isSome then 1 else 0)))
          6 (.nat 1)) 9 (.bool hit?.isSome),
        { steps := 3, heap := 6 }) := by
    have h717 : e7 17 = optToFVal drKeyToFVal hit? := by simp only [he7, Function.update_apply, ↓reduceIte]
    cases hit? <;>
      (simp only [evalPurePrefix, evalPureBlock, evalPureAtom, h717, optToFVal, Option.isSome,
        Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, FBinOp.eval, HAdd.hAdd, Add.add,
        FCost.add]; rfl)
  refine EvalOk.peel_prefix hTag ?_
  let e7' := Function.update (Function.update (Function.update e7 9 (.nat (if hit?.isSome then 1 else 0)))
    6 (.nat 1)) 9 (.bool hit?.isSome)
  have h7'E7 : ∀ v, v ≠ 6 → v ≠ 9 → e7' v = e7 v := fun v h6' h9' => by
    simp only [e7', Function.update_apply, h6', h9', ↓reduceIte]
  refine evalOk_seq_post (eval_acceptPatchStep (oracleSem := oracleSem) cfg S b vs pos1 pos2 pos3 pos4?
    ss hit? hHitMem hSt hFuel1 (env := e7')
    (by rw [h7'E7 0 (by decide) (by decide), h7E6 0 (by decide) (by decide), h6E1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h10])
    (by simp only [e7', Function.update_apply, ↓reduceIte])
    (by rw [h7'E7 10 (by decide) (by decide), h7E6 10 (by decide) (by decide), h6E1 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h110])
    (by rw [h7'E7 12 (by decide) (by decide)]; simp only [he7, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte])
    (by rw [h7'E7 17 (by decide) (by decide)]; simp only [he7, Function.update_apply, ↓reduceIte])
    (by rw [h7'E7 18 (by decide) (by decide), h7E6 18 (by decide) (by decide), h6Pres 18 (by decide) (by decide)]; simp only [he5, Function.update_apply, ↓reduceIte])
    (by rw [h7'E7 20 (by decide) (by decide), h7E6 20 (by decide) (by decide), h6Pres 20 (by decide) (by decide)]; simp only [he5, he4, he2, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte])
    (by rw [h7'E7 21 (by decide) (by decide), h7E6 21 (by decide) (by decide), h6Pres 21 (by decide) (by decide)]; simp only [he5, he4, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte])
    (by rw [h7'E7 23 (by decide) (by decide), h7E6 23 (by decide) (by decide), h623])) ?_
  intro ⟨dk, e?⟩ e8 cPt ⟨h80, h817, h8Pres, hDkR, hDkC, hDkP, hEInfo, hcPt⟩
  have h86 : e8 6 = .nat 1 := by
    rw [h8Pres 6 (by decide) (by decide) (by decide) (by decide)]
    simp only [e7', Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
  have h8E1 : ∀ v, v ≠ 0 → v ≠ 6 → v ≠ 9 → v ≠ 12 → v ≠ 17 → v ≠ 18 → v ≠ 20 → v ≠ 21 → v ≠ 22 → v ≠ 23 →
      e8 v = e1 v := fun v h0' h6' h9' h12' h17' h18' h20' h21' h22' h23' => by
    rw [h8Pres v h0' h12' h17' h20', h7'E7 v h6' h9', h7E6 v h12' h17', h6E1 v h12' h18' h20' h21' h22' h23']
  refine (eval_acceptFinishTail (oracleSem := oracleSem) hO hC cfg S b vs e? isOpk k j thirdVal
    sid kEntry bEntry oEntry? hdr senderHonest dk hSidInfo hNoSid hSt hRU
    (fun e he => ⟨(hEInfo e he).1, (hEInfo e he).2.1, (hEInfo e he).2.2.1⟩)
    ⟨hDkR, hDkC, hDkP⟩ hFuelOn4 h80
    (by rw [h8E1 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h11])
    ⟨_, by rw [h8E1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h12], rfl⟩
    (by rw [h8E1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h13])
    (by rw [h8E1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h14])
    (by rw [h8E1 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h15])
    h86
    (by rw [h8E1 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h17])
    (fun h => by rcases hOVal h with ⟨oe, hOe, hvO⟩; exact ⟨oe, hOe, by rw [h8E1 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h18, hvO]⟩)
    (by rw [h8E1 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h111])
    (by rw [h8E1 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h113])
    (by rw [h8E1 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h114])
    (by rw [h8E1 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h115])
    (by rw [h8E1 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h116])
    h817
    (by rw [h8E1 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h119])
    (by rw [h8Pres 22 (by decide) (by decide) (by decide) (by decide),
        h7'E7 22 (by decide) (by decide), h7E6 22 (by decide) (by decide), h6Pres 22 (by decide) (by decide)];
        simp only [he5, he4, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte])).conseq rfl ?_
  intro res eF cTail ⟨heF0, hStF, hRUF, hqTail, hInvTail⟩
  have hTagC : CostLe { steps := 3, heap := 6 } 0 3 0 6 := ⟨by decide, by decide, by decide, by decide⟩
  have hcPtFull : CostLe ({ steps := 3, heap := 6 } + cPt) 0 126 32 170 :=
    (hTagC.add hcPt).mono (by decide) (by decide) (by decide) (by decide)
  refine ⟨heF0, hStF, hRUF, ?_, ?_⟩
  · simp only [fcost_add_q, Nat.eq_zero_of_le_zero hcPre.1, Nat.eq_zero_of_le_zero hcPt.1,
      Nat.zero_add]
    have hFMq := Nat.le_trans hcFM.1 (Nat.mul_le_mul_left 4 hFgLe)
    have hSum := Nat.add_le_add hqP1 (Nat.add_le_add hqP2 (Nat.add_le_add hqP3
      (Nat.add_le_add hqP4 (Nat.add_le_add hFMq hqTail))))
    exact Nat.le_trans hSum (NExpr.le_of_check [mOn, mOff]
      (2 + (2 + (2 + (2 + (4 * (nv 1 + nv 0) + 8 * nv 0))))) (4 * nv 1 + 12 * nv 0 + 8) (by decide))
  · intro maxB hES hInv hKSk hKPk hBSk hBPk hBPq hOeB hHdrB hSsB hDh4B
    have hP1B' := hP1B hES hInv.maxBGe hHdrB.1 hBPk
    have hP2B' := hP2B hES hInv.maxBGe hHdrB.2.1 hKPk
    have hP3B' := hP3B hES hInv.maxBGe hHdrB.2.1 hBPk
    rcases hCP4 hES hInv.maxBGe hHdrB.2.1 hDh4B hOeB with ⟨hP4B', hCP4'⟩
    rcases hInvTail hES hInv (fun e he => (hEInfo e he).2.2.2 hP1B' hP2B' hP3B' hP4B' hSsB)
      hKPk hBPk hBPq (fun oe hI hO => (hOeB oe hI hO).2) hHdrB with ⟨hInvF, hRespF, hCTail⟩
    refine ⟨hInvF, hRespF, ?_⟩
    have hFMC : CostLe cFM (4 * (mOff + mOn)) ((mOff + mOn) * (6960 * cS + 300) + 20)
        ((mOff + mOn) * (6960 * cB + 18 * maxB)) ((mOff + mOn) * (6960 * cH + 324) + 12) := by
      have hCap : 2 * GdhEvalPatchHelpers.fgQueryCap pos1 pos2 pos3 pos4? ss ≤ 18 * maxB := by
        have h9 := fgQueryCap_le_of_bytesLe hP1B' hP2B' hP3B' hP4B' hSsB
        have h2 := Nat.mul_le_mul_left 2 h9; rw [← Nat.mul_assoc] at h2; exact h2
      exact hcFM.mono (Nat.mul_le_mul_left 4 hFgLe)
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ hFgLe) 20)
        (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left hCap _)) (Nat.mul_le_mul_right _ hFgLe))
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ hFgLe) 12)
    have hFin := acceptFinish_cost_combine hcPre (hCP1 hES hInv.maxBGe (Nat.zero_le _) hBSk hHdrB.1 hBPk)
      (⟨by decide, by decide, by decide, by decide⟩ : CostLe { steps := 2 } 0 2 0 0)
      (hCP2 hES hInv.maxBGe (Nat.zero_le _) hKSk hHdrB.2.1 hKPk)
      (hCP3 hES hInv.maxBGe (Nat.zero_le _) hBSk hHdrB.2.1 hBPk)
      hCP4' CostLe.of_step1 hFMC hcPtFull hCTail
    simpa only [FCost.add_assoc] using hFin

end AcceptFinish

end

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalAcceptFinish
