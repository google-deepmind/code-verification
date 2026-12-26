/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalInitTail -- proof-setup: allow-public-import
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalRoHelpers
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalKeyHandlers

/-! # Pure `FunVM` Evaluation of `gdhInitFinishFn` (`69`)

Proves `eval_call_fgFindMatch_gdh` (reused by `GdhEvalAcceptFinish`) and
`eval_gdhInitFinishFn` for `gdhInitFinishFn` (`69`), delegating the partner/session
tail to `GdhEvalInitTail.eval_initFinishTail`.
-/

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalInitFinish

open _root_.SignalPqxdh (Bytes DRKey HandshakeHdr KeyIndInitiatorEntry KeyIndRespEntry
  KeyIndResponse PreKeyBundleInput PrimQuery DdhQuery SigQuery PrincipalEntry
  QueryBudget SessionId Setup primSpec)
open _root_.SignalPqxdh.Security.FgGapDh (FgPatchEntry FgPoS)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FBinOp FCost FEnv FProg FStmt FVal FVar
  OracleHandler evalFStmt evalPureAtom mkCalleeEnv)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Avl (seqList)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (bytesPairToFVal drKeyToFVal
  idSampleDRKey96 optToFVal sampleDRKey96VM)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib (HandlesSigDdhOracle)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg (cryptoBaseId
  keyIndRespToFVal preKeyBundleToFVal sessionIdToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase (EvalOk bundleBytesLe
  evalPureBlock evalPurePrefix prinEntryToFVal spkEntryToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers (EmitShort
  fcost_add_bulk fcost_add_heap fcost_add_q fcost_add_steps primUnitBulk primUnitHeap primUnitStep)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPartnerRoHelpers (PartnerFields
  findPartnerSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEntryEval (respBytesLe)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhProg (GdhCfg gdhFProg gdhInitFinishFn
  idComputePos idFgFindMatch idLookupSpkSk)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalBase (GdhVMInv GdhVMState
  GdhVMStructInv SigDdhCostBounded env_patch fgEntryBytesLe fgPatchEntryToFVal fgPoSBytesLe
  fgPoSToFVal gdhFProg_get_fgFindMatch gdhVMStateToFVal nv)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalCoreHelpers (CostLe
  add_comm_assoc4 fcost_call_q lookupSpkSkSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalPatchHelpers (computePosSpec
  eval_fgFindMatchFn fgFindMatchSpec fgQueryCap fgQueryCap_le_of_bytesLe)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalKeyHandlers (len32_le_maxB)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalRoHelpers (eval_call_sampleDRKey96_gdh)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalInitTail (applyOptFgEntry
  eval_call_computePos_gdh eval_call_lookupSpkSk_gdh eval_initFinishTail gdhInitFinishSpec
  initFinishTailStmt pushInitFgEntry pushInitSessState)

public section

section InitFinish

variable {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
variable {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
variable {emitSig : (q : SigQuery) → OracleComp (unifSpec + W) Bytes}
variable {emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool}
variable {qCostPrim : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost}
variable {qCostSig : (q : SigQuery) → Bytes → Nat → Nat → FCost}
variable {qCostDdh : (q : DdhQuery) → Bool → Nat → Nat → FCost} {cS cB cH : Nat}

/-- Continuation-style `EvalOk.seq` pushing the target postcondition directly through `c1 + c2`. -/
theorem evalOk_seq_post {p : FProg} {fuel : Nat} {s1 s2 : FStmt} {env : FEnv}
    {α β : Type} {comp1 : OracleComp (unifSpec + W) α} {post1 : α → FEnv → FCost → Prop}
    {comp2 : α → OracleComp (unifSpec + W) β} {post : β → FEnv → FCost → Prop}
    (h1 : EvalOk oracleSem p fuel s1 env comp1 post1)
    (h2 : ∀ a e1 c1, post1 a e1 c1 →
      EvalOk oracleSem p fuel s2 e1 (comp2 a) (fun b e2 c2 => post b e2 (c1 + c2))) :
    EvalOk oracleSem p fuel (.seq s1 s2) env (comp1 >>= comp2) post :=
  (h1.seq h2).conseq rfl (fun _ _ _ ⟨_, _, _, _, _, hb, hc⟩ => hc ▸ hb)

/-- Call wrapper for `fgFindMatchFn` (`59`) over an arbitrary patch list `L`. -/
theorem eval_call_fgFindMatch_gdh
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {dst v1 v2 v3 v4 vSs vL : FVar}
    {pos1 pos2 pos3 : FgPoS} {pos4? : Option FgPoS} {ss : Bytes}
    {L : List FgPatchEntry} {env : FEnv} {fuel : Nat}
    (hFuel : L.length + 4 ≤ fuel)
    (h1 : env v1 = fgPoSToFVal pos1) (h2 : env v2 = fgPoSToFVal pos2)
    (h3 : env v3 = fgPoSToFVal pos3) (h4 : env v4 = optToFVal fgPoSToFVal pos4?)
    (hSs : env vSs = .bytes ss) (hL : env vL = .list (L.map fgPatchEntryToFVal)) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel
      (.call dst idFgFindMatch [v1, v2, v3, v4, vSs, vL]) env
      (fgFindMatchSpec emitDdh pos1 pos2 pos3 pos4? ss L)
      (fun res e' c =>
        e' = Function.update env dst (optToFVal drKeyToFVal res) ∧
        (∀ dk, res = some dk → ∃ e ∈ L, e.dk = dk) ∧
        CostLe c (4 * L.length)
          (L.length * (6960 * cS + 300) + 20)
          (L.length * (6960 * cB + 2 * fgQueryCap pos1 pos2 pos3 pos4? ss))
          (L.length * (6960 * cH + 324) + 12)) := by
  obtain ⟨f0, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (by decide : 1 ≤ 4)
    (Nat.le_trans (Nat.le_add_left 4 _) hFuel))
  have hfL : L.length + 3 ≤ f0 := Nat.le_of_succ_le_succ hFuel
  refine EvalOk.call (gdhFProg_get_fgFindMatch cfg S b) rfl ?_
  have hArgs : [v1, v2, v3, v4, vSs, vL].map env =
      [fgPoSToFVal pos1, fgPoSToFVal pos2, fgPoSToFVal pos3, optToFVal fgPoSToFVal pos4?,
       .bytes ss, .list (L.map fgPatchEntryToFVal)] := by
    simp only [List.map_cons, List.map_nil, h1, h2, h3, h4, hSs, hL]
  rw [hArgs]
  refine (eval_fgFindMatchFn (oracleSem := oracleSem) hO hC cfg S b pos1 pos2 pos3 pos4? ss L
    hfL).conseq rfl ?_
  intro res e0 c0 ⟨he0, hMem, hCost⟩
  refine ⟨by rw [he0], hMem, ?_⟩
  exact hCost.add_call.mono (Nat.le_refl _)
    (by simp only [List.length_cons, List.length_nil, Nat.add_assoc]; exact Nat.le_refl _)
    (Nat.le_refl _) (Nat.le_refl _)

private def initFinishPos4Stmt : FStmt :=
  .ifTrue 9
    (seqList [.getPay 23 15, .getField 23 23 1,
      .call 23 idComputePos [6, 20, 7, 23], .mkTag 23 1 23])
    (seqList [.constUnit 23, .mkTag 23 0 23])

private def initFinishPatchStmt : FStmt :=
  .ifTrue 9 (.getPay 6 6) (seqList [
    .call 6 (cryptoBaseId + idSampleDRKey96) [], .mkTuple 20 [19, 21, 22, 23, 8, 6],
    .mkCons 12 20 12, .setField 0 0 11 12, .getField 12 0 12, .mkCons 12 20 12, .setField 0 0 12 12])

private def initFinishAfterPre : FStmt :=
  .seq (.call 18 idLookupSpkSk [18, 19, 14])
    (.seq (.call 19 idComputePos [9, 18, 10, 14])
      (.seq (.constBytesLit 20 [])
        (.seq (.call 21 idComputePos [6, 20, 7, 11])
          (.seq (.call 22 idComputePos [6, 20, 7, 14])
            (.seq (.getTag 23 15)
              (.seq (.constNat 18 1)
                (.seq (.natOp 9 .eq 23 18)
                  (.seq initFinishPos4Stmt
                    (.seq (.getField 12 0 11)
                      (.seq (.call 6 idFgFindMatch [19, 21, 22, 23, 8, 12])
                        (.seq (.getTag 9 6)
                          (.seq (.natOp 9 .eq 9 18)
                            (.seq initFinishPatchStmt initFinishTailStmt)))))))))))))

private theorem eval_initFinish_prefix {S : Setup} (vs : GdhVMState S) (hasOpk : Bool)
    (sid : SessionId S) (u : Nat) (pe : PrincipalEntry) (bundle : PreKeyBundleInput)
    (ekASk ekAPk ss kemCt : Bytes) (isHonest fresh : Bool) :
    ∃ e1, evalPurePrefix 22 gdhInitFinishFn.body
      (mkCalleeEnv [gdhVMStateToFVal vs, .bool hasOpk,
        .tuple [sessionIdToFVal sid, prinEntryToFVal u pe, preKeyBundleToFVal bundle,
          .bytes ekASk, .bytes ekAPk, .bytes ss, .bytes kemCt, .bool isHonest, .bool fresh]]) {} =
      some (initFinishAfterPre, e1, { steps := 22 }) ∧
      e1 0 = gdhVMStateToFVal vs ∧ e1 1 = .bool hasOpk ∧
      e1 2 = .tuple [sessionIdToFVal sid, prinEntryToFVal u pe, preKeyBundleToFVal bundle,
        .bytes ekASk, .bytes ekAPk, .bytes ss, .bytes kemCt, .bool isHonest, .bool fresh] ∧
      e1 3 = sessionIdToFVal sid ∧ e1 6 = .bytes ekASk ∧ e1 7 = .bytes ekAPk ∧
      e1 8 = .bytes ss ∧ e1 9 = .bytes pe.secIKA0 ∧ e1 10 = .bytes pe.ikAPk ∧
      e1 11 = .bytes bundle.ikB ∧ e1 13 = .nat bundle.spkId.toNat ∧ e1 14 = .bytes bundle.spkB ∧
      e1 15 = optToFVal (fun p => .tuple [.nat p.1.toNat, .bytes p.2]) bundle.opkB? ∧
      e1 16 = .nat bundle.pqspkId.toNat ∧ e1 17 = .bytes bundle.pqspkB ∧
      e1 18 = .list (vs.stA.st1.sim.base.spkBundles.map fun e => spkEntryToFVal e.1 e.2) ∧
      e1 19 = .list (vs.stA.st1.sim.advKeyPows.map bytesPairToFVal) :=
  ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem eval_initFinish_pos4
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {ekASk ekAPk : Bytes} (opkB? : Option (UInt32 × Bytes))
    {env : FEnv} {fuel : Nat} (hFuel : 2 ≤ fuel)
    (h6 : env 6 = .bytes ekASk) (h7 : env 7 = .bytes ekAPk)
    (h9 : env 9 = .bool opkB?.isSome)
    (h15 : env 15 = optToFVal (fun p => .tuple [.nat p.1.toNat, .bytes p.2]) opkB?)
    (h20 : env 20 = .bytes []) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel initFinishPos4Stmt env
      (match opkB? with
        | some (_, opkPk) => do let p4 ← computePosSpec emitPrim ekASk [] ekAPk opkPk; pure (some p4)
        | none => pure none)
      (fun pos4? e' c =>
        e' = Function.update env 23 (optToFVal fgPoSToFVal pos4?) ∧
        c.q ≤ 2 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
          ekAPk.length ≤ maxB → (∀ id pk, opkB? = some (id, pk) → pk.length ≤ maxB) →
          ∀ p, pos4? = some p → fgPoSBytesLe maxB p) ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
          ekASk.length ≤ maxB → ekAPk.length ≤ maxB →
          (∀ id pk, opkB? = some (id, pk) → pk.length ≤ maxB) →
          CostLe c 2 (2 * primUnitStep (cS + 2) maxB + 40) (2 * primUnitBulk cB maxB)
            (2 * primUnitHeap (cH + 3) maxB + 40))) := by
  cases opkB? with
  | none =>
    simp only [Option.isSome_none] at h9
    refine EvalOk.ifTrue_false h9 ?_
    refine EvalOk.of_evalPureBlock (c := { steps := 2, heap := 4 }) rfl ?_
    refine ⟨by funext v; simp only [Function.update_apply, optToFVal]; split <;> rfl,
      by decide, (fun _ _ _ _ p hp => nomatch hp), fun _ _ _ _ _ =>
        ⟨by decide, Nat.le_trans (by decide) (Nat.le_add_left _ _), Nat.zero_le _,
         Nat.le_trans (by decide) (Nat.le_add_left _ _)⟩⟩
  | some p =>
    rcases p with ⟨opkId, opkPk⟩
    simp only [Option.isSome_some] at h9
    refine EvalOk.ifTrue_true h9 ?_
    have hPre : evalPurePrefix 2
        (seqList [.getPay 23 15, .getField 23 23 1,
          .call 23 idComputePos [6, 20, 7, 23], .mkTag 23 1 23]) env {} =
        some (.seq (.call 23 idComputePos [6, 20, 7, 23]) (.mkTag 23 1 23),
          Function.update (Function.update env 23 (.tuple [.nat opkId.toNat, .bytes opkPk]))
            23 (.bytes opkPk), { steps := 2 }) := by
      simp only [seqList, evalPurePrefix, evalPureBlock, evalPureAtom, h15, optToFVal,
        Function.update_apply, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
        HAdd.hAdd, Add.add, FCost.add]; rfl
    refine EvalOk.peel_prefix hPre ?_
    refine evalOk_seq_post (eval_call_computePos_gdh (oracleSem := oracleSem) hO hC cfg S b hFuel
      (by simp [h6]) (by simp [h20]) (by simp [h7]) (by simp))
      fun pos4 e1 c1 ⟨he1, hq1, hB1, hC1⟩ => ?_
    subst he1
    refine EvalOk.of_evalPureBlock (a := some pos4) (c := { steps := 1, heap := 3 }) rfl ?_
    refine ⟨by funext v; simp only [Function.update_apply, optToFVal]; split <;> rfl,
      by simpa only [fcost_add_q, Nat.zero_add, Nat.add_zero] using hq1,
      fun hES hB hEkP hOpk p hp => by cases hp; exact hB1 hES hB hEkP (hOpk opkId opkPk rfl),
      fun {maxB} hES hB hEkS hEkP hOpk =>
        (CostLe.of_step1.add ((CostLe.of_stepk 2).add
          ((hC1 hES hB hEkS (Nat.zero_le _) hEkP (hOpk opkId opkPk rfl)).add (CostLe.of_sh 1 3)))).poly_mono
          [primUnitStep (cS + 2) maxB, primUnitBulk cB maxB, primUnitHeap (cH + 3) maxB]
          (q1 := 0 + (0 + (2 + 0))) (q2 := 2)
          (s1 := 1 + (2 + (2 * nv 0 + 32 + 1))) (s2 := 2 * nv 0 + 40)
          (b1 := 0 + (0 + (2 * nv 1 + 0))) (b2 := 2 * nv 1)
          (h1 := 0 + (0 + (2 * nv 2 + 32 + 3))) (h2 := 2 * nv 2 + 40)⟩

private theorem eval_initFinish_patch {S : Setup} (cfg : GdhCfg) (b : QueryBudget)
    (vs : GdhVMState S) (pos1 pos2 pos3 : FgPoS) (pos4? : Option FgPoS) (ss : Bytes)
    (match? : Option DRKey) {env : FEnv} {fuel : Nat} (hFuel : 1 ≤ fuel)
    (h0 : env 0 = gdhVMStateToFVal vs)
    (h6 : env 6 = optToFVal drKeyToFVal match?)
    (h8 : env 8 = .bytes ss) (h9 : env 9 = .bool match?.isSome)
    (h12 : env 12 = .list (vs.stA.st1.sim.fgL.map fgPatchEntryToFVal))
    (h19 : env 19 = fgPoSToFVal pos1) (h21 : env 21 = fgPoSToFVal pos2)
    (h22 : env 22 = fgPoSToFVal pos3) (h23 : env 23 = optToFVal fgPoSToFVal pos4?) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel initFinishPatchStmt env
      (match match? with
        | some dk => pure (dk, (none : Option FgPatchEntry))
        | none => do
            let dk ← sampleDRKey96VM (W := W)
            pure (dk, some { pos1, pos2, pos3, pos4?, ss, dk }))
      (fun res e' c =>
        e' 0 = gdhVMStateToFVal (applyOptFgEntry vs res.2) ∧
        e' 6 = drKeyToFVal res.1 ∧
        (∀ v, v ≠ 0 → v ≠ 6 → v ≠ 12 → v ≠ 20 → e' v = env v) ∧
        (res.2 = none → match? = some res.1) ∧
        (∀ e, res.2 = some e →
          e.dk = res.1 ∧ e.pos1 = pos1 ∧ e.pos2 = pos2 ∧ e.pos3 = pos3 ∧
          e.pos4? = pos4? ∧ e.ss = ss ∧
          res.1.rootKey.length = 32 ∧ res.1.chainKey.length = 32 ∧ res.1.pqrKey.length = 32) ∧
        CostLe c 0 120 32 180) := by
  cases match? with
  | some dk =>
    simp only [Option.isSome_some] at h9
    refine EvalOk.ifTrue_true h9 ?_
    rw [env_patch (env_patch rfl h0) h6]
    refine EvalOk.of_evalPureBlock (c := { steps := 1 }) rfl ?_
    exact ⟨rfl, rfl, fun v _ hv6 _ _ => by simp only [Function.update_apply, hv6, ↓reduceIte],
      fun _ => rfl, (fun _ h => nomatch h), by decide, by decide, by decide, by decide⟩
  | none =>
    simp only [Option.isSome_none] at h9
    refine EvalOk.ifTrue_false h9 ?_
    dsimp only [seqList]
    refine evalOk_seq_post (eval_call_sampleDRKey96_gdh (oracleSem := oracleSem) cfg S b hFuel)
      fun dk e1 c1 ⟨he1, hdk1, hdk2, hdk3, hc1⟩ => ?_
    subst he1
    rw [env_patch (env_patch (env_patch (env_patch (env_patch (env_patch (env_patch rfl
      h0) h8) h12) h19) h21) h22) h23]
    refine EvalOk.of_evalPureBlock (c := { steps := 12, bulk := 32, heap := 50 }) rfl ?_
    exact ⟨rfl, rfl, fun v hv0 hv6 hv12 hv20 => by simp only [Function.update_apply, hv0, hv6, hv12, hv20, ↓reduceIte],
      (fun h => nomatch h), fun e he => by cases he; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hdk1, hdk2, hdk3⟩,
      (CostLe.of_step1.add (hc1.add (CostLe.of_step (s := 12) (b := 32) (h := 50)))).mono
        (by decide) (by decide) (by decide) (by decide)⟩

/-- Exact evaluation theorem for `gdhInitFinishFn` (`69`). -/
theorem eval_gdhInitFinishFn
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {mOn mOff fuel : Nat} (vs : GdhVMState S) (hasOpk : Bool)
    (sid : SessionId S) (u : Nat) (pe : PrincipalEntry) (bundle : PreKeyBundleInput)
    (ekASk ekAPk ss kemCt : Bytes) (isHonest fresh : Bool)
    (hSidSend : match sid with | .sendOPK _ _ | .sendNoOPK _ _ => True | _ => False)
    (hNoSid : vs.stA.st1.sim.base.sessions.find? (fun e => e.sid == sid) = none)
    (hSt : GdhVMStructInv S mOn mOff vs)
    (hFuel : mOff + mOn + 4 ≤ fuel) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel gdhInitFinishFn.body
      (mkCalleeEnv [gdhVMStateToFVal vs, .bool hasOpk,
        .tuple [sessionIdToFVal sid, prinEntryToFVal u pe, preKeyBundleToFVal bundle,
          .bytes ekASk, .bytes ekAPk, .bytes ss, .bytes kemCt, .bool isHonest, .bool fresh]])
      (gdhInitFinishSpec emitPrim emitDdh vs hasOpk sid pe bundle ekASk ekAPk ss kemCt isHonest fresh)
      (fun res e' c =>
        e' 0 = .tuple [gdhVMStateToFVal res.2, keyIndRespToFVal res.1] ∧
        GdhVMStructInv S (mOn + 1) mOff res.2 ∧
        c.q ≤ 4 * mOff + 13 * mOn + 9 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → GdhVMInv S mOn mOff maxB vs →
          bundleBytesLe maxB bundle → pe.secIKA0.length ≤ maxB → pe.ikAPk.length ≤ maxB →
          ekASk.length ≤ maxB → ekAPk.length ≤ maxB → ss.length ≤ maxB → kemCt.length ≤ maxB →
          GdhVMInv S (mOn + 1) mOff maxB res.2 ∧ respBytesLe maxB res.1 ∧
          CostLe c (4 * mOff + 13 * mOn + 9)
            ((9 * mOn + 9) * primUnitStep (cS + 2) maxB + (mOff + mOn) * (6960 * cS + 300) +
              122 * mOn + 620)
            ((9 * mOn + 9) * primUnitBulk cB maxB + (mOff + mOn) * (6960 * cB + 18 * maxB) +
              9 * mOn * maxB + maxB + 96)
            ((9 * mOn + 9) * primUnitHeap (cH + 3) maxB + (mOff + mOn) * (6960 * cH + 324) +
              118 * mOn + 720))) := by
  have hFuelOn4 : mOn + 4 ≤ fuel :=
    Nat.le_trans (Nat.add_le_add_right (Nat.le_add_left mOn mOff) 4) hFuel
  have hFuelOn3 : mOn + 3 ≤ fuel :=
    Nat.le_trans (Nat.add_le_add_left (by decide) mOn) hFuelOn4
  have hFuel2 : 2 ≤ fuel :=
    Nat.le_trans (by decide : 2 ≤ 4) (Nat.le_trans (Nat.le_add_left 4 mOn) hFuelOn4)
  have hFuel1 : 1 ≤ fuel := Nat.le_trans (by decide) hFuel2
  have hFgLe : vs.stA.st1.sim.fgL.length ≤ mOff + mOn :=
    Nat.le_trans hSt.fgLLen (Nat.add_le_add_left (Nat.le_trans hSt.fgSessLen hSt.sessSumLen) mOff)
  have hFuelFg : vs.stA.st1.sim.fgL.length + 4 ≤ fuel :=
    Nat.le_trans (Nat.add_le_add_right hFgLe 4) hFuel
  rcases eval_initFinish_prefix vs hasOpk sid u pe bundle ekASk ekAPk ss kemCt isHonest fresh with
    ⟨e1, hPre, h10, h11, h12, h13, h16, h17, h18, h19, h110, h111, h113, h114, h115, h116, h117,
     h118, h119⟩
  refine EvalOk.peel_prefix hPre ?_
  dsimp only [initFinishAfterPre]
  have hSpecEq :
      gdhInitFinishSpec emitPrim emitDdh vs hasOpk sid pe bundle ekASk ekAPk ss kemCt isHonest fresh =
      (lookupSpkSkSpec emitPrim vs.stA.st1.sim.base.spkBundles vs.stA.st1.sim.advKeyPows bundle.spkB >>=
       fun spkSk => computePosSpec emitPrim pe.secIKA0 spkSk pe.ikAPk bundle.spkB >>=
       fun pos1 => computePosSpec emitPrim ekASk [] ekAPk bundle.ikB >>=
       fun pos2 => computePosSpec emitPrim ekASk [] ekAPk bundle.spkB >>=
       fun pos3 => (match bundle.opkB? with
         | some (_, opkPk) => do let p4 ← computePosSpec emitPrim ekASk [] ekAPk opkPk; pure (some p4)
         | none => pure none) >>=
       fun pos4? => fgFindMatchSpec emitDdh pos1 pos2 pos3 pos4? ss vs.stA.st1.sim.fgL >>=
       fun match? => (match match? with
         | some dk => pure (dk, (none : Option FgPatchEntry))
         | none => do
             let dk ← sampleDRKey96VM (W := W)
             pure (dk, some { pos1, pos2, pos3, pos4?, ss, dk })) >>=
       fun patRes =>
         let vs1 : GdhVMState S := applyOptFgEntry vs patRes.2
         let hdr : HandshakeHdr := {
           ikAPk := pe.ikAPk, ekAPk := ekAPk, spkId := bundle.spkId,
           opkId? := bundle.opkB?.map Prod.fst, pqspkId := bundle.pqspkId, kemCt := kemCt
         }
         let sess0 : KeyIndInitiatorEntry S := {
           sid := sid, honestPeer := none, peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB,
           peerOpkPk? := bundle.opkB?.map Prod.snd, peerPqspkPk := bundle.pqspkB,
           spkHonest := false, opkHonest := false, pqspkHonest := false,
           ekASk := ekASk, fresh := fresh, drKeyReal := patRes.1, drKeyRand := patRes.1,
           hdr := hdr, tested := false, revealed := false
         }
         do
           let drKeyRand ← match ← findPartnerSpec emitPrim PartnerFields.ofResp
               vs.stA.st1.sim.base.respSessions (PartnerFields.ofInit sess0) with
             | some r => pure r.drKeyRand
             | none => sampleDRKey96VM (W := W)
           let vs2 := pushInitSessState vs1 hasOpk { sess0 with drKeyRand := drKeyRand }
           if isHonest then pure (.hdrResp hdr, vs2) else pure (.initUnfreshResp patRes.1 hdr, vs2)) := by
    dsimp only [gdhInitFinishSpec]
    congr 1; funext spkSk; congr 1; funext pos1; congr 1; funext pos2
    congr 1; funext pos3
    cases bundle.opkB? with
    | none =>
      dsimp only; simp only [pure_bind]
      congr 1; funext match?
      cases match? with
      | some dk => dsimp only; simp only [pure_bind, applyOptFgEntry]; congr 1
      | none => dsimp only; simp only [pure_bind, bind_assoc, applyOptFgEntry]; congr 1
    | some p =>
      dsimp only; simp only [bind_assoc, pure_bind]
      congr 1; funext p4
      congr 1; funext match?
      cases match? with
      | some dk => dsimp only; simp only [pure_bind, applyOptFgEntry]; congr 1
      | none => dsimp only; simp only [pure_bind, bind_assoc, applyOptFgEntry]; congr 1
  rw [hSpecEq]
  -- 1. lookupSpkSk
  refine evalOk_seq_post (eval_call_lookupSpkSk_gdh (oracleSem := oracleSem) hO hC cfg S b
    hSt.spkLen hSt.advPowsLen hFuelOn3 h118 h119 h114) ?_
  intro spkSk e2 cLk ⟨he2, hSpkMem, hqLk, hCLk⟩
  -- 2. pos1 = computePos(secIKA0, spkSk, ikAPk, spkB)
  refine evalOk_seq_post (eval_call_computePos_gdh (oracleSem := oracleSem) hO hC cfg S b hFuel2
    (by simp [he2, h19]) (by simp [he2]) (by simp [he2, h110]) (by simp [he2, h114])) ?_
  intro pos1 e3 cP1 ⟨he3, hqP1, hBP1, hCP1⟩
  -- 3. constBytesLit 20 [] ; pos2 = computePos(ekASk, [], ekAPk, ikB)
  refine EvalOk.peel_prefix (n := 1) (cPre := { steps := 1, heap := 2 }) rfl ?_
  refine evalOk_seq_post (eval_call_computePos_gdh (oracleSem := oracleSem) hO hC cfg S b hFuel2
    (by simp [he3, he2, h16]) (by simp) (by simp [he3, he2, h17]) (by simp [he3, he2, h111])) ?_
  intro pos2 e4 cP2 ⟨he4, hqP2, hBP2, hCP2⟩
  -- 4. pos3 = computePos(ekASk, [], ekAPk, spkB)
  refine evalOk_seq_post (eval_call_computePos_gdh (oracleSem := oracleSem) hO hC cfg S b hFuel2
    (by simp [he4, he3, he2, h16]) (by simp [he4]) (by simp [he4, he3, he2, h17])
    (by simp [he4, he3, he2, h114])) ?_
  intro pos3 e5 cP3 ⟨he5, hqP3, hBP3, hCP3⟩
  -- 5. tag check + pos4?
  have h515 : e5 15 = optToFVal (fun p => .tuple [.nat p.1.toNat, .bytes p.2]) bundle.opkB? := by
    simp [he5, he4, he3, he2, h115]
  have hTagOpk : evalPurePrefix 3
      (.seq (.getTag 23 15) (.seq (.constNat 18 1) (.seq (.natOp 9 .eq 23 18)
        (.seq initFinishPos4Stmt
          (.seq (.getField 12 0 11)
            (.seq (.call 6 idFgFindMatch [19, 21, 22, 23, 8, 12])
              (.seq (.getTag 9 6)
                (.seq (.natOp 9 .eq 9 18)
                  (.seq initFinishPatchStmt initFinishTailStmt))))))))) e5 {} =
      some (.seq initFinishPos4Stmt
          (.seq (.getField 12 0 11)
            (.seq (.call 6 idFgFindMatch [19, 21, 22, 23, 8, 12])
              (.seq (.getTag 9 6)
                (.seq (.natOp 9 .eq 9 18)
                  (.seq initFinishPatchStmt initFinishTailStmt))))),
        Function.update (Function.update (Function.update e5 23
          (.nat (if bundle.opkB?.isSome then 1 else 0))) 18 (.nat 1))
          9 (.bool bundle.opkB?.isSome), { steps := 3, heap := 6 }) := by
    cases hOpkEq : bundle.opkB? <;> (rw [hOpkEq] at h515; simp only [evalPurePrefix, evalPureBlock,
      evalPureAtom, h515, optToFVal, Option.isSome_none, Option.isSome_some, Function.update_apply,
      Nat.reduceEqDiff, ↓reduceIte, FBinOp.eval, HAdd.hAdd, Add.add, FCost.add]; rfl)
  refine EvalOk.peel_prefix hTagOpk ?_
  refine evalOk_seq_post (eval_initFinish_pos4 (oracleSem := oracleSem) hO hC cfg S b bundle.opkB?
    hFuel2 (by simp [he5, he4, he3, he2, h16]) (by simp [he5, he4, he3, he2, h17]) (by simp)
    (by simp [he5, he4, he3, he2, h115]) (by simp [he5, he4])) ?_
  intro pos4? e6 cP4 ⟨he6, hqP4, hBP4, hCP4⟩
  -- 6. getField 12 0 11 + fgFindMatch
  have h60 : e6 0 = gdhVMStateToFVal vs := by simp [he6, he5, he4, he3, he2, h10]
  have hGetFg : evalPureBlock (.getField 12 0 11) e6 =
      some (Function.update e6 12 (.list (vs.stA.st1.sim.fgL.map fgPatchEntryToFVal)),
        { steps := 1 }) := by
    rw [env_patch rfl h60]; rfl
  refine EvalOk.seq_pureBlock hGetFg ?_
  refine evalOk_seq_post (eval_call_fgFindMatch_gdh (oracleSem := oracleSem) hO hC cfg S b hFuelFg
    (by simp [he6, he5, he4, he3]) (by simp [he6, he5, he4]) (by simp [he6, he5])
    (by simp [he6]) (by simp [he6, he5, he4, he3, he2, h18]) (by simp)) ?_
  intro match? e7 cFg ⟨he7, hMemFg, hCFg⟩
  -- 7. tag check + patch hit/miss
  have h76 : e7 6 = optToFVal drKeyToFVal match? := by simp [he7]
  have h718 : e7 18 = .nat 1 := by simp [he7, he6]
  have hTagMatch : evalPurePrefix 2
      (.seq (.getTag 9 6) (.seq (.natOp 9 .eq 9 18)
        (.seq initFinishPatchStmt initFinishTailStmt))) e7 {} =
      some (.seq initFinishPatchStmt initFinishTailStmt,
        Function.update (Function.update e7 9 (.nat (if match?.isSome then 1 else 0)))
          9 (.bool match?.isSome), { steps := 2, heap := 4 }) := by
    cases hMatchEq : match? <;> (rw [hMatchEq] at h76; simp only [evalPurePrefix, evalPureBlock,
      evalPureAtom, h76, h718, optToFVal, Option.isSome_none, Option.isSome_some,
      Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, FBinOp.eval, HAdd.hAdd, Add.add, FCost.add]; rfl)
  refine EvalOk.peel_prefix hTagMatch ?_
  refine evalOk_seq_post (eval_initFinish_patch (oracleSem := oracleSem) cfg b vs pos1 pos2 pos3
    pos4? ss match? hFuel1
    (by simp [he7, he6, he5, he4, he3, he2, h10]) (by simp [he7])
    (by simp [he7, he6, he5, he4, he3, he2, h18]) (by simp) (by simp [he7])
    (by simp [he7, he6, he5, he4, he3]) (by simp [he7, he6, he5, he4])
    (by simp [he7, he6, he5]) (by simp [he7, he6])) ?_
  intro patRes e8 cPat ⟨h80, h86, h8Pres, h8None, h8E, hCPat⟩
  -- 8. tail
  refine (eval_initFinishTail (oracleSem := oracleSem) hO hC cfg S b vs patRes.2 hasOpk sid u pe
    bundle ekASk ekAPk ss kemCt isHonest fresh patRes.1 hSidSend hNoSid hSt
    (fun e he => by
      rcases h8E e he with ⟨heDk, _, _, _, _, _, h1, h2, h3⟩
      rw [heDk]; exact ⟨h1, h2, h3⟩)
    hFuelOn4 h80
    (by rw [h8Pres 1 (by decide) (by decide) (by decide) (by decide)]
        simp [he7, he6, he5, he4, he3, he2, h11])
    (by rw [h8Pres 2 (by decide) (by decide) (by decide) (by decide)]
        simp [he7, he6, he5, he4, he3, he2, h12])
    (by rw [h8Pres 3 (by decide) (by decide) (by decide) (by decide)]
        simp [he7, he6, he5, he4, he3, he2, h13])
    h86
    (by rw [h8Pres 7 (by decide) (by decide) (by decide) (by decide)]
        simp [he7, he6, he5, he4, he3, he2, h17])
    (by rw [h8Pres 10 (by decide) (by decide) (by decide) (by decide)]
        simp [he7, he6, he5, he4, he3, he2, h110])
    (by rw [h8Pres 11 (by decide) (by decide) (by decide) (by decide)]
        simp [he7, he6, he5, he4, he3, he2, h111])
    (by rw [h8Pres 13 (by decide) (by decide) (by decide) (by decide)]
        simp [he7, he6, he5, he4, he3, he2, h113])
    (by rw [h8Pres 14 (by decide) (by decide) (by decide) (by decide)]
        simp [he7, he6, he5, he4, he3, he2, h114])
    (by rw [h8Pres 15 (by decide) (by decide) (by decide) (by decide)]
        simp [he7, he6, he5, he4, he3, he2, h115])
    (by rw [h8Pres 16 (by decide) (by decide) (by decide) (by decide)]
        simp [he7, he6, he5, he4, he3, he2, h116])
    (by rw [h8Pres 17 (by decide) (by decide) (by decide) (by decide)]
        simp [he7, he6, he5, he4, he3, he2, h117])
    (by rw [h8Pres 18 (by decide) (by decide) (by decide) (by decide)]
        simp [he7, he6])).conseq rfl ?_
  intro res eF cTail ⟨heF0, hStF, hqTail, hInvTail⟩
  have hqFg : cFg.q ≤ 4 * (mOff + mOn) :=
    Nat.le_trans hCFg.1 (Nat.mul_le_mul_left 4 hFgLe)
  refine ⟨heF0, hStF, ?_, ?_⟩
  · simp only [fcost_add_q, Nat.zero_add]
    exact Nat.le_trans (Nat.add_le_add hqLk (Nat.add_le_add hqP1 (Nat.add_le_add hqP2
      (Nat.add_le_add hqP3 (Nat.add_le_add hqP4 (Nat.add_le_add hqFg (Nat.add_le_add hCPat.1 hqTail)))))))
      (GdhEvalBase.NExpr.le_of_check [mOn, mOff]
        (nv 0 + 1 + (2 + (2 + (2 + (2 + (4 * (nv 1 + nv 0) + (0 + 8 * nv 0)))))))
        (4 * nv 1 + 13 * nv 0 + 9) (by decide))
  · intro maxB hES hInv hBun hPeSk hPePk hEkS hEkP hSs hCt
    rcases hBun with ⟨hIkB, hSpkB, hSpkSig, hOpkB, hPqB, hPqSig⟩
    have hSpkSkLe : spkSk.length ≤ maxB := by
      rcases hSpkMem with rfl | ⟨e, he, rfl⟩ | ⟨p, hp, rfl⟩
      · exact Nat.zero_le _
      · exact (hInv.spkBytes e he).1
      · exact (hInv.advPowsBytes p hp).1
    have hB1 := hBP1 hES hInv.maxBGe hPePk hSpkB
    have hB2 := hBP2 hES hInv.maxBGe hEkP hIkB
    have hB3 := hBP3 hES hInv.maxBGe hEkP hSpkB
    have hB4 : ∀ p, pos4? = some p → fgPoSBytesLe maxB p :=
      hBP4 hES hInv.maxBGe hEkP (fun id pk hEq => hOpkB (id, pk) hEq)
    have hEBytes : ∀ e, patRes.2 = some e → fgEntryBytesLe maxB e := fun e he => by
      rcases h8E e he with ⟨heDk, h1, h2, h3, h4, h5, hd1, hd2, hd3⟩
      cases e; simp only at heDk h1 h2 h3 h4 h5; subst heDk h1 h2 h3 h4 h5
      exact ⟨hB1, hB2, hB3, hB4, hSs, hd1, hd2, hd3⟩
    have hDkLen : patRes.1.rootKey.length ≤ maxB ∧ patRes.1.chainKey.length ≤ maxB ∧
        patRes.1.pqrKey.length ≤ maxB := by
      cases hPat2 : patRes.2 with
      | some e =>
        rcases h8E e hPat2 with ⟨_, _, _, _, _, _, hd1, hd2, hd3⟩
        exact ⟨len32_le_maxB (Nat.le_of_eq hd1) hInv.maxBGe,
          len32_le_maxB (Nat.le_of_eq hd2) hInv.maxBGe,
          len32_le_maxB (Nat.le_of_eq hd3) hInv.maxBGe⟩
      | none =>
        rcases hMemFg patRes.1 (h8None hPat2) with ⟨e, he, hEq⟩
        have hEB := hInv.fgLBytes e he
        rw [← hEq]
        exact ⟨len32_le_maxB (Nat.le_of_eq hEB.2.2.2.2.2.1) hInv.maxBGe,
          len32_le_maxB (Nat.le_of_eq hEB.2.2.2.2.2.2.1) hInv.maxBGe,
          len32_le_maxB (Nat.le_of_eq hEB.2.2.2.2.2.2.2) hInv.maxBGe⟩
    have ⟨hInvF, hRespF, hCTail⟩ := hInvTail hES hInv hEBytes
      ⟨hIkB, hSpkB, hSpkSig, hOpkB, hPqB, hPqSig⟩ hPePk hEkP hCt
      hDkLen.1 hDkLen.2.1 hDkLen.2.2
    have hCFg' : CostLe cFg (4 * (mOff + mOn)) ((mOff + mOn) * (6960 * cS + 300) + 20)
        ((mOff + mOn) * (6960 * cB + 18 * maxB)) ((mOff + mOn) * (6960 * cH + 324) + 12) :=
      hCFg.mono (Nat.mul_le_mul_left 4 hFgLe)
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ hFgLe) 20)
        (Nat.mul_le_mul hFgLe (Nat.add_le_add_left
          (Nat.le_trans (Nat.mul_le_mul_left 2 (fgQueryCap_le_of_bytesLe hB1 hB2 hB3 hB4 hSs))
            (by rw [← Nat.mul_assoc])) _))
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ hFgLe) 12)
    refine ⟨hInvF, hRespF, ?_⟩
    exact ((CostLe.of_stepk 22).add ((hCLk hES hInv.maxBGe hSpkB (fun e he => (hInv.spkBytes e he).2.1)).add
      ((hCP1 hES hInv.maxBGe hPeSk hSpkSkLe hPePk hSpkB).add ((CostLe.of_sh 1 2).add
      ((hCP2 hES hInv.maxBGe hEkS (Nat.zero_le _) hEkP hIkB).add
      ((hCP3 hES hInv.maxBGe hEkS (Nat.zero_le _) hEkP hSpkB).add ((CostLe.of_sh 3 6).add
      ((hCP4 hES hInv.maxBGe hEkS hEkP (fun id pk hEq => hOpkB (id, pk) hEq)).add
      (CostLe.of_step1.add (hCFg'.add ((CostLe.of_sh 2 4).add (hCPat.add hCTail)))))))))))).poly_mono
      [mOn, mOff, maxB, cS, cB, cH, primUnitStep (cS + 2) maxB, primUnitBulk cB maxB, primUnitHeap (cH + 3) maxB]
      (q1 := 0 + ((nv 0 + 1) + (2 + (0 + (2 + (2 + (0 + (2 + (0 + (4 * (nv 1 + nv 0) + (0 + (0 + 8 * nv 0))))))))))))
      (q2 := 4 * nv 1 + 13 * nv 0 + 9)
      (s1 := 22 + (((nv 0 + 1) * nv 6 + 27 * nv 0 + 62) + ((2 * nv 6 + 32) + (1 + ((2 * nv 6 + 32) +
        ((2 * nv 6 + 32) + (3 + ((2 * nv 6 + 40) + (1 + (((nv 1 + nv 0) * (6960 * nv 3 + 300) + 20) +
        (2 + (120 + (8 * nv 0 * nv 6 + 95 * nv 0 + 240)))))))))))))
      (s2 := (9 * nv 0 + 9) * nv 6 + (nv 1 + nv 0) * (6960 * nv 3 + 300) + 122 * nv 0 + 620)
      (b1 := 0 + (((nv 0 + 1) * nv 7 + 2 * nv 0 * nv 2 + nv 2) + (2 * nv 7 + (0 + (2 * nv 7 +
        (2 * nv 7 + (0 + (2 * nv 7 + (0 + ((nv 1 + nv 0) * (6960 * nv 4 + 18 * nv 2) +
        (0 + (32 + (8 * nv 0 * nv 7 + 7 * nv 0 * nv 2 + 64)))))))))))))
      (b2 := (9 * nv 0 + 9) * nv 7 + (nv 1 + nv 0) * (6960 * nv 4 + 18 * nv 2) + 9 * nv 0 * nv 2 + nv 2 + 96)
      (h1 := 0 + (((nv 0 + 1) * nv 8 + 23 * nv 0 + 48) + ((2 * nv 8 + 32) + (2 + ((2 * nv 8 + 32) +
        ((2 * nv 8 + 32) + (6 + ((2 * nv 8 + 40) + (0 + (((nv 1 + nv 0) * (6960 * nv 5 + 324) + 12) +
        (4 + (180 + (8 * nv 0 * nv 8 + 95 * nv 0 + 320)))))))))))))
      (h2 := (9 * nv 0 + 9) * nv 8 + (nv 1 + nv 0) * (6960 * nv 5 + 324) + 118 * nv 0 + 720)

end InitFinish

end

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalInitFinish
