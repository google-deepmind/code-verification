/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalCoreHelpers
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalHandshakeHelpers
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalInitFinish
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalPatchHelpers
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalRoHelpers
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPureHelpers
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalAcceptCrypto -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalAcceptTail -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers -- proof-setup: allow-public-import

/-!
# FunVM KeyInd `Gdh` Accept Pre-Lookup & Helper Lemmas (`gdhHandleAcceptFn`, fn `72`)

Proves the pure header-check prefix (`eval_acceptHdr_pre13`, `eval_ifTrue_and_pure`,
`eval_acceptOpkIdCheck`), adversarial sender KOSK branch (`eval_acceptAdvPowBranch`), and
conditional OPK lookup/consumed check (`eval_acceptOpkCheck`) used by `GdhEvalAcceptHandshake`.
-/

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalAcceptPre

open _root_.SignalPqxdh (Bytes DdhQuery HandshakeHdr OpkEntry PrimQuery QueryBudget Setup
  SigQuery primSpec)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FBinOp FCost FEnv FProg FStmt FVal
  OracleHandler evalFStmt evalPureAtom mkCalleeEnv)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Avl (seqList)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (bytesPairToFVal idPrimPow8 optToFVal
  primAnsToFVal primQueryArgs)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib (HandlesSigDdhOracle)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg (cryptoBaseId handshakeHdrToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase (EvalOk evalFStmt_of_evalPureAtom
  evalFStmt_of_evalPureBlock evalPureBlock evalPurePrefix opkEntryToFVal shortAns_pow8_len)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPureHelpers (evalFStmt_ifTrue_pure_false
  evalFStmt_ifTrue_pure_true evalFStmt_seq_pure)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers (EmitShort fcost_add_q
  primCap_pow8_le primUnitBulk primUnitHeap primUnitStep)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhProg (GdhCfg gdhFProg gdhHandleAcceptFn
  idFindSkByPow idGdhFindHonestPrin idGdhFindOpkByKey idGdhFindPrinById idGdhFindSpkByKey
  idGdhHasSeenKyber idGdhHasTriple mkGdhNone)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalBase (GdhVMState GdhVMStructInv
  SigDdhCostBounded env_patch gdhVMStateToFVal nv)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalCoreHelpers (CostLe)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalPatchHelpers (eval_call_prim)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalRoHelpers (evalOk_seq_pureStmt)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalInitFinish (evalOk_seq_post)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalHandshakeHelpers
  (eval_call_findOpkByKey_gdh eval_call_findSkByPow_gdh)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalAcceptCrypto (acceptCryptoStmt)

public section

/-- Continuation of `gdhHandleAcceptFn` after the OPK lookup/consumed check. -/
@[expose] def acceptAfterSeenStmt (opkMode : Bool) : FStmt :=
  .ifTrue 13 (seqList [.getField 15 0 8, .call 15 idGdhHasSeenKyber [15, 2, 10, 8, 7], .boolNot 13 15,
    .ifTrue 13 (acceptCryptoStmt opkMode) (mkGdhNone 0 0 22 23)]) (mkGdhNone 0 0 22 23)

/-- Conditional OPK lookup & `!consumed` check inside `gdhHandleAcceptFn`. -/
@[expose] def acceptOpkCheckStmt : FStmt :=
  .ifTrue 1 (seqList [.getField 15 0 3, .call 20 idGdhFindOpkByKey [15, 2, 3, 4],
    .getTag 15 20, .natOp 13 .eq 15 11,
    .ifTrue 13 (seqList [.getPay 20 20, .getField 15 20 5, .boolNot 13 15]) .skip])
    (seqList [.constUnit 20, .constBool 13 true])

/-- Continuation of `gdhHandleAcceptFn` after `findSpkByKey`. -/
@[expose] def acceptAfterSpkStmt (opkMode : Bool) : FStmt :=
  .ifTrue 13 (seqList [.getPay 19 19, acceptOpkCheckStmt, acceptAfterSeenStmt opkMode])
    (mkGdhNone 0 0 22 23)

/-- Continuation of `gdhHandleAcceptFn` after `findPrinById`. -/
@[expose] def acceptAfterPrinStmt (opkMode : Bool) : FStmt :=
  .ifTrue 13 (seqList [.getPay 18 18, .getField 15 0 2, .call 19 idGdhFindSpkByKey [15, 2, 3],
    .getTag 15 19, .natOp 13 .eq 15 11, acceptAfterSpkStmt opkMode]) (mkGdhNone 0 0 22 23)

/-- Continuation of `gdhHandleAcceptFn` after sender KOSK check. -/
@[expose] def acceptAfterSenderStmt (opkMode : Bool) : FStmt :=
  .ifTrue 13 (seqList [.call 18 idGdhFindPrinById [14, 2], .getTag 15 18, .natOp 13 .eq 15 11,
    acceptAfterPrinStmt opkMode]) (mkGdhNone 0 0 22 23)

/-- Continuation of `gdhHandleAcceptFn` after `usedRecv*` check. -/
@[expose] def acceptAfterUsedStmt (opkMode : Bool) : FStmt :=
  .ifTrue 13 (seqList [.getField 14 0 1, .call 15 idGdhFindHonestPrin [14, 6],
    .getTag 17 15, .constNat 11 1, .natOp 17 .eq 17 11, .mov 13 17,
    .ifTrue 13 .skip (seqList [.call 15 (cryptoBaseId + idPrimPow8) [6],
      .getField 12 0 10, .call 15 idFindSkByPow [12, 15], .getTag 15 15, .natOp 13 .eq 15 11]),
    acceptAfterSenderStmt opkMode]) (mkGdhNone 0 0 22 23)

/-- Continuation of `gdhHandleAcceptFn` after pure header well-formedness checks. -/
@[expose] def acceptAfterHdrStmt (opkMode : Bool) : FStmt :=
  .ifTrue 13 (seqList [.ifTrue 1 (.getField 14 0 6) (.getField 14 0 7),
    .call 15 idGdhHasTriple [14, 2, 3, 4], .boolNot 13 15,
    acceptAfterUsedStmt opkMode]) (mkGdhNone 0 0 22 23)

section AcceptPre

variable {ι : Type} {W : OracleSpec ι}
  {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
  {emitSig : (q : SigQuery) → OracleComp (unifSpec + W) Bytes}
  {emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool}
  {oracleSem : OracleHandler W}
  {qCostPrim : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost}
  {qCostSig : (q : SigQuery) → Bytes → Nat → Nat → FCost}
  {qCostDdh : (q : DdhQuery) → Bool → Nat → Nat → FCost}
  {cS cB cH : Nat}

theorem eq_decide_eq_beq (a b : Nat) :
    FVal.bool (decide (a = b)) = FVal.bool (a == b) :=
  congrArg FVal.bool (Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, beq_iff_eq]))

private theorem len14_le_maxB {n maxB : Nat} (hn : n ≤ 2 ^ 14) (hB : 2 ^ 17 ≤ maxB) : n ≤ maxB :=
  Nat.le_trans hn (Nat.le_trans (by decide : 2 ^ 14 ≤ 2 ^ 17) hB)

theorem eval_acceptHdr_pre13 (opkMode : Bool) {S : Setup} (vs : GdhVMState S)
    (isOpk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv) (thirdVal : Nat) (hdr : HandshakeHdr) :
    ∃ e1 c1, evalPurePrefix 13 (gdhHandleAcceptFn opkMode).body
      (mkCalleeEnv [gdhVMStateToFVal vs, .bool isOpk, .nat k.val, .nat j.val, .nat thirdVal,
        handshakeHdrToFVal hdr]) {} =
      some (seqList [
        .ifTrue 13 (.natOp 13 .eq 10 12) .skip,
        .ifTrue 13 (seqList [.bytesLen 14 6, .constNat 15 32, .natOp 13 .eq 14 15]) .skip,
        .ifTrue 13 (seqList [.bytesLen 14 7, .constNat 15 32, .natOp 13 .eq 14 15]) .skip,
        .ifTrue 13 (.ifTrue 1
          (seqList [.getTag 14 9, .constNat 15 1, .natOp 13 .eq 14 15,
            .ifTrue 13 (seqList [.getPay 14 9, .natOp 15 .mod 4 11, .natOp 13 .eq 14 15]) .skip])
          (seqList [.getTag 14 9, .constNat 15 0, .natOp 13 .eq 14 15])) .skip,
        acceptAfterHdrStmt opkMode], e1, c1) ∧
      e1 0 = gdhVMStateToFVal vs ∧ e1 1 = .bool isOpk ∧ e1 2 = .nat k.val ∧ e1 3 = .nat j.val ∧
      e1 4 = .nat thirdVal ∧ e1 5 = handshakeHdrToFVal hdr ∧ e1 6 = .bytes hdr.ikAPk ∧
      e1 7 = .bytes hdr.ekAPk ∧ e1 8 = .nat hdr.spkId.toNat ∧
      e1 9 = optToFVal (fun n : UInt32 => .nat n.toNat) hdr.opkId? ∧
      e1 10 = .nat hdr.pqspkId.toNat ∧ e1 11 = .nat (2 ^ 32) ∧ e1 12 = .nat (j.val % 2 ^ 32) ∧
      e1 13 = .bool (hdr.spkId.toNat == j.val % 2 ^ 32) ∧ e1 16 = .bytes hdr.kemCt ∧
      CostLe c1 0 13 0 6 :=
  ⟨_, { steps := 13, heap := 6 }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   eq_decide_eq_beq _ _, rfl, by decide, by decide, by decide, by decide⟩

theorem eval_ifTrue_and_pure {p : FProg} {fuel : Nat} {sT : FStmt} {env envT : FEnv}
    {cT : FCost} {b1 b2 : Bool} (h13 : env 13 = .bool b1) (hQ : cT.q = 0)
    (hT : b1 = true → evalPureBlock sT env = some (envT, cT))
    (hT13 : b1 = true → envT 13 = .bool b2)
    (hTPres : b1 = true → ∀ v, v ≠ 13 → v ≠ 14 → v ≠ 15 → envT v = env v) :
    ∃ e' c, evalFStmt oracleSem p fuel (.ifTrue 13 sT .skip) env = pure (some (e', c)) ∧
      e' 13 = .bool (b1 && b2) ∧ (∀ v, v ≠ 13 → v ≠ 14 → v ≠ 15 → e' v = env v) ∧
      CostLe c 0 (cT.steps + 1) cT.bulk cT.heap := by
  cases b1 with
  | false =>
    exact ⟨env, { steps := 1 } + ({} : FCost),
      evalFStmt_ifTrue_pure_false h13 (FunVM.Syntax.evalFStmt_skip (oracleSem := oracleSem) (p := p) fuel env),
      h13, fun _ _ _ _ => rfl,
      ⟨by decide, Nat.le_add_left _ _, Nat.zero_le _, Nat.zero_le _⟩⟩
  | true =>
    exact ⟨envT, { steps := 1 } + cT,
      evalFStmt_ifTrue_pure_true h13 (evalFStmt_of_evalPureBlock fuel (hT rfl)),
      hT13 rfl, hTPres rfl,
      ⟨by simp only [fcost_add_q, Nat.zero_add, hQ]; exact Nat.le_refl _,
       by change 1 + cT.steps ≤ cT.steps + 1; exact Nat.le_of_eq (Nat.add_comm 1 cT.steps),
       by change 0 + cT.bulk ≤ cT.bulk; exact Nat.le_of_eq (Nat.zero_add cT.bulk),
       by change 0 + cT.heap ≤ cT.heap; exact Nat.le_of_eq (Nat.zero_add cT.heap)⟩⟩

theorem eval_acceptOpkIdCheck {p : FProg} {fuel : Nat} {env : FEnv}
    {isOpk b1 : Bool} {thirdVal : Nat} {opkId? : Option UInt32}
    (h1 : env 1 = .bool isOpk) (h4 : env 4 = .nat thirdVal)
    (h9 : env 9 = optToFVal (fun n : UInt32 => .nat n.toNat) opkId?)
    (h11 : env 11 = .nat (2 ^ 32)) (h13 : env 13 = .bool b1) :
    ∃ e' c, evalFStmt oracleSem p fuel
      (.ifTrue 13 (.ifTrue 1
        (seqList [.getTag 14 9, .constNat 15 1, .natOp 13 .eq 14 15,
          .ifTrue 13 (seqList [.getPay 14 9, .natOp 15 .mod 4 11, .natOp 13 .eq 14 15]) .skip])
        (seqList [.getTag 14 9, .constNat 15 0, .natOp 13 .eq 14 15])) .skip) env =
      pure (some (e', c)) ∧
      e' 13 = .bool (b1 && if isOpk then
        match opkId? with | some oid => oid.toNat == thirdVal % 2 ^ 32 | none => false
        else opkId?.isNone) ∧
      (∀ v, v ≠ 13 → v ≠ 14 → v ≠ 15 → e' v = env v) ∧ CostLe c 0 10 0 12 := by
  cases b1 with
  | false =>
    exact ⟨env, { steps := 1 } + ({} : FCost),
      evalFStmt_ifTrue_pure_false h13 (FunVM.Syntax.evalFStmt_skip (oracleSem := oracleSem) (p := p) fuel env),
      h13, fun _ _ _ _ => rfl, ⟨by decide, by decide, by decide, by decide⟩⟩
  | true =>
    cases isOpk with
    | false =>
      cases opkId? with
      | none =>
        rw [env_patch (env_patch (env_patch rfl h1) h9) h13]
        exact ⟨_, { steps := 1 } + ({ steps := 1 } + { steps := 3, heap := 6 }),
          evalFStmt_ifTrue_pure_true rfl (evalFStmt_ifTrue_pure_false rfl
            (evalFStmt_of_evalPureBlock fuel (c := { steps := 3, heap := 6 }) rfl)),
          rfl, fun v h13' h14' h15' => by simp only [Function.update_apply, h13', h14', h15', ↓reduceIte],
          by decide, by decide, by decide, by decide⟩
      | some oid =>
        rw [env_patch (env_patch (env_patch rfl h1) h9) h13]
        exact ⟨_, { steps := 1 } + ({ steps := 1 } + { steps := 3, heap := 6 }),
          evalFStmt_ifTrue_pure_true rfl (evalFStmt_ifTrue_pure_false rfl
            (evalFStmt_of_evalPureBlock fuel (c := { steps := 3, heap := 6 }) rfl)),
          rfl, fun v h13' h14' h15' => by simp only [Function.update_apply, h13', h14', h15', ↓reduceIte],
          by decide, by decide, by decide, by decide⟩
    | true =>
      cases opkId? with
      | none =>
        rw [env_patch (env_patch (env_patch rfl h1) h9) h13]
        exact ⟨_, { steps := 1 } + ({ steps := 1 } + { steps := 4, heap := 6 }),
          evalFStmt_ifTrue_pure_true rfl (evalFStmt_ifTrue_pure_true rfl
            (evalFStmt_of_evalPureBlock fuel (c := { steps := 4, heap := 6 }) rfl)),
          rfl, fun v h13' h14' h15' => by simp only [Function.update_apply, h13', h14', h15', ↓reduceIte],
          by decide, by decide, by decide, by decide⟩
      | some oid =>
        rw [env_patch (env_patch (env_patch (env_patch (env_patch rfl h1) h4) h9) h11) h13]
        exact ⟨_, { steps := 1 } + ({ steps := 1 } + { steps := 7, heap := 10 }),
          evalFStmt_ifTrue_pure_true rfl (evalFStmt_ifTrue_pure_true rfl
            (evalFStmt_of_evalPureBlock fuel (c := { steps := 7, heap := 10 }) rfl)),
          eq_decide_eq_beq oid.toNat (thirdVal % 2 ^ 32),
          fun v h13' h14' h15' => by simp only [Function.update_apply, h13', h14', h15', ↓reduceIte],
          by decide, by decide, by decide, by decide⟩

theorem eval_acceptAdvPowBranch
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {mOn mOff fuel : Nat} (vs : GdhVMState S) (ikAPk : Bytes) (senderHonest : Bool)
    (hSt : GdhVMStructInv S mOn mOff vs) (hFuel : mOn + 2 ≤ fuel) {env : FEnv}
    (h0 : env 0 = gdhVMStateToFVal vs) (h6 : env 6 = .bytes ikAPk) (h11 : env 11 = .nat 1)
    (h13 : env 13 = .bool senderHonest) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel
      (.ifTrue 13 .skip (seqList [.call 15 (cryptoBaseId + idPrimPow8) [6],
        .getField 12 0 10, .call 15 idFindSkByPow [12, 15], .getTag 15 15, .natOp 13 .eq 15 11]))
      env
      (if senderHonest then pure true else do
        let wPk ← emitPrim (.pow8 ikAPk)
        pure ((vs.stA.st1.sim.advKeyPows.find? fun q => q.2 == wPk).map Prod.fst).isSome)
      (fun ok e' c =>
        e' 13 = .bool ok ∧ (∀ v, v ≠ 12 → v ≠ 13 → v ≠ 15 → e' v = env v) ∧ c.q ≤ 1 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → ikAPk.length ≤ maxB →
          CostLe c 1 (primUnitStep (cS + 2) maxB + 11 * mOn + 24)
            (primUnitBulk cB maxB + mOn * maxB)
            (primUnitHeap (cH + 3) maxB + 11 * mOn + 18))) := by
  have hFuel1 : 1 ≤ fuel := Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_trans (Nat.le_add_left 2 mOn) hFuel)
  have hFuelAdv : vs.stA.st1.sim.advKeyPows.length + 1 ≤ fuel :=
    Nat.le_trans (Nat.add_le_add hSt.advPowsLen (by decide : 1 ≤ 2)) hFuel
  cases senderHonest with
  | true =>
    simp only [↓reduceIte]
    refine EvalOk.ifTrue_true h13 ?_
    refine EvalOk.of_evalPureBlock (show evalPureBlock .skip env = some (env, {}) from rfl)
      ⟨h13, fun _ _ _ _ => rfl, by decide, ?_⟩
    intro maxB _ _ _
    exact ⟨by decide, Nat.le_trans (by decide : 1 ≤ 24) (Nat.le_add_left _ _),
      Nat.zero_le _, Nat.zero_le _⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine EvalOk.ifTrue_false h13 ?_
    dsimp only [seqList]
    refine evalOk_seq_post (eval_call_prim (oracleSem := oracleSem) hO hC cfg S b (.pow8 ikAPk)
      hFuel1 rfl (by simp only [List.map_cons, List.map_nil, primQueryArgs, h6])) ?_
    intro wPk e2 cP ⟨he2, hSupp, hqP, hCP⟩
    have hGF : evalPureBlock (.getField 12 0 10) e2 =
        some (Function.update e2 12 (.list (vs.stA.st1.sim.advKeyPows.map bytesPairToFVal)),
          { steps := 1 }) := by
      have h20 : e2 0 = gdhVMStateToFVal vs := by simp only [he2, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h0]
      simp only [evalPureBlock, evalPureAtom, h20, gdhVMStateToFVal,
        List.getElem?_cons_zero, List.getElem?_cons_succ]; rfl
    refine EvalOk.seq_pureBlock hGF ?_
    let e3 := Function.update e2 12 (.list (vs.stA.st1.sim.advKeyPows.map bytesPairToFVal))
    rcases eval_call_findSkByPow_gdh (oracleSem := oracleSem) cfg S b (dst := 15) (vAdv := 12) (vW := 15)
      (wPk := wPk) (env := e3) hFuelAdv (by simp only [e3, Function.update_apply, ↓reduceIte])
      (by simp only [e3, he2, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, primAnsToFVal]) with ⟨cF, hEvF, hCF⟩
    refine evalOk_seq_pureStmt hEvF ?_
    let opt := (vs.stA.st1.sim.advKeyPows.find? fun q => q.2 == wPk).map Prod.fst
    have hTag : evalPureBlock (seqList [.getTag 15 15, .natOp 13 .eq 15 11])
        (Function.update e3 15 (optToFVal FVal.bytes opt)) =
        some (Function.update (Function.update (Function.update e3 15 (optToFVal FVal.bytes opt))
          15 (.nat (if opt.isSome then 1 else 0))) 13 (.bool opt.isSome),
          { steps := 2, heap := 4 }) := by
      have h311 : e3 11 = .nat 1 := by simp only [e3, he2, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h11]
      cases hOpt : opt <;>
        (simp only [seqList, evalPureBlock, evalPureAtom, optToFVal, Option.isSome,
          Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h311, FBinOp.eval,
          HAdd.hAdd, Add.add, FCost.add]; rfl)
    refine EvalOk.of_evalPureBlock hTag ⟨by simp only [Function.update_apply, ↓reduceIte]; rfl,
      fun v h12' h13' h15' => by simp only [e3, he2, Function.update_apply, h12', h13', h15', ↓reduceIte],
      by simpa only [fcost_add_q, Nat.eq_zero_of_le_zero hCF.1, Nat.zero_add, Nat.add_zero] using hqP, ?_⟩
    intro maxB hES hB hIkB
    have hWLen : wPk.length ≤ maxB := len14_le_maxB (shortAns_pow8_len (hES (.pow8 ikAPk) wPk hSupp)) hB
    have hCF' : CostLe cF 0 (11 * mOn + 14) (mOn * maxB) (11 * mOn + 10) :=
      hCF.mono (Nat.le_refl _) (Nat.add_le_add_right (Nat.mul_le_mul_left 11 hSt.advPowsLen) 14)
        (Nat.mul_le_mul hSt.advPowsLen hWLen)
        (Nat.add_le_add_right (Nat.mul_le_mul_left 11 hSt.advPowsLen) 10)
    exact (CostLe.of_step1.add ((hCP hB (primCap_pow8_le hIkB)).add
      (CostLe.of_step1.add (hCF'.add (CostLe.of_sh 2 4))))).poly_mono
      [mOn, maxB, primUnitStep (cS + 2) maxB, primUnitBulk cB maxB, primUnitHeap (cH + 3) maxB]
      (q1 := 0 + (1 + (0 + (0 + 0)))) (q2 := 1)
      (s1 := 1 + (nv 2 + 3 + (1 + (11 * nv 0 + 14 + 2)))) (s2 := nv 2 + 11 * nv 0 + 24)
      (b1 := 0 + (nv 3 + (0 + (nv 0 * nv 1 + 0)))) (b2 := nv 3 + nv 0 * nv 1)
      (h1 := 0 + (nv 4 + (0 + (11 * nv 0 + 10 + 4)))) (h2 := nv 4 + 11 * nv 0 + 18)

theorem eval_acceptOpkCheck (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {mOn mOff fuel : Nat} (vs : GdhVMState S) (isOpk : Bool)
    (k : Fin S.N_id) (j : Fin S.N_recv) (thirdVal : Nat)
    (hSt : GdhVMStructInv S mOn mOff vs) (hFuel : mOn + 2 ≤ fuel) {env : FEnv}
    (h0 : env 0 = gdhVMStateToFVal vs) (h1 : env 1 = .bool isOpk)
    (h2 : env 2 = .nat k.val) (h3 : env 3 = .nat j.val) (h4 : env 4 = .nat thirdVal)
    (h11 : env 11 = .nat 1) :
    let opkRes : Option (Option OpkEntry) :=
      if isOpk then
        match vs.stA.st1.sim.base.opkEntries.find? (fun e => e.1 == (k.val, j.val, thirdVal)) with
        | some (_, oe) => if !oe.consumed then some (some oe) else none
        | none => none
      else some none
    ∃ e' c, evalFStmt oracleSem (gdhFProg cfg S b) fuel acceptOpkCheckStmt env = pure (some (e', c)) ∧
      e' 13 = .bool opkRes.isSome ∧
      (∀ oe, isOpk = true → opkRes = some (some oe) →
        e' 20 = opkEntryToFVal (k.val, j.val, thirdVal) oe ∧
        ((k.val, j.val, thirdVal), oe) ∈ vs.stA.st1.sim.base.opkEntries) ∧
      (∀ v, v ≠ 13 → v ≠ 15 → v ≠ 20 → e' v = env v) ∧
      CostLe c 0 (18 * mOn + 26) 0 (20 * mOn + 20) := by
  have hFuelOpk : vs.stA.st1.sim.base.opkEntries.length + 1 ≤ fuel :=
    Nat.le_trans (Nat.add_le_add hSt.opkLen (by decide : 1 ≤ 2)) hFuel
  dsimp only [acceptOpkCheckStmt]
  cases isOpk with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hBlk : evalPureBlock (seqList [.constUnit 20, .constBool 13 true]) env =
        some (Function.update (Function.update env 20 .unit) 13 (.bool true), { steps := 2, heap := 3 }) := by
      simp only [seqList, evalPureBlock, evalPureAtom, HAdd.hAdd, Add.add, FCost.add]
    exact ⟨_, { steps := 1 } + { steps := 2, heap := 3 },
      evalFStmt_ifTrue_pure_false h1 (evalFStmt_of_evalPureBlock fuel hBlk),
      by simp only [Function.update_apply, ↓reduceIte, Option.isSome_some],
      (fun _ h => by cases h),
      fun v h13' _ h20' => by simp only [Function.update_apply, h13', h20', ↓reduceIte],
      ⟨by decide, Nat.le_trans (by decide : 3 ≤ 26) (Nat.le_add_left _ _),
       by decide, Nat.le_trans (by decide : 3 ≤ 20) (Nat.le_add_left _ _)⟩⟩
  | true =>
    simp only [↓reduceIte]
    have hGF : evalPureAtom (.getField 15 0 3) env =
        some (Function.update env 15 (.list (vs.stA.st1.sim.base.opkEntries.map fun e => opkEntryToFVal e.1 e.2)),
          { steps := 1 }) := by
      simp only [evalPureAtom, h0, gdhVMStateToFVal, List.getElem?_cons_zero, List.getElem?_cons_succ]; rfl
    rcases eval_call_findOpkByKey_gdh (oracleSem := oracleSem) cfg S b (dst := 20) (vOpk := 15)
      (vU := 2) (vJ := 3) (vO := 4) (u := k.val) (j := j.val) (o := thirdVal)
      (env := Function.update env 15 (.list (vs.stA.st1.sim.base.opkEntries.map fun e => opkEntryToFVal e.1 e.2)))
      hFuelOpk
      (by simp only [Function.update_apply, ↓reduceIte])
      (by simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h2])
      (by simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h3])
      (by simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h4]) with ⟨cF, hEvF, hCF⟩
    have hCF' : CostLe cF 0 (18 * mOn + 16) 0 (20 * mOn + 12) :=
      hCF.mono (Nat.le_refl _) (Nat.add_le_add_right (Nat.mul_le_mul_left 18 hSt.opkLen) 16)
        (Nat.le_refl _) (Nat.add_le_add_right (Nat.mul_le_mul_left 20 hSt.opkLen) 12)
    cases hFind : vs.stA.st1.sim.base.opkEntries.find? (fun e => e.1 == (k.val, j.val, thirdVal)) with
    | none =>
      rw [hFind] at hEvF
      let eA := Function.update (Function.update env 15 (.list (vs.stA.st1.sim.base.opkEntries.map fun e => opkEntryToFVal e.1 e.2)))
        20 (optToFVal (fun e : (Nat × Nat × Nat) × OpkEntry => opkEntryToFVal e.1 e.2) none)
      have hGT : evalPureAtom (.getTag 15 20) eA = some (Function.update eA 15 (.nat 0), { steps := 1, heap := 2 }) := by
        simp only [evalPureAtom, eA, Function.update_apply, ↓reduceIte, optToFVal]
      have hEq : evalPureAtom (.natOp 13 .eq 15 11) (Function.update eA 15 (.nat 0)) =
          some (Function.update (Function.update eA 15 (.nat 0)) 13 (.bool false), { steps := 1, heap := 2 }) := by
        simp only [evalPureAtom, eA, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h11, FBinOp.eval]; rfl
      have hEvSeq := evalFStmt_seq_pure (evalFStmt_of_evalPureAtom fuel hGF)
        (evalFStmt_seq_pure hEvF
          (evalFStmt_seq_pure (evalFStmt_of_evalPureAtom fuel hGT)
            (evalFStmt_seq_pure (evalFStmt_of_evalPureAtom fuel hEq)
              (evalFStmt_ifTrue_pure_false (cond := 13)
                (sT := seqList [.getPay 20 20, .getField 15 20 5, .boolNot 13 15])
                (by simp only [Function.update_apply, ↓reduceIte])
                (FunVM.Syntax.evalFStmt_skip (oracleSem := oracleSem) (p := gdhFProg cfg S b) fuel _)))))
      refine ⟨_, { steps := 1 } + ({ steps := 1 } + (cF + ({ steps := 1, heap := 2 } + ({ steps := 1, heap := 2 } + ({ steps := 1 } + ({} : FCost)))))),
        by dsimp only [seqList]; exact evalFStmt_ifTrue_pure_true h1 hEvSeq,
        by simp only [Function.update_apply, ↓reduceIte, Option.isSome_none],
        (fun _ _ h => by cases h),
        fun v h13' h15' h20' => by simp only [eA, Function.update_apply, h13', h15', h20', ↓reduceIte], ?_⟩
      exact (CostLe.of_step1.add (CostLe.of_step1.add (hCF'.add
        ((CostLe.of_sh 1 2).add ((CostLe.of_sh 1 2).add (CostLe.of_step1.add CostLe.of_zero)))))).poly_mono [mOn]
        (q1 := 0 + (0 + (0 + (0 + (0 + (0 + 0)))))) (q2 := 0)
        (s1 := 1 + (1 + (18 * nv 0 + 16 + (1 + (1 + (1 + 0)))))) (s2 := 18 * nv 0 + 26)
        (b1 := 0 + (0 + (0 + (0 + (0 + (0 + 0)))))) (b2 := 0)
        (h1 := 0 + (0 + (20 * nv 0 + 12 + (2 + (2 + (0 + 0)))))) (h2 := 20 * nv 0 + 20)
    | some p =>
      rcases p with ⟨kjo, oe⟩
      have hKjo : kjo = (k.val, j.val, thirdVal) := by simpa only [beq_iff_eq] using List.find?_some hFind
      have hMem : ((k.val, j.val, thirdVal), oe) ∈ vs.stA.st1.sim.base.opkEntries :=
        hKjo ▸ List.mem_of_find?_eq_some hFind
      rw [hFind, hKjo] at hEvF
      let eA := Function.update (Function.update env 15 (.list (vs.stA.st1.sim.base.opkEntries.map fun e => opkEntryToFVal e.1 e.2)))
        20 (optToFVal (fun e => opkEntryToFVal e.1 e.2) (some ((k.val, j.val, thirdVal), oe)))
      have hGT : evalPureAtom (.getTag 15 20) eA = some (Function.update eA 15 (.nat 1), { steps := 1, heap := 2 }) := by
        simp only [evalPureAtom, eA, Function.update_apply, ↓reduceIte, optToFVal]
      have hEq : evalPureAtom (.natOp 13 .eq 15 11) (Function.update eA 15 (.nat 1)) =
          some (Function.update (Function.update eA 15 (.nat 1)) 13 (.bool true), { steps := 1, heap := 2 }) := by
        simp only [evalPureAtom, eA, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h11, FBinOp.eval]; rfl
      have hPay : evalPureBlock (seqList [.getPay 20 20, .getField 15 20 5, .boolNot 13 15])
          (Function.update (Function.update eA 15 (.nat 1)) 13 (.bool true)) =
          some (Function.update (Function.update (Function.update
            (Function.update (Function.update eA 15 (.nat 1)) 13 (.bool true))
            20 (opkEntryToFVal (k.val, j.val, thirdVal) oe)) 15 (.bool oe.consumed)) 13 (.bool !oe.consumed),
            { steps := 3, heap := 2 }) := by
        simp only [seqList, evalPureBlock, evalPureAtom, eA, Function.update_apply, Nat.reduceEqDiff,
          ↓reduceIte, optToFVal, opkEntryToFVal, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.map_some, HAdd.hAdd, Add.add, FCost.add]
      have hEvSeq := evalFStmt_seq_pure (evalFStmt_of_evalPureAtom fuel hGF)
        (evalFStmt_seq_pure hEvF
          (evalFStmt_seq_pure (evalFStmt_of_evalPureAtom fuel hGT)
            (evalFStmt_seq_pure (evalFStmt_of_evalPureAtom fuel hEq)
              (evalFStmt_ifTrue_pure_true (cond := 13) (sE := .skip)
                (by simp only [Function.update_apply, ↓reduceIte])
                (evalFStmt_of_evalPureBlock fuel hPay)))))
      refine ⟨_, { steps := 1 } + ({ steps := 1 } + (cF + ({ steps := 1, heap := 2 } + ({ steps := 1, heap := 2 } +
          ({ steps := 1 } + { steps := 3, heap := 2 }))))),
        by dsimp only [seqList]; exact evalFStmt_ifTrue_pure_true h1 hEvSeq,
        by cases hC : oe.consumed <;> simp only [hC, Function.update_apply, ↓reduceIte, Bool.not_false, Bool.not_true, Bool.false_eq_true, Option.isSome],
        ?_, fun v h13' h15' h20' => by simp only [eA, Function.update_apply, h13', h15', h20', ↓reduceIte], ?_⟩
      · intro oe' _ hEqO
        cases hCons : oe.consumed
        · simp only [hCons, Bool.not_false, ↓reduceIte, Option.some.injEq] at hEqO
          subst hEqO
          exact ⟨by simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte], hMem⟩
        · simp only [hCons, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEqO; cases hEqO
      · exact (CostLe.of_step1.add (CostLe.of_step1.add (hCF'.add
          ((CostLe.of_sh 1 2).add ((CostLe.of_sh 1 2).add (CostLe.of_step1.add (CostLe.of_sh 3 2))))))).poly_mono [mOn]
          (q1 := 0 + (0 + (0 + (0 + (0 + (0 + 0)))))) (q2 := 0)
          (s1 := 1 + (1 + (18 * nv 0 + 16 + (1 + (1 + (1 + 3)))))) (s2 := 18 * nv 0 + 26)
          (b1 := 0 + (0 + (0 + (0 + (0 + (0 + 0)))))) (b2 := 0)
          (h1 := 0 + (0 + (20 * nv 0 + 12 + (2 + (2 + (0 + 2)))))) (h2 := 20 * nv 0 + 20)

end AcceptPre

end

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalAcceptPre
