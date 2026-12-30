/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalAcceptFinish
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalCoreHelpers
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalHandshakeHelpers
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalInitFinish
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalKeyHandlers
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalPatchHelpers
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalAcceptTail -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers -- proof-setup: allow-public-import

/-!
# FunVM KeyInd `Gdh` Accept Post-Lookup Crypto Checks (`gdhHandleAcceptFn`, fn `72`)

Proves `eval_acceptCryptoAndFinish`, evaluating the post-lookup cryptographic checks
(`isCanonical`, `x25519(zero32, ikA)`, `x25519(zero32, ekA)`, conditional `x25519(opkSk, ekA)`,
`kemDecaps`) and the call to `gdhAcceptFinishFn` (`71`) inside `gdhHandleAcceptFn`.
-/

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalAcceptCrypto

open _root_.SignalPqxdh (Bytes DdhQuery HandshakeHdr KeyIndResponse OpkEntry PrimQuery
  PrincipalEntry QueryBudget SessionId Setup SigQuery SpkBundleEntry primSpec)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FBinOp FCost FEnv FStmt FVal OracleHandler
  evalPureAtom)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Avl (seqList)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (idPrimIsCanonical idPrimKemDecaps
  idPrimX25519 optToFVal primAnsToFVal primQueryArgs)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib (HandlesSigDdhOracle)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg (cryptoBaseId handshakeHdrToFVal
  keyIndRespToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase (EvalOk evalPureBlock
  evalPurePrefix hdrBytesLe opkEntryToFVal prinEntryToFVal shortAns_kemDecaps_len
  shortAns_x25519_len spkEntryToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers (EmitShort fcost_add_q
  primCap_isCanonical_le primCap_kemDecaps_le primCap_x25519_le primUnitBulk primUnitHeap
  primUnitStep)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEntryEval (respBytesLe)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhProg (GdhCfg gdhFProg
  idGdhAcceptFinish mkGdhNone)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalBase (GdhVMInv GdhVMState
  GdhVMStructInv NExpr SigDdhCostBounded env_patch gdhFProg_get_acceptFinish gdhVMStateToFVal nv)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalCoreHelpers (CostLe)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalKeyHandlers (eval_mkGdhNone)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalPatchHelpers (eval_call_prim)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalInitFinish (evalOk_seq_post)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalHandshakeHelpers (costLe_none_to
  costLe_zero_any eval_optIsSome_prefix)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalAcceptTail (GdhRespUsedInv
  gdhAcceptFinishSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalAcceptFinish (eval_gdhAcceptFinishFn)

public section

/-- Post-lookup crypto checks and `idGdhAcceptFinish` tail of `gdhHandleAcceptFn opkMode` (`72`). -/
@[expose] def acceptCryptoStmt (opkMode : Bool) : FStmt :=
  seqList [
    .call 13 (cryptoBaseId + idPrimIsCanonical) [7],
    .ifTrue 13 (seqList [.constNat 15 32, .constZeroBytes 15 15,
      .call 12 (cryptoBaseId + idPrimX25519) [15, 6], .bytesEq 13 12 15, .boolNot 13 13,
      .ifTrue 13 (seqList [.call 12 (cryptoBaseId + idPrimX25519) [15, 7], .bytesEq 13 12 15, .boolNot 13 13,
        .ifTrue 13 (seqList [.constBytesLit 21 [],
          .ifTrue 1 (seqList [.constBool 12 opkMode, .boolNot 12 12,
            .ifTrue 12 (seqList [.getField 14 20 3, .call 21 (cryptoBaseId + idPrimX25519) [14, 7],
              .bytesEq 13 21 15, .boolNot 13 13]) .skip]) .skip,
          .ifTrue 13 (seqList [.getField 14 19 4, .call 22 (cryptoBaseId + idPrimKemDecaps) [14, 16],
            .getTag 14 22, .natOp 13 .eq 14 11,
            .ifTrue 13 (seqList [.getPay 22 22, .mkTuple 23 [2, 3, 4, 18, 19, 20, 5, 22, 21, 17],
              .call 0 idGdhAcceptFinish [0, 1, 23]]) (mkGdhNone 0 0 22 23)])
            (mkGdhNone 0 0 22 23)]) (mkGdhNone 0 0 22 23)]) (mkGdhNone 0 0 22 23)])
      (mkGdhNone 0 0 22 23)]

section AcceptCrypto

variable {ι : Type} {W : OracleSpec ι}
  {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
  {emitSig : (q : SigQuery) → OracleComp (unifSpec + W) Bytes}
  {emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool}
  {oracleSem : OracleHandler W}
  {qCostPrim : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost}
  {qCostSig : (q : SigQuery) → Bytes → Nat → Nat → FCost}
  {qCostDdh : (q : DdhQuery) → Bool → Nat → Nat → FCost}
  {cS cB cH : Nat}

private theorem len14_le_maxB {n maxB : Nat} (hn : n ≤ 2 ^ 14) (hB : 2 ^ 17 ≤ maxB) : n ≤ maxB :=
  Nat.le_trans hn (Nat.le_trans (by decide : 2 ^ 14 ≤ 2 ^ 17) hB)

private theorem len32_le_maxB {n maxB : Nat} (hn : n ≤ 32) (hB : 2 ^ 17 ≤ maxB) : n ≤ maxB :=
  Nat.le_trans hn (Nat.le_trans (by decide : 32 ≤ 2 ^ 17) hB)

private theorem fcost_add_bytesEq_not (n : Nat) :
    (({} + { steps := 1, bulk := n, heap := 2 }) + { steps := 1, heap := 2 } : FCost) =
      { steps := 2, bulk := n, heap := 4 } := by
  simp only [HAdd.hAdd, Add.add, FCost.add]; congr 1; exact Nat.zero_add n

private theorem fcost_bytesEq_not_blk (n : Nat) :
    ({ steps := 1, bulk := n, heap := 2 } + { steps := 1, heap := 2 } : FCost) =
      { steps := 2, bulk := n, heap := 4 } := by
  simp only [HAdd.hAdd, Add.add, FCost.add]; rfl

private theorem costLe_of_eq {c1 c2 : FCost} {q s b h : Nat}
    (heq : c2 = c1) (hc : CostLe c1 q s b h) : CostLe c2 q s b h :=
  heq ▸ hc

private theorem eval_acceptDh4Check
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget) {fuel : Nat}
    (isOpk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv) (thirdVal : Nat)
    (oEntry? : Option OpkEntry) (ekAPk : Bytes) (hFuel1 : 1 ≤ fuel) {env : FEnv}
    (h1 : env 1 = .bool isOpk) (h7 : env 7 = .bytes ekAPk)
    (h13 : env 13 = .bool true) (h15 : env 15 = .bytes (List.replicate 32 0))
    (h20 : isOpk = true → ∃ oe, oEntry? = some oe ∧ env 20 = opkEntryToFVal (k.val, j.val, thirdVal) oe)
    (h21 : env 21 = .bytes []) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel
      (.ifTrue 1 (seqList [.constBool 12 cfg.opkMode, .boolNot 12 12,
        .ifTrue 12 (seqList [.getField 14 20 3, .call 21 (cryptoBaseId + idPrimX25519) [14, 7],
          .bytesEq 13 21 15, .boolNot 13 13]) .skip]) .skip) env
      (if isOpk then
        if !cfg.opkMode then do
          let oe := oEntry?.getD ⟨[], [], false⟩
          let d4 ← emitPrim (.x25519 oe.opkSk ekAPk)
          pure (d4, !decide (d4 = List.replicate 32 0))
        else pure ([], true)
      else pure ([], true))
      (fun res e' c =>
        e' 13 = .bool res.2 ∧ e' 21 = .bytes res.1 ∧
        (∀ v, v ≠ 12 → v ≠ 13 → v ≠ 14 → v ≠ 21 → e' v = env v) ∧ c.q ≤ 1 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → ekAPk.length ≤ maxB →
          (∀ oe, isOpk = true → oEntry? = some oe → oe.opkSk.length ≤ maxB) →
          res.1.length ≤ maxB ∧
          CostLe c 1 (primUnitStep (cS + 2) maxB + 12) (primUnitBulk cB maxB + 32)
            (primUnitHeap (cH + 3) maxB + 10))) := by
  cases isOpk with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine EvalOk.ifTrue_false h1 ?_
    refine EvalOk.of_evalPureBlock (show evalPureBlock .skip env = some (env, {}) from rfl)
      ⟨h13, h21, fun _ _ _ _ _ => rfl, by decide, ?_⟩
    intro maxB _ _ _ _
    exact ⟨Nat.zero_le _, ⟨by decide, Nat.le_trans (by decide : 1 ≤ 12) (Nat.le_add_left _ _),
      Nat.zero_le _, Nat.zero_le _⟩⟩
  | true =>
    simp only [↓reduceIte]
    refine EvalOk.ifTrue_true h1 ?_
    refine EvalOk.peel_prefix (n := 2) (cPre := { steps := 2, heap := 4 }) rfl ?_
    cases hM : cfg.opkMode with
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine EvalOk.ifTrue_false rfl (EvalOk.of_evalPureBlock (c := {}) rfl ?_)
      exact ⟨by simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h13],
        by simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h21],
        fun v h12' _ _ _ => by simp only [Function.update_apply, h12', ↓reduceIte], by decide,
        fun _ _ _ _ => ⟨Nat.zero_le _, by decide, Nat.le_trans (by decide : 4 ≤ 12) (Nat.le_add_left _ _),
          Nat.zero_le _, Nat.le_trans (by decide : 4 ≤ 10) (Nat.le_add_left _ _)⟩⟩
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      rcases h20 rfl with ⟨oe, rfl, h20v⟩
      simp only [Option.getD_some]
      refine EvalOk.ifTrue_true rfl ?_
      dsimp only [seqList]
      have hGF : evalPureBlock (.getField 14 20 3)
          (Function.update (Function.update env 12 (.bool false)) 12 (.bool true)) =
          some (Function.update (Function.update (Function.update env 12 (.bool false)) 12 (.bool true))
            14 (.bytes oe.opkSk), { steps := 1 }) := by
        simp only [evalPureBlock, evalPureAtom, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte,
          h20v, opkEntryToFVal, List.getElem?_cons_zero, List.getElem?_cons_succ]; rfl
      refine EvalOk.seq_pureBlock hGF ?_
      refine evalOk_seq_post (eval_call_prim (oracleSem := oracleSem) hO hC cfg S b
        (.x25519 oe.opkSk ekAPk) hFuel1 rfl
        (by simp only [List.map_cons, List.map_nil, primQueryArgs, Function.update_apply,
              Nat.reduceEqDiff, ↓reduceIte, h7])) ?_
      intro d4 e2 cX ⟨he2, hSupp, hqX, hCX⟩
      have hCmp : evalPureBlock (seqList [.bytesEq 13 21 15, .boolNot 13 13]) e2 =
          some (Function.update (Function.update e2 13 (.bool (decide (d4 = List.replicate 32 0))))
            13 (.bool !decide (d4 = List.replicate 32 0)),
            { steps := 2, bulk := min d4.length 32, heap := 4 }) := by
        have h215 : e2 15 = .bytes (List.replicate 32 0) := by
          simp only [he2, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h15]
        have h221 : e2 21 = .bytes d4 := by simp only [he2, Function.update_apply, ↓reduceIte, primAnsToFVal]
        simp only [seqList, evalPureBlock, evalPureAtom, h215, h221, List.length_replicate,
          Function.update_apply, ↓reduceIte, fcost_bytesEq_not_blk]
      refine EvalOk.of_evalPureBlock hCmp ⟨by simp only [Function.update_apply, ↓reduceIte],
        by simp only [he2, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, primAnsToFVal],
        fun v h12' h13' h14' h21' => by simp only [he2, Function.update_apply, h12', h13', h14', h21', ↓reduceIte],
        by simpa only [fcost_add_q, Nat.zero_add, Nat.add_zero] using hqX, fun {maxB} hES hB hEkB hOeB => ?_⟩
      refine ⟨len14_le_maxB (shortAns_x25519_len (hES (.x25519 oe.opkSk ekAPk) d4 hSupp)) hB, ?_⟩
      have hCmpC : CostLe ({ steps := 2, bulk := min d4.length 32, heap := 4 } : FCost) 0 2 32 4 :=
        ⟨Nat.le_refl _, Nat.le_refl _, Nat.min_le_right _ _, Nat.le_refl _⟩
      exact (CostLe.of_step1.add ((CostLe.of_sh 2 4).add (CostLe.of_step1.add (CostLe.of_step1.add
        ((hCX hB (primCap_x25519_le (hOeB oe trivial rfl) hEkB)).add hCmpC))))).poly_mono
        [primUnitStep (cS + 2) maxB, primUnitBulk cB maxB, primUnitHeap (cH + 3) maxB]
        (q1 := 0 + (0 + (0 + (0 + (1 + 0))))) (q2 := 1)
        (s1 := 1 + (2 + (1 + (1 + (nv 0 + 4 + 2))))) (s2 := nv 0 + 12)
        (b1 := 0 + (0 + (0 + (0 + (nv 1 + 32))))) (b2 := nv 1 + 32)
        (h1 := 0 + (4 + (0 + (0 + (nv 2 + 4))))) (h2 := nv 2 + 10)

private theorem acceptCrypto_cost_combine {c1 c2 c3 c4 c5 c6 : FCost}
    {mOn mOff maxB cS cB cH : Nat}
    (h1 : CostLe c1 1 (primUnitStep (cS + 2) maxB + 4) (primUnitBulk cB maxB) (primUnitHeap (cH + 3) maxB))
    (h2 : CostLe c2 1 (primUnitStep (cS + 2) maxB + 42) (primUnitBulk cB maxB + 32) (primUnitHeap (cH + 3) maxB + 40))
    (h3 : CostLe c3 1 (primUnitStep (cS + 2) maxB + 8) (primUnitBulk cB maxB + 32) (primUnitHeap (cH + 3) maxB + 4))
    (h4 : CostLe c4 1 (primUnitStep (cS + 2) maxB + 14) (primUnitBulk cB maxB + 32) (primUnitHeap (cH + 3) maxB + 12))
    (h5 : CostLe c5 1 (primUnitStep (cS + 2) maxB + 8) (primUnitBulk cB maxB) (primUnitHeap (cH + 3) maxB + 4))
    (h6 : CostLe c6 (4 * mOff + 12 * mOn + 8)
      ((8 * mOn + 8) * primUnitStep (cS + 2) maxB + (mOff + mOn) * (6960 * cS + 300) + 130 * mOn + 580)
      ((8 * mOn + 8) * primUnitBulk cB maxB + (mOff + mOn) * (6960 * cB + 18 * maxB) + 8 * mOn * maxB + 128)
      ((8 * mOn + 8) * primUnitHeap (cH + 3) maxB + (mOff + mOn) * (6960 * cH + 324) + 134 * mOn + 680)) :
    CostLe (c1 + (c2 + (c3 + (c4 + (c5 + c6)))))
      (4 * mOff + 12 * mOn + 13)
      ((8 * mOn + 13) * primUnitStep (cS + 2) maxB + (mOff + mOn) * (6960 * cS + 300) + 130 * mOn + 660)
      ((8 * mOn + 13) * primUnitBulk cB maxB + (mOff + mOn) * (6960 * cB + 18 * maxB) + 8 * mOn * maxB + 224)
      ((8 * mOn + 13) * primUnitHeap (cH + 3) maxB + (mOff + mOn) * (6960 * cH + 324) + 134 * mOn + 750) :=
  (h1.add (h2.add (h3.add (h4.add (h5.add h6))))).poly_mono
    [mOn, mOff, maxB, cS, cB, cH, primUnitStep (cS + 2) maxB, primUnitBulk cB maxB, primUnitHeap (cH + 3) maxB]
    (q1 := 1 + (1 + (1 + (1 + (1 + (4 * nv 1 + 12 * nv 0 + 8))))))
    (q2 := 4 * nv 1 + 12 * nv 0 + 13)
    (s1 := (nv 6 + 4) + ((nv 6 + 42) + ((nv 6 + 8) + ((nv 6 + 14) + ((nv 6 + 8) +
      ((8 * nv 0 + 8) * nv 6 + (nv 1 + nv 0) * (6960 * nv 3 + 300) + 130 * nv 0 + 580))))))
    (s2 := (8 * nv 0 + 13) * nv 6 + (nv 1 + nv 0) * (6960 * nv 3 + 300) + 130 * nv 0 + 660)
    (b1 := nv 7 + ((nv 7 + 32) + ((nv 7 + 32) + ((nv 7 + 32) + (nv 7 +
      ((8 * nv 0 + 8) * nv 7 + (nv 1 + nv 0) * (6960 * nv 4 + 18 * nv 2) + 8 * nv 0 * nv 2 + 128))))))
    (b2 := (8 * nv 0 + 13) * nv 7 + (nv 1 + nv 0) * (6960 * nv 4 + 18 * nv 2) + 8 * nv 0 * nv 2 + 224)
    (h1 := nv 8 + ((nv 8 + 40) + ((nv 8 + 4) + ((nv 8 + 12) + ((nv 8 + 4) +
      ((8 * nv 0 + 8) * nv 8 + (nv 1 + nv 0) * (6960 * nv 5 + 324) + 134 * nv 0 + 680))))))
    (h2 := (8 * nv 0 + 13) * nv 8 + (nv 1 + nv 0) * (6960 * nv 5 + 324) + 134 * nv 0 + 750)

/-- Exact evaluation theorem for `acceptCryptoStmt cfg.opkMode` inside `gdhHandleAcceptFn` (`72`). -/
theorem eval_acceptCryptoAndFinish
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {mOn mOff fuel : Nat} (vs : GdhVMState S) (isOpk : Bool)
    (k : Fin S.N_id) (j : Fin S.N_recv) (thirdVal : Nat) (sid : SessionId S)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (oEntry? : Option OpkEntry)
    (vO : FVal) (hdr : HandshakeHdr) (senderHonest : Bool)
    (hSidInfo : (isOpk = true → ∃ o : Fin S.N_opk, thirdVal = o.val ∧ sid = .recvOPK k j o) ∧
      (isOpk = false → ∃ l : Fin S.N_no_opk, thirdVal = l.val ∧ sid = .recvNoOPK k j l))
    (hOVal : isOpk = true → ∃ oe, oEntry? = some oe ∧ vO = opkEntryToFVal (k.val, j.val, thirdVal) oe)
    (hNoSid : ∀ r ∈ vs.stA.st1.sim.base.respSessions, r.sid ≠ sid)
    (hSt : GdhVMStructInv S mOn mOff vs) (hRU : GdhRespUsedInv vs)
    (hFuel : mOff + mOn + 5 ≤ fuel) {env : FEnv}
    (h0 : env 0 = gdhVMStateToFVal vs) (h1 : env 1 = .bool isOpk) (h2 : env 2 = .nat k.val)
    (h3 : env 3 = .nat j.val) (h4 : env 4 = .nat thirdVal) (h5 : env 5 = handshakeHdrToFVal hdr)
    (h6 : env 6 = .bytes hdr.ikAPk) (h7 : env 7 = .bytes hdr.ekAPk) (h11 : env 11 = .nat 1)
    (h16 : env 16 = .bytes hdr.kemCt) (h17 : env 17 = .bool senderHonest)
    (h18 : env 18 = prinEntryToFVal k.val kEntry) (h19 : env 19 = spkEntryToFVal (k.val, j.val) bEntry)
    (h20 : env 20 = vO) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel (acceptCryptoStmt cfg.opkMode) env
      (do
        let cEk ← emitPrim (.isCanonical hdr.ekAPk)
        if !cEk then pure (.noneResp, vs)
        else
          let z32 := List.replicate 32 (0 : UInt8)
          let zIk ← emitPrim (.x25519 z32 hdr.ikAPk)
          if decide (zIk = z32) then pure (.noneResp, vs)
          else
            let zEk ← emitPrim (.x25519 z32 hdr.ekAPk)
            if decide (zEk = z32) then pure (.noneResp, vs)
            else
              let dh4Res ←
                if isOpk then
                  if !cfg.opkMode then do
                    let oe := oEntry?.getD ⟨[], [], false⟩
                    let d4 ← emitPrim (.x25519 oe.opkSk hdr.ekAPk)
                    pure (d4, !decide (d4 = z32))
                  else pure ([], true)
                else pure ([], true)
              if !dh4Res.2 then pure (.noneResp, vs)
              else
                let ss? ← emitPrim (.kemDecaps bEntry.pqspkSk hdr.kemCt)
                match ss? with
                | none => pure (.noneResp, vs)
                | some ss =>
                  gdhAcceptFinishSpec emitPrim emitDdh cfg.opkMode vs isOpk k j thirdVal sid
                    kEntry bEntry oEntry? hdr ss dh4Res.1 senderHonest)
      (fun res e' c =>
        e' 0 = .tuple [gdhVMStateToFVal res.2, keyIndRespToFVal res.1] ∧
        GdhVMStructInv S (mOn + 1) mOff res.2 ∧ GdhRespUsedInv res.2 ∧
        c.q ≤ 4 * mOff + 12 * mOn + 13 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → GdhVMInv S mOn mOff maxB vs →
          kEntry.secIKA0.length ≤ maxB → kEntry.ikAPk.length ≤ maxB →
          bEntry.spkSk.length ≤ maxB → bEntry.spkPk.length ≤ maxB →
          bEntry.pqspkSk.length ≤ maxB → bEntry.pqspkPk.length ≤ maxB →
          (∀ oe, isOpk = true → oEntry? = some oe → oe.opkSk.length ≤ maxB ∧ oe.opkPk.length ≤ maxB) →
          hdrBytesLe maxB hdr →
          GdhVMInv S (mOn + 1) mOff maxB res.2 ∧ respBytesLe maxB res.1 ∧
          CostLe c (4 * mOff + 12 * mOn + 13)
            ((8 * mOn + 13) * primUnitStep (cS + 2) maxB + (mOff + mOn) * (6960 * cS + 300) + 130 * mOn + 660)
            ((8 * mOn + 13) * primUnitBulk cB maxB + (mOff + mOn) * (6960 * cB + 18 * maxB) + 8 * mOn * maxB + 224)
            ((8 * mOn + 13) * primUnitHeap (cH + 3) maxB + (mOff + mOn) * (6960 * cH + 324) + 134 * mOn + 750))) := by
  have hFuel1 : 1 ≤ fuel := Nat.le_trans (by decide : 1 ≤ 5) (Nat.le_trans (Nat.le_add_left 5 _) hFuel)
  have closeNone : ∀ {eN : FEnv} {cAcc : FCost}, eN 0 = gdhVMStateToFVal vs →
      cAcc.q ≤ 4 * mOff + 12 * mOn + 13 →
      (∀ {maxB}, EmitShort emitPrim → GdhVMInv S mOn mOff maxB vs →
        kEntry.secIKA0.length ≤ maxB → kEntry.ikAPk.length ≤ maxB →
        bEntry.spkSk.length ≤ maxB → bEntry.spkPk.length ≤ maxB →
        bEntry.pqspkSk.length ≤ maxB → bEntry.pqspkPk.length ≤ maxB →
        (∀ oe, isOpk = true → oEntry? = some oe → oe.opkSk.length ≤ maxB ∧ oe.opkPk.length ≤ maxB) →
        hdrBytesLe maxB hdr → ∀ {cN}, CostLe cN 0 6 0 12 →
        CostLe (cAcc + cN) (4 * mOff + 12 * mOn + 13)
          ((8 * mOn + 13) * primUnitStep (cS + 2) maxB + (mOff + mOn) * (6960 * cS + 300) + 130 * mOn + 660)
          ((8 * mOn + 13) * primUnitBulk cB maxB + (mOff + mOn) * (6960 * cB + 18 * maxB) + 8 * mOn * maxB + 224)
          ((8 * mOn + 13) * primUnitHeap (cH + 3) maxB + (mOff + mOn) * (6960 * cH + 324) + 134 * mOn + 750)) →
      EvalOk oracleSem (gdhFProg cfg S b) fuel (mkGdhNone 0 0 22 23) eN (pure (.noneResp, vs))
        (fun res e' cN =>
          e' 0 = .tuple [gdhVMStateToFVal res.2, keyIndRespToFVal res.1] ∧
          GdhVMStructInv S (mOn + 1) mOff res.2 ∧ GdhRespUsedInv res.2 ∧
          (cAcc + cN).q ≤ 4 * mOff + 12 * mOn + 13 ∧
          (∀ {maxB : Nat}, EmitShort emitPrim → GdhVMInv S mOn mOff maxB vs →
            kEntry.secIKA0.length ≤ maxB → kEntry.ikAPk.length ≤ maxB →
            bEntry.spkSk.length ≤ maxB → bEntry.spkPk.length ≤ maxB →
            bEntry.pqspkSk.length ≤ maxB → bEntry.pqspkPk.length ≤ maxB →
            (∀ oe, isOpk = true → oEntry? = some oe → oe.opkSk.length ≤ maxB ∧ oe.opkPk.length ≤ maxB) →
            hdrBytesLe maxB hdr →
            GdhVMInv S (mOn + 1) mOff maxB res.2 ∧ respBytesLe maxB res.1 ∧
            CostLe (cAcc + cN) (4 * mOff + 12 * mOn + 13)
              ((8 * mOn + 13) * primUnitStep (cS + 2) maxB + (mOff + mOn) * (6960 * cS + 300) + 130 * mOn + 660)
              ((8 * mOn + 13) * primUnitBulk cB maxB + (mOff + mOn) * (6960 * cB + 18 * maxB) + 8 * mOn * maxB + 224)
              ((8 * mOn + 13) * primUnitHeap (cH + 3) maxB + (mOff + mOn) * (6960 * cH + 324) + 134 * mOn + 750))) := by
    intro eN cAcc heN0 hqAcc hCAcc
    rcases eval_mkGdhNone (t1 := 22) (t2 := 23) (by decide) (by decide) (by decide) heN0 with
      ⟨e', cN, hBlk, he'0, hcN⟩
    refine EvalOk.of_evalPureBlock hBlk ⟨he'0, hSt.mono (Nat.le_succ _) (Nat.le_refl _), hRU,
      by simpa only [fcost_add_q, Nat.eq_zero_of_le_zero hcN.1, Nat.add_zero] using hqAcc, ?_⟩
    intro maxB hES hInv h1' h2' h3' h4' h5' h6' h7' hHdr
    exact ⟨hInv.mono (Nat.le_succ _) (Nat.le_refl _), trivial,
      hCAcc hES hInv h1' h2' h3' h4' h5' h6' h7' hHdr hcN⟩
  dsimp only [acceptCryptoStmt, seqList]
  refine evalOk_seq_post (eval_call_prim (oracleSem := oracleSem) hO hC cfg S b
    (.isCanonical hdr.ekAPk) hFuel1 rfl (by simp only [List.map_cons, List.map_nil, primQueryArgs, h7])) ?_
  intro cEk e1 cCan ⟨he1, _, hqCan, hCCan⟩
  have h1C : ∀ {maxB}, 2 ^ 17 ≤ maxB → hdrBytesLe maxB hdr →
      CostLe (cCan + { steps := 1 }) 1 (primUnitStep (cS + 2) maxB + 4)
        (primUnitBulk cB maxB) (primUnitHeap (cH + 3) maxB) := fun hB hHdr =>
    ((hCCan hB (primCap_isCanonical_le hHdr.2.1)).add CostLe.of_step1).mono (by rw [Nat.add_zero])
      (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (by decide) _)
      (by rw [Nat.add_zero]) (by rw [Nat.add_zero])
  have hqLe13 : ∀ k, k ≤ 5 → k ≤ 4 * mOff + 12 * mOn + 13 := fun k hk =>
    Nat.le_trans hk (Nat.le_trans (by decide : 5 ≤ 13) (Nat.le_add_left _ _))
  cases cEk with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    refine EvalOk.ifTrue_false (by simp only [he1, Function.update_apply, ↓reduceIte, primAnsToFVal]) ?_
    refine (closeNone (cAcc := cCan + { steps := 1 })
      (by simp only [he1, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h0])
      (by simpa only [fcost_add_q, Nat.add_zero] using hqLe13 _ (Nat.le_trans hqCan (by decide)))
      (fun {_} _ hInv _ _ _ _ _ _ _ hHdr {_} hcN => by
        have hComb := acceptCrypto_cost_combine (mOn := mOn) (mOff := mOff) (cS := cS) (cB := cB) (cH := cH)
          (h1C hInv.maxBGe hHdr) (costLe_zero_any _ _ _ _) (costLe_zero_any _ _ _ _)
          (costLe_zero_any _ _ _ _) (costLe_zero_any _ _ _ _)
          (costLe_none_to hcN _ _ _ _ (Nat.le_trans (by decide) (Nat.le_add_left _ _))
            (Nat.le_trans (by decide) (Nat.le_add_left _ _)))
        exact costLe_of_eq (by simp only [FCost.add_zero_left, FCost.add_assoc]) hComb)).conseq rfl ?_
    intro res e' cN h; simpa only [FCost.add_assoc] using h
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine EvalOk.ifTrue_true (by simp only [he1, Function.update_apply, ↓reduceIte, primAnsToFVal]) ?_
    refine EvalOk.peel_prefix (n := 2) (cPre := { steps := 34, heap := 36 }) rfl ?_
    refine evalOk_seq_post (eval_call_prim (oracleSem := oracleSem) hO hC cfg S b
      (.x25519 (List.replicate 32 0) hdr.ikAPk) hFuel1 rfl
      (by simp only [List.map_cons, List.map_nil, primQueryArgs, he1, Function.update_apply,
            Nat.reduceEqDiff, ↓reduceIte, h6])) ?_
    intro zIk e3 cIk ⟨he3, _, hqIk, hCIk⟩
    refine EvalOk.peel_prefix (n := 2)
      (env' := Function.update (Function.update e3 13 (.bool (decide (zIk = List.replicate 32 0))))
        13 (.bool !decide (zIk = List.replicate 32 0)))
      (cPre := { steps := 2, bulk := min zIk.length 32, heap := 4 })
      (by have h312 : e3 12 = .bytes zIk := by simp only [he3, Function.update_apply, ↓reduceIte, primAnsToFVal]
          have h315 : e3 15 = .bytes (List.replicate 32 0) := by simp only [he3, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
          simp only [evalPurePrefix, evalPureBlock, evalPureAtom, h312, h315, List.length_replicate,
            Function.update_apply, ↓reduceIte, fcost_add_bytesEq_not]; rfl) ?_
    have h2C : ∀ {maxB}, 2 ^ 17 ≤ maxB → hdrBytesLe maxB hdr →
        CostLe ({ steps := 34, heap := 36 } + (cIk + ({ steps := 2, bulk := min zIk.length 32, heap := 4 } + { steps := 1 })))
          1 (primUnitStep (cS + 2) maxB + 42) (primUnitBulk cB maxB + 32) (primUnitHeap (cH + 3) maxB + 40) := by
      intro maxB hB hHdr
      have hZ : (List.replicate 32 (0 : UInt8)).length ≤ maxB := by
        rw [List.length_replicate]; exact len32_le_maxB (Nat.le_refl _) hB
      have hB' : CostLe ({ steps := 2, bulk := min zIk.length 32, heap := 4 } + { steps := 1 } : FCost) 0 3 32 4 :=
        ⟨Nat.le_refl _, Nat.le_refl _, by simp only [HAdd.hAdd, Add.add, FCost.add]; exact Nat.min_le_right _ _, Nat.le_refl _⟩
      exact ((CostLe.of_sh 34 36).add ((hCIk hB (primCap_x25519_le hZ hHdr.1)).add hB')).poly_mono
        [primUnitStep (cS + 2) maxB, primUnitBulk cB maxB, primUnitHeap (cH + 3) maxB]
        (q1 := 0 + (1 + 0)) (q2 := 1) (s1 := 34 + (nv 0 + 4 + 3)) (s2 := nv 0 + 42)
        (b1 := 0 + (nv 1 + 32)) (b2 := nv 1 + 32) (h1 := 36 + (nv 2 + 4)) (h2 := nv 2 + 40)
    cases hEqIk : decide (zIk = List.replicate 32 0) with
    | true =>
      simp only [↓reduceIte]
      refine EvalOk.ifTrue_false (by simp only [Function.update_apply, ↓reduceIte, Bool.not_true]) ?_
      refine (closeNone (cAcc := (cCan + { steps := 1 }) + ({ steps := 34, heap := 36 } + (cIk + ({ steps := 2, bulk := min zIk.length 32, heap := 4 } + { steps := 1 }))))
        (by simp only [he3, he1, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h0])
        (by simp only [fcost_add_q, Nat.zero_add, Nat.add_zero]
            exact hqLe13 _ (Nat.le_trans (Nat.add_le_add hqCan hqIk) (by decide)))
        (fun {_} _ hInv _ _ _ _ _ _ _ hHdr {_} hcN => by
          have hComb := acceptCrypto_cost_combine (mOn := mOn) (mOff := mOff) (cS := cS) (cB := cB) (cH := cH)
            (h1C hInv.maxBGe hHdr) (h2C hInv.maxBGe hHdr) (costLe_zero_any _ _ _ _)
            (costLe_zero_any _ _ _ _) (costLe_zero_any _ _ _ _)
            (costLe_none_to hcN _ _ _ _ (Nat.le_trans (by decide) (Nat.le_add_left _ _))
              (Nat.le_trans (by decide) (Nat.le_add_left _ _)))
          exact costLe_of_eq (by simp only [FCost.add_zero_left, FCost.add_assoc]) hComb)).conseq rfl ?_
      intro res e' cN h; simpa only [FCost.add_assoc] using h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine EvalOk.ifTrue_true (by simp only [Function.update_apply, ↓reduceIte, Bool.not_false]) ?_
      refine evalOk_seq_post (eval_call_prim (oracleSem := oracleSem) hO hC cfg S b
        (.x25519 (List.replicate 32 0) hdr.ekAPk) hFuel1 rfl
        (by simp only [List.map_cons, List.map_nil, primQueryArgs, he3, he1,
              Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h7])) ?_
      intro zEk e5 cEk0 ⟨he5, _, hqEk, hCEk⟩
      refine EvalOk.peel_prefix (n := 2)
        (env' := Function.update (Function.update e5 13 (.bool (decide (zEk = List.replicate 32 0))))
          13 (.bool !decide (zEk = List.replicate 32 0)))
        (cPre := { steps := 2, bulk := min zEk.length 32, heap := 4 })
        (by have h512 : e5 12 = .bytes zEk := by simp only [he5, Function.update_apply, ↓reduceIte, primAnsToFVal]
            have h515 : e5 15 = .bytes (List.replicate 32 0) := by simp only [he5, he3, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
            simp only [evalPurePrefix, evalPureBlock, evalPureAtom, h512, h515, List.length_replicate,
              Function.update_apply, ↓reduceIte, fcost_add_bytesEq_not]; rfl) ?_
      have h3C : ∀ {maxB}, 2 ^ 17 ≤ maxB → hdrBytesLe maxB hdr →
          CostLe (cEk0 + ({ steps := 2, bulk := min zEk.length 32, heap := 4 } + { steps := 1 }))
            1 (primUnitStep (cS + 2) maxB + 8) (primUnitBulk cB maxB + 32) (primUnitHeap (cH + 3) maxB + 4) := by
        intro maxB hB hHdr
        have hZ : (List.replicate 32 (0 : UInt8)).length ≤ maxB := by
          rw [List.length_replicate]; exact len32_le_maxB (Nat.le_refl _) hB
        have hB' : CostLe ({ steps := 2, bulk := min zEk.length 32, heap := 4 } + { steps := 1 } : FCost) 0 3 32 4 :=
          ⟨Nat.le_refl _, Nat.le_refl _, by simp only [HAdd.hAdd, Add.add, FCost.add]; exact Nat.min_le_right _ _, Nat.le_refl _⟩
        exact ((hCEk hB (primCap_x25519_le hZ hHdr.2.1)).add hB').poly_mono
          [primUnitStep (cS + 2) maxB, primUnitBulk cB maxB, primUnitHeap (cH + 3) maxB]
          (q1 := 1 + 0) (q2 := 1) (s1 := nv 0 + 4 + 3) (s2 := nv 0 + 8)
          (b1 := nv 1 + 32) (b2 := nv 1 + 32) (h1 := nv 2 + 4) (h2 := nv 2 + 4)
      cases hEqEk : decide (zEk = List.replicate 32 0) with
      | true =>
        simp only [↓reduceIte]
        refine EvalOk.ifTrue_false (by simp only [Function.update_apply, ↓reduceIte, Bool.not_true]) ?_
        refine (closeNone (cAcc := (cCan + { steps := 1 }) + (({ steps := 34, heap := 36 } + (cIk + ({ steps := 2, bulk := min zIk.length 32, heap := 4 } + { steps := 1 }))) +
            (cEk0 + ({ steps := 2, bulk := min zEk.length 32, heap := 4 } + { steps := 1 }))))
          (by simp only [he5, he3, he1, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h0])
          (by simp only [fcost_add_q, Nat.zero_add, Nat.add_zero]
              exact hqLe13 _ (Nat.le_trans (Nat.add_le_add hqCan (Nat.add_le_add hqIk hqEk)) (by decide)))
          (fun {_} _ hInv _ _ _ _ _ _ _ hHdr {_} hcN => by
            have hComb := acceptCrypto_cost_combine (mOn := mOn) (mOff := mOff) (cS := cS) (cB := cB) (cH := cH)
              (h1C hInv.maxBGe hHdr) (h2C hInv.maxBGe hHdr) (h3C hInv.maxBGe hHdr)
              (costLe_zero_any _ _ _ _) (costLe_zero_any _ _ _ _)
              (costLe_none_to hcN _ _ _ _ (Nat.le_trans (by decide) (Nat.le_add_left _ _))
                (Nat.le_trans (by decide) (Nat.le_add_left _ _)))
            exact costLe_of_eq (by simp only [FCost.add_zero_left, FCost.add_assoc]) hComb)).conseq rfl ?_
        intro res e' cN h; simpa only [FCost.add_assoc] using h
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine EvalOk.ifTrue_true (by simp only [Function.update_apply, ↓reduceIte, Bool.not_false]) ?_
        have hLit : evalPureBlock (.constBytesLit 21 [])
            (Function.update (Function.update e5 13 (.bool false)) 13 (.bool true)) =
            some (Function.update (Function.update (Function.update e5 13 (.bool false)) 13 (.bool true))
              21 (.bytes []), { steps := 1, heap := 2 }) := by
          simp only [evalPureBlock, evalPureAtom, List.length_nil]
        refine EvalOk.seq_pureBlock (by simpa only [hEqEk, Bool.not_false] using hLit) ?_
        refine EvalOk.conseq (comp :=
            (if isOpk then
              if !cfg.opkMode then do
                let oe := oEntry?.getD ⟨[], [], false⟩
                let d4 ← emitPrim (.x25519 oe.opkSk hdr.ekAPk)
                pure (d4, !decide (d4 = List.replicate 32 0))
              else pure ([], true)
            else pure ([], true)) >>= fun dh4Res => do
              if !dh4Res.2 then pure (.noneResp, vs)
              else
                let ss? ← emitPrim (.kemDecaps bEntry.pqspkSk hdr.kemCt)
                match ss? with
                | none => pure (.noneResp, vs)
                | some ss =>
                  gdhAcceptFinishSpec emitPrim emitDdh cfg.opkMode vs isOpk k j thirdVal sid
                    kEntry bEntry oEntry? hdr ss dh4Res.1 senderHonest)
          ?_ (by
            cases isOpk with
            | false => simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
            | true =>
              cases cfg.opkMode with
              | true => simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind]
              | false => simp only [Bool.not_false, ↓reduceIte, bind_assoc, pure_bind])
          (fun _ _ _ h => h)
        refine evalOk_seq_post (eval_acceptDh4Check (oracleSem := oracleSem) hO hC cfg S b isOpk k j
          thirdVal oEntry? hdr.ekAPk hFuel1
          (env := Function.update (Function.update (Function.update e5 13 (.bool false)) 13 (.bool true)) 21 (.bytes []))
          (by simp only [he5, he3, he1, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h1])
          (by simp only [he5, he3, he1, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h7])
          (by simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte])
          (by simp only [he5, he3, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte])
          (fun h => by rcases hOVal h with ⟨oe, hOe, hvO⟩; exact ⟨oe, hOe, by simp only [he5, he3, he1, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h20, hvO]⟩)
          (by simp only [Function.update_apply, ↓reduceIte])) ?_
        intro ⟨dh4Check, dh4Ok⟩ e7 cD4 ⟨h713, h721, h7Pres, hqD4, hCD4⟩
        have h7Env : ∀ v, v ≠ 12 → v ≠ 13 → v ≠ 14 → v ≠ 15 → v ≠ 21 → e7 v = env v :=
          fun v h12' h13' h14' h15' h21' => by
            rw [h7Pres v h12' h13' h14' h21']
            simp only [he5, he3, he1, Function.update_apply, h12', h13', h15', h21', ↓reduceIte]
        have h4C : ∀ {maxB}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → hdrBytesLe maxB hdr →
            (∀ oe, isOpk = true → oEntry? = some oe → oe.opkSk.length ≤ maxB) →
            dh4Check.length ≤ maxB ∧
            CostLe ({ steps := 1, heap := 2 } + (cD4 + { steps := 1 })) 1
              (primUnitStep (cS + 2) maxB + 14) (primUnitBulk cB maxB + 32)
              (primUnitHeap (cH + 3) maxB + 12) := by
          intro maxB hES hB hHdr hOeSk
          rcases hCD4 hES hB hHdr.2.1 hOeSk with ⟨hLen, hCD4'⟩
          exact ⟨hLen, ((CostLe.of_sh 1 2).add (hCD4'.add CostLe.of_step1)).poly_mono
            [primUnitStep (cS + 2) maxB, primUnitBulk cB maxB, primUnitHeap (cH + 3) maxB]
            (q1 := 0 + (1 + 0)) (q2 := 1) (s1 := 1 + (nv 0 + 12 + 1)) (s2 := nv 0 + 14)
            (b1 := 0 + (nv 1 + 32 + 0)) (b2 := nv 1 + 32) (h1 := 2 + (nv 2 + 10 + 0)) (h2 := nv 2 + 12)⟩
        cases dh4Ok with
        | false =>
          simp only [Bool.not_false, ↓reduceIte]
          refine EvalOk.ifTrue_false h713 ?_
          refine (closeNone (cAcc := (cCan + { steps := 1 }) + (({ steps := 34, heap := 36 } + (cIk + ({ steps := 2, bulk := min zIk.length 32, heap := 4 } + { steps := 1 }))) +
              ((cEk0 + ({ steps := 2, bulk := min zEk.length 32, heap := 4 } + { steps := 1 })) + ({ steps := 1, heap := 2 } + (cD4 + { steps := 1 })))))
            (by rw [h7Env 0 (by decide) (by decide) (by decide) (by decide) (by decide), h0])
            (by simp only [fcost_add_q, Nat.zero_add, Nat.add_zero]
                exact hqLe13 _ (Nat.le_trans (Nat.add_le_add hqCan (Nat.add_le_add hqIk (Nat.add_le_add hqEk hqD4))) (by decide)))
            (fun {_} hES hInv _ _ _ _ _ _ hOeB hHdr {_} hcN => by
              have hComb := acceptCrypto_cost_combine (mOn := mOn) (mOff := mOff) (cS := cS) (cB := cB) (cH := cH)
                (h1C hInv.maxBGe hHdr) (h2C hInv.maxBGe hHdr) (h3C hInv.maxBGe hHdr)
                (h4C hES hInv.maxBGe hHdr (fun oe hI hO => (hOeB oe hI hO).1)).2 (costLe_zero_any _ _ _ _)
                (costLe_none_to hcN _ _ _ _ (Nat.le_trans (by decide) (Nat.le_add_left _ _))
                  (Nat.le_trans (by decide) (Nat.le_add_left _ _)))
              exact costLe_of_eq (by simp only [FCost.add_zero_left, FCost.add_assoc]) hComb)).conseq rfl ?_
          intro res e' cN h; simpa only [FCost.add_assoc] using h
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          refine EvalOk.ifTrue_true h713 ?_
          have hGPq : evalPureBlock (.getField 14 19 4) e7 =
              some (Function.update e7 14 (.bytes bEntry.pqspkSk), { steps := 1 }) := by
            have h719 : e7 19 = spkEntryToFVal (k.val, j.val) bEntry := by
              rw [h7Env 19 (by decide) (by decide) (by decide) (by decide) (by decide), h19]
            simp only [evalPureBlock, evalPureAtom, h719, spkEntryToFVal,
              List.getElem?_cons_zero, List.getElem?_cons_succ]; rfl
          refine EvalOk.seq_pureBlock hGPq ?_
          refine evalOk_seq_post (eval_call_prim (oracleSem := oracleSem) hO hC cfg S b
            (.kemDecaps bEntry.pqspkSk hdr.kemCt) hFuel1 rfl
            (by simp only [List.map_cons, List.map_nil, primQueryArgs, Function.update_apply,
                  Nat.reduceEqDiff, ↓reduceIte]; rw [h7Env 16 (by decide) (by decide) (by decide) (by decide) (by decide), h16])) ?_
          intro ss? e8 cKem ⟨he8, hKemSupp, hqKem, hCKem⟩
          have hTagKem := eval_optIsSome_prefix FVal.bytes ss? 14 22 13 11
            (.ifTrue 13 (seqList [.getPay 22 22, .mkTuple 23 [2, 3, 4, 18, 19, 20, 5, 22, 21, 17],
              .call 0 idGdhAcceptFinish [0, 1, 23]]) (mkGdhNone 0 0 22 23)) (e := e8)
            (by simp only [he8, Function.update_apply, ↓reduceIte, primAnsToFVal])
            (by simp only [he8, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
                rw [h7Env 11 (by decide) (by decide) (by decide) (by decide) (by decide), h11])
            (by decide)
          refine EvalOk.peel_prefix hTagKem ?_
          have h5C : ∀ {maxB}, 2 ^ 17 ≤ maxB → bEntry.pqspkSk.length ≤ maxB → hdrBytesLe maxB hdr →
              CostLe ({ steps := 1 } + (cKem + ({ steps := 2, heap := 4 } + { steps := 1 }))) 1
                (primUnitStep (cS + 2) maxB + 8) (primUnitBulk cB maxB) (primUnitHeap (cH + 3) maxB + 4) := fun {maxB} hB hPqSk hHdr =>
            (CostLe.of_step1.add ((hCKem hB (primCap_kemDecaps_le hPqSk hHdr.2.2)).add
              ((CostLe.of_sh 2 4).add CostLe.of_step1))).poly_mono
              [primUnitStep (cS + 2) maxB, primUnitBulk cB maxB, primUnitHeap (cH + 3) maxB]
              (q1 := 0 + (1 + (0 + 0))) (q2 := 1) (s1 := 1 + (nv 0 + 4 + (2 + 1))) (s2 := nv 0 + 8)
              (b1 := 0 + (nv 1 + (0 + 0))) (b2 := nv 1) (h1 := 0 + (nv 2 + (4 + 0))) (h2 := nv 2 + 4)
          cases ss? with
          | none =>
            refine EvalOk.ifTrue_false (by simp only [Function.update_apply, ↓reduceIte, Option.isSome_none]) ?_
            refine (closeNone (cAcc := (cCan + { steps := 1 }) + (({ steps := 34, heap := 36 } + (cIk + ({ steps := 2, bulk := min zIk.length 32, heap := 4 } + { steps := 1 }))) +
                ((cEk0 + ({ steps := 2, bulk := min zEk.length 32, heap := 4 } + { steps := 1 })) + (({ steps := 1, heap := 2 } + (cD4 + { steps := 1 })) +
                ({ steps := 1 } + (cKem + ({ steps := 2, heap := 4 } + { steps := 1 })))))))
              (by simp only [he8, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
                  rw [h7Env 0 (by decide) (by decide) (by decide) (by decide) (by decide), h0])
              (by simp only [fcost_add_q, Nat.zero_add, Nat.add_zero]
                  exact hqLe13 _ (Nat.le_trans (Nat.add_le_add hqCan (Nat.add_le_add hqIk (Nat.add_le_add hqEk (Nat.add_le_add hqD4 hqKem)))) (by decide)))
              (fun {_} hES hInv _ _ _ _ hPqSk _ hOeB hHdr {_} hcN => by
                have hComb := acceptCrypto_cost_combine (mOn := mOn) (mOff := mOff) (cS := cS) (cB := cB) (cH := cH)
                  (h1C hInv.maxBGe hHdr) (h2C hInv.maxBGe hHdr) (h3C hInv.maxBGe hHdr)
                  (h4C hES hInv.maxBGe hHdr (fun oe hI hO => (hOeB oe hI hO).1)).2 (h5C hInv.maxBGe hPqSk hHdr)
                  (costLe_none_to hcN _ _ _ _ (Nat.le_trans (by decide) (Nat.le_add_left _ _))
                    (Nat.le_trans (by decide) (Nat.le_add_left _ _)))
                exact costLe_of_eq (by simp only [FCost.add_assoc]) hComb)).conseq rfl ?_
            intro res e' cN h; simpa only [FCost.add_assoc] using h
          | some ss =>
            refine EvalOk.ifTrue_true (by simp only [Function.update_apply, ↓reduceIte, Option.isSome_some]) ?_
            let e9 := Function.update (Function.update e8 14 (.nat 1)) 13 (.bool true)
            have hPack : evalPurePrefix 2 (seqList [.getPay 22 22,
                .mkTuple 23 [2, 3, 4, 18, 19, 20, 5, 22, 21, 17],
                .call 0 idGdhAcceptFinish [0, 1, 23]]) e9 {} =
                some (.call 0 idGdhAcceptFinish [0, 1, 23],
                  Function.update (Function.update e9 22 (.bytes ss)) 23
                    (.tuple [.nat k.val, .nat j.val, .nat thirdVal, prinEntryToFVal k.val kEntry,
                      spkEntryToFVal (k.val, j.val) bEntry, vO, handshakeHdrToFVal hdr,
                      .bytes ss, .bytes dh4Check, .bool senderHonest]),
                  { steps := 12, heap := 12 }) := by
              have h922 : e9 22 = optToFVal FVal.bytes (some ss) := by
                simp only [e9, he8, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, primAnsToFVal]
              have h9Pres : ∀ v, v ≠ 12 → v ≠ 13 → v ≠ 14 → v ≠ 15 → v ≠ 21 → v ≠ 22 → e9 v = env v :=
                fun v h12' h13' h14' h15' h21' h22' => by
                  simp only [e9, he8, Function.update_apply, h13', h14', h22', ↓reduceIte]
                  exact h7Env v h12' h13' h14' h15' h21'
              have h92 : e9 2 = .nat k.val := by rw [h9Pres 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h2]
              have h93 : e9 3 = .nat j.val := by rw [h9Pres 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h3]
              have h94 : e9 4 = .nat thirdVal := by rw [h9Pres 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h4]
              have h95 : e9 5 = handshakeHdrToFVal hdr := by rw [h9Pres 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h5]
              have h917 : e9 17 = .bool senderHonest := by rw [h9Pres 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h17]
              have h918 : e9 18 = prinEntryToFVal k.val kEntry := by rw [h9Pres 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h18]
              have h919 : e9 19 = spkEntryToFVal (k.val, j.val) bEntry := by rw [h9Pres 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h19]
              have h920 : e9 20 = vO := by rw [h9Pres 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h20]
              have h921 : e9 21 = .bytes dh4Check := by
                simp only [e9, he8, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h721]
              simp only [seqList, evalPurePrefix, evalPureBlock, evalPureAtom, h922, optToFVal,
                List.map_cons, List.map_nil, List.length_cons, List.length_nil,
                Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h92, h93, h94, h95, h917,
                h918, h919, h920, h921, HAdd.hAdd, Add.add, FCost.add]
            refine EvalOk.peel_prefix (by simpa only [Option.isSome_some, ↓reduceIte] using hPack) ?_
            obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, (Nat.sub_add_cancel hFuel1).symm⟩
            have hFuelFin : mOff + mOn + 4 ≤ fuel' := Nat.le_of_succ_le_succ hFuel
            refine EvalOk.call (gdhFProg_get_acceptFinish cfg S b) rfl ?_
            have hArgs : ([0, 1, 23].map (Function.update (Function.update e9 22 (.bytes ss)) 23
                (.tuple [.nat k.val, .nat j.val, .nat thirdVal, prinEntryToFVal k.val kEntry,
                  spkEntryToFVal (k.val, j.val) bEntry, vO, handshakeHdrToFVal hdr,
                  .bytes ss, .bytes dh4Check, .bool senderHonest]))) =
                [gdhVMStateToFVal vs, .bool isOpk,
                  .tuple [.nat k.val, .nat j.val, .nat thirdVal, prinEntryToFVal k.val kEntry,
                    spkEntryToFVal (k.val, j.val) bEntry, vO, handshakeHdrToFVal hdr,
                    .bytes ss, .bytes dh4Check, .bool senderHonest]] := by
              have h0' : e9 0 = gdhVMStateToFVal vs := by
                simp only [e9, he8, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
                rw [h7Env 0 (by decide) (by decide) (by decide) (by decide) (by decide), h0]
              have h1' : e9 1 = .bool isOpk := by
                simp only [e9, he8, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
                rw [h7Env 1 (by decide) (by decide) (by decide) (by decide) (by decide), h1]
              simp only [List.map_cons, List.map_nil, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h0', h1']
            rw [hArgs]
            refine (eval_gdhAcceptFinishFn (oracleSem := oracleSem) hO hC cfg S b vs isOpk k j thirdVal
              sid kEntry bEntry oEntry? vO hdr ss dh4Check senderHonest hSidInfo hOVal hNoSid hSt hRU
              hFuelFin).conseq rfl ?_
            intro res eF cFin ⟨heF0, hStF, hRUF, hqFin, hInvFin⟩
            refine ⟨by simp only [Function.update_apply, ↓reduceIte, heF0], hStF, hRUF, ?_, ?_⟩
            · simp only [fcost_add_q, Nat.zero_add]
              exact Nat.le_trans (Nat.add_le_add hqCan (Nat.add_le_add hqIk (Nat.add_le_add hqEk
                (Nat.add_le_add hqD4 (Nat.add_le_add hqKem hqFin)))))
                (NExpr.le_of_check [mOn, mOff] (1 + (1 + (1 + (1 + (1 + (4 * nv 1 + 12 * nv 0 + 8))))))
                  (4 * nv 1 + 12 * nv 0 + 13) (by decide))
            · intro maxB hES hInv hKSk hKPk hBSk hBPk hBPqSk hBPqPk hOeB hHdr
              have hSsLen : ss.length ≤ maxB :=
                len14_le_maxB (shortAns_kemDecaps_len (hES (.kemDecaps bEntry.pqspkSk hdr.kemCt) (some ss) hKemSupp)) hInv.maxBGe
              rcases h4C hES hInv.maxBGe hHdr (fun oe hI hO => (hOeB oe hI hO).1) with ⟨hDh4Len, h4C'⟩
              rcases hInvFin hES hInv hKSk hKPk hBSk hBPk hBPqPk hOeB hHdr hSsLen hDh4Len with ⟨hInvF, hRespF, hCFin⟩
              refine ⟨hInvF, hRespF, ?_⟩
              have hPre6 : CostLe ({ steps := 12, heap := 12 } + ({ steps := [0, 1, 23].length + 2 } + cFin))
                  (4 * mOff + 12 * mOn + 8)
                  ((8 * mOn + 8) * primUnitStep (cS + 2) maxB + (mOff + mOn) * (6960 * cS + 300) + 130 * mOn + 580)
                  ((8 * mOn + 8) * primUnitBulk cB maxB + (mOff + mOn) * (6960 * cB + 18 * maxB) + 8 * mOn * maxB + 128)
                  ((8 * mOn + 8) * primUnitHeap (cH + 3) maxB + (mOff + mOn) * (6960 * cH + 324) + 134 * mOn + 680) := by
                have hP : CostLe ({ steps := 12, heap := 12 } : FCost) 0 12 0 12 := ⟨by decide, by decide, by decide, by decide⟩
                have hC5 : CostLe ({ steps := [0, 1, 23].length + 2 } : FCost) 0 5 0 0 := ⟨by decide, by decide, by decide, by decide⟩
                refine (hP.add (hC5.add hCFin)).mono (by simp only [Nat.zero_add]; exact Nat.le_refl _) ?_
                  (by simp only [Nat.zero_add]; exact Nat.le_refl _) ?_
                · rw [Nat.add_comm 5, Nat.add_comm 12]; simp only [Nat.add_assoc]
                  exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (by decide) _) _) _
                · rw [Nat.zero_add, Nat.add_comm 12]; simp only [Nat.add_assoc]
                  exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (by decide) _) _) _
              have hComb := acceptCrypto_cost_combine (mOn := mOn) (mOff := mOff) (cS := cS) (cB := cB) (cH := cH)
                (h1C hInv.maxBGe hHdr) (h2C hInv.maxBGe hHdr) (h3C hInv.maxBGe hHdr) h4C'
                (h5C hInv.maxBGe hBPqSk hHdr) hPre6
              exact costLe_of_eq (by simp only [FCost.add_assoc]) hComb

end AcceptCrypto

end

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalAcceptCrypto
