/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigCallWrapEval -- proof-setup: allow-public-import
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPureHelpers
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigRoEval

/-!
# Forgery Extraction Evaluation for `SigProg` (`idSigExtractForgery`)

Defines `sigExtractForgeryTailVal` and `sigExtractForgerySpec`, and proves
`eval_sigExtractForgeryFn` and `eval_call_extractForgery_sig` over `sigFProg`
using sequential length checks and a shared `eval_fgSpkCheck` helper.
-/

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigExtractForgeryEval

public section

open _root_.SignalPqxdh (Bytes PreKeyBundleInput PrimQuery PrincipalEntry QueryBudget
  Setup SigQuery DdhQuery SpkBundleEntry encodeEC encodeKEM primSpec)
open _root_.Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow (optNatMatches)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FCost FEnv FProg FStmt FVar FVal
  OracleHandler evalFStmt mkCalleeEnv)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (bytesPairToFVal idEncodeEC idEncodeKEM
  idPrimSigVerify optToFVal seqList)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib (HandlesSigDdhOracle)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg (cryptoBaseId idFindHonestPrin
  preKeyBundleToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase (EvalOk PrimCostBounded
  evalFStmt_of_evalPureBlock evalPureBlock prinEntryToFVal spkEntryToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPureHelpers (evalFStmt_call_pure
  evalFStmt_ifTrue_pure_false evalFStmt_ifTrue_pure_true)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers (EmitShort
  findHonestPrinSpec primUnitBulk primUnitHeap primUnitStep)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigProg (idSigExtractForgery idSigSpkMinted
  sigExtractForgeryFn sigFProg)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigEvalBase (EnvAgrees envAgrees_mkCalleeEnv
  evalOk_block evalOk_peel linLe_sound ls lv nat_le_ble runBlock_sound sigFProg_get_extractForgery
  sigFProg_get_spkMinted)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigListEval (eval_sigSpkMintedFn
  fcost_add_bulk_eq fcost_add_heap_eq fcost_add_q_eq fcost_add_steps_eq)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigDdhMatchEval (evalOk_seq_k)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigRoEval (evalOk_seq_pureStmt)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigCallWrapEval (eval_call_encodeEC_sig
  eval_call_encodeKEM_sig eval_call_findHonestPrin_sig eval_call_sigVerify_sig)

/-- Pure forgery-selection tail after `findHonestPrin` and the two `sigVerify` checks. -/
@[expose] def sigExtractForgeryTailVal (resolvedPrin? : Option Nat)
    (spks : List ((Nat × Nat) × SpkBundleEntry)) (bundle : PreKeyBundleInput)
    (peer? : Option (Nat × PrincipalEntry)) (v1 v2 : Bool) : Option (Bytes × Bytes) :=
  match peer? with
  | none => none
  | some (k, entry) =>
    if !entry.corrupted && optNatMatches resolvedPrin? k then
      let spkMinted := spks.any (fun e => e.1.1 == k && e.2.spkPk == bundle.spkB)
      if v1 && !spkMinted then
        some (encodeEC bundle.spkB, bundle.spkSig)
      else
        let pqspkMinted := spks.any (fun e => e.1.1 == k && e.2.pqspkPk == bundle.pqspkB)
        if v2 && !pqspkMinted then
          some (encodeKEM bundle.pqspkB, bundle.pqspkSig)
        else
          none
    else
      none

/-- Pure `FunVM` spec of `sigExtractForgeryFn` (`prevForgery = none`, matching active `Sig`
    where `sigHandleFn` freezes once `forgery.isSome`). -/
@[expose] def sigExtractForgerySpec {ι : Type} {W : OracleSpec ι}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (resolvedPrin? : Option Nat) (targetPk : Bytes)
    (ps : List (Nat × PrincipalEntry)) (spks : List ((Nat × Nat) × SpkBundleEntry))
    (bundle : PreKeyBundleInput) : OracleComp (unifSpec + W) (Option (Bytes × Bytes)) := do
  if bundle.ikB.length == 32 && bundle.spkB.length == 32 && bundle.pqspkB.length == 1568 &&
      bundle.spkSig.length == 64 && bundle.pqspkSig.length == 64 then
    let peer? ← findHonestPrinSpec emitPrim ps bundle.ikB
    let v1 ← emitPrim (.sigVerify targetPk (encodeEC bundle.spkB) bundle.spkSig)
    let v2 ← emitPrim (.sigVerify targetPk (encodeKEM bundle.pqspkB) bundle.pqspkSig)
    return sigExtractForgeryTailVal resolvedPrin? spks bundle peer? v1 v2
  else
    return none

private theorem encodeEC_take33 {bs : Bytes} (h : bs.length = 32) :
    (encodeEC bs).take 33 = encodeEC bs := by
  have hLen : (encodeEC bs).length = 33 := by simp only [encodeEC, List.length_cons, h]
  exact List.take_of_length_le (Nat.le_of_eq hLen)

private theorem encodeKEM_take1569 {bs : Bytes} (h : bs.length = 1568) :
    (encodeKEM bs).take 1569 = encodeKEM bs := by
  have hLen : (encodeKEM bs).length = 1569 := by simp only [encodeKEM, List.length_cons, h]
  exact List.take_of_length_le (Nat.le_of_eq hLen)

private theorem sigExtractForgeryTailVal_bytesLe {resolvedPrin? : Option Nat}
    {spks : List ((Nat × Nat) × SpkBundleEntry)} {bundle : PreKeyBundleInput}
    {peer? : Option (Nat × PrincipalEntry)} {v1 v2 : Bool} {maxB : Nat}
    (hMax : 2 ^ 17 ≤ maxB)
    (hSpk : bundle.spkB.length = 32) (hPq : bundle.pqspkB.length = 1568)
    (hSS : bundle.spkSig.length = 64) (hPQS : bundle.pqspkSig.length = 64) :
    ∀ fg, sigExtractForgeryTailVal resolvedPrin? spks bundle peer? v1 v2 = some fg →
      fg.1.length ≤ maxB ∧ fg.2.length ≤ maxB := by
  intro fg hFg
  cases peer? with
  | none => simp [sigExtractForgeryTailVal] at hFg
  | some p =>
    rcases p with ⟨k, entry⟩
    dsimp only [sigExtractForgeryTailVal] at hFg
    split at hFg
    · split at hFg
      · cases hFg
        exact ⟨by simp only [encodeEC, List.length_cons, hSpk]; exact Nat.le_trans (nat_le_ble rfl) hMax,
          by rw [hSS]; exact Nat.le_trans (nat_le_ble rfl) hMax⟩
      · split at hFg
        · cases hFg
          exact ⟨by simp only [encodeKEM, List.length_cons, hPq]; exact Nat.le_trans (nat_le_ble rfl) hMax,
            by rw [hPQS]; exact Nat.le_trans (nat_le_ble rfl) hMax⟩
        · cases hFg
    · cases hFg

private theorem eval_ifLenEqReuse {ι : Type} {W : OracleSpec ι}
    {oracleSem : OracleHandler W} {p : FProg} {fuel : Nat}
    (env : FEnv) (vBytes : FVar) (bs : Bytes) (n : Nat) (acc : Bool)
    (hAcc : env 13 = .bool acc) (hB : env vBytes = .bytes bs) (hN : env 12 = .nat n) :
    ∃ e' c, evalFStmt oracleSem p fuel
      (.ifTrue 13 (seqList [.bytesLen 11 vBytes, .natOp 13 .eq 11 12]) .skip) env =
      pure (some (e', c)) ∧
      e' 13 = .bool (acc && (bs.length == n)) ∧
      (∀ r, r ≠ 11 → r ≠ 13 → e' r = env r) ∧
      c.q = 0 ∧ c.bulk = 0 ∧ c.steps ≤ 4 ∧ c.heap ≤ 6 := by
  cases acc with
  | false =>
    exact ⟨env, { steps := 1 }, evalFStmt_ifTrue_pure_false hAcc (evalFStmt_of_evalPureBlock (s := .skip) fuel rfl),
      by simpa using hAcc, fun _ _ _ => rfl, rfl, rfl, nat_le_ble rfl, nat_le_ble rfl⟩
  | true =>
    have hPre : evalPureBlock (seqList [.bytesLen 11 vBytes, .natOp 13 .eq 11 12]) env =
        some (Function.update (Function.update env 11 (.nat bs.length)) 13
          (.bool (bs.length == n)), { steps := 2, heap := 4 }) := by
      simp only [seqList, evalPureBlock, FunVM.Syntax.evalPureAtom, hB, hN, Function.update,
        FunVM.Syntax.FBinOp.eval, SigEvalBase.decide_eq_beq_nat]
      rfl
    refine ⟨_, _, evalFStmt_ifTrue_pure_true hAcc (evalFStmt_of_evalPureBlock fuel hPre),
      by simp [Function.update], fun r h11 h13 => by simp [Function.update, h11, h13],
      rfl, rfl, nat_le_ble rfl, nat_le_ble rfl⟩

private theorem eval_ifLenEq {ι : Type} {W : OracleSpec ι}
    {oracleSem : OracleHandler W} {p : FProg} {fuel : Nat}
    (env : FEnv) (vBytes : FVar) (bs : Bytes) (n : Nat) (acc : Bool)
    (hAcc : env 13 = .bool acc) (hB : env vBytes = .bytes bs) :
    ∃ e' c, evalFStmt oracleSem p fuel
      (.ifTrue 13 (seqList [.bytesLen 11 vBytes, .constNat 12 n, .natOp 13 .eq 11 12]) .skip) env =
      pure (some (e', c)) ∧
      e' 13 = .bool (acc && (bs.length == n)) ∧
      (∀ r, r ≠ 11 → r ≠ 12 → r ≠ 13 → e' r = env r) ∧
      c.q = 0 ∧ c.bulk = 0 ∧ c.steps ≤ 5 ∧ c.heap ≤ 8 := by
  cases acc with
  | false =>
    exact ⟨env, { steps := 1 }, evalFStmt_ifTrue_pure_false hAcc (evalFStmt_of_evalPureBlock (s := .skip) fuel rfl),
      by simpa using hAcc, fun _ _ _ _ => rfl, rfl, rfl, nat_le_ble rfl, nat_le_ble rfl⟩
  | true =>
    have hPre : evalPureBlock (seqList [.bytesLen 11 vBytes, .constNat 12 n, .natOp 13 .eq 11 12]) env =
        some (Function.update (Function.update (Function.update env 11 (.nat bs.length)) 12 (.nat n))
          13 (.bool (bs.length == n)), { steps := 3, heap := 6 }) := by
      simp only [seqList, evalPureBlock, FunVM.Syntax.evalPureAtom, hB, Function.update,
        FunVM.Syntax.FBinOp.eval, show (11 : Nat) ≠ 12 by decide, SigEvalBase.decide_eq_beq_nat]
      rfl
    refine ⟨_, _, evalFStmt_ifTrue_pure_true hAcc (evalFStmt_of_evalPureBlock fuel hPre),
      by simp [Function.update], fun r h11 h12 h13 => by simp [Function.update, h11, h12, h13],
      rfl, rfl, nat_le_ble rfl, nat_le_ble rfl⟩

private def fgNoneStmt : FStmt := seqList [.constUnit 18, .mkTag 0 0 18]

private def fgSpk2Stmt : FStmt := seqList [
  .constBool 19 true, .call 17 idSigSpkMinted [3, 16, 9, 19], .boolNot 17 17,
  .ifTrue 15 (.mov 15 17) .skip,
  .ifTrue 15 (seqList [.mkTuple 18 [14, 10], .mkTag 0 1 18]) fgNoneStmt ]

private def fgSpk1Stmt : FStmt := seqList [
  .constBool 19 false, .call 17 idSigSpkMinted [3, 16, 7, 19], .boolNot 17 17,
  .ifTrue 13 (.mov 13 17) .skip,
  .ifTrue 13 (seqList [.mkTuple 18 [12, 8], .mkTag 0 1 18]) fgSpk2Stmt ]

private def fgTailStmt : FStmt := seqList [
  .getTag 16 11, .constNat 17 1, .natOp 18 .eq 16 17,
  .ifTrue 18 (seqList [
    .getPay 16 11, .getField 19 16 3, .boolNot 18 19,
    .ifTrue 18 (seqList [
      .getField 16 16 0, .getTag 19 0, .natOp 18 .eq 19 17,
      .ifTrue 18 (seqList [.getPay 19 0, .natOp 18 .eq 16 19]) .skip,
      .ifTrue 18 fgSpk1Stmt fgNoneStmt]) fgNoneStmt]) fgNoneStmt ]

private theorem eval_call_spkMinted_sig {ι : Type} {W : OracleSpec ι}
    {oracleSem : OracleHandler W} (tO : Nat) (S : Setup) (b : QueryBudget) {fuel : Nat}
    (env : FEnv) (vSpks vU vPk vIsPq : FVar)
    (spks : List ((Nat × Nat) × SpkBundleEntry)) (u : Nat) (pk : Bytes) (isPq : Bool)
    (hSpks : env vSpks = .list (spks.map fun e => spkEntryToFVal e.1 e.2))
    (hU : env vU = .nat u) (hPk : env vPk = .bytes pk) (hIsPq : env vIsPq = .bool isPq)
    (hFuel : spks.length ≤ fuel) :
    ∃ c, evalFStmt oracleSem (sigFProg tO S b) (fuel + 1)
      (.call 17 idSigSpkMinted [vSpks, vU, vPk, vIsPq]) env =
      pure (some (Function.update env 17
        (.bool (spks.any fun e => e.1.1 == u && (if isPq then e.2.pqspkPk else e.2.spkPk) == pk)),
        c)) ∧
      c.q = 0 ∧ c.steps ≤ 18 * spks.length + 14 ∧ c.heap ≤ 8 * spks.length + 6 ∧
      (∀ {maxB : Nat}, pk.length ≤ maxB →
        (∀ e ∈ spks, e.2.spkPk.length ≤ maxB ∧ e.2.pqspkPk.length ≤ maxB) →
        c.bulk ≤ spks.length * maxB) := by
  obtain ⟨e0, c0, hB, he0, hq0, hS0, hH0, hBk0⟩ :=
    eval_sigSpkMintedFn (oracleSem := oracleSem) (p := sigFProg tO S b) spks u pk isPq hFuel
  have hCall := evalFStmt_call_pure (sigFProg_get_spkMinted tO S b)
    (args := [vSpks, vU, vPk, vIsPq]) (env := env) (dst := 17) rfl
    (by simp only [List.map, hSpks, hU, hPk, hIsPq]; exact hB)
  exact ⟨_, by rw [he0] at hCall; exact hCall, by simpa only [fcost_add_q_eq, Nat.zero_add] using hq0,
    Nat.le_trans (Nat.add_le_add_left hS0 6) (linLe_sound [spks.length] (6 + (ls 18 0 + 8)) (ls 18 0 + 14) rfl),
    by simpa only [fcost_add_heap_eq, Nat.zero_add] using hH0,
    fun hPkB hSpksB => by simpa only [fcost_add_bulk_eq, Nat.zero_add] using hBk0 hPkB hSpksB⟩

/-- Shared helper for one `idSigSpkMinted` + return-or-fallback check (`fgSpk1Stmt`/`fgSpk2Stmt`). -/
private theorem evalOk_fgSpkCheck {ι : Type} {W : OracleSpec ι}
    {oracleSem : OracleHandler W} (tO : Nat) (S : Setup) (b : QueryBudget) {f : Nat}
    (env : FEnv) (isPq : Bool) (vPk vFlag vMsg vSig : FVar) (sFallback : FStmt)
    (spks : List ((Nat × Nat) × SpkBundleEntry)) (k : Nat) (pk msg sig : Bytes) (flag : Bool)
    (h3 : env 3 = .list (spks.map fun e => spkEntryToFVal e.1 e.2))
    (h16 : env 16 = .nat k) (hPk : env vPk = .bytes pk) (hFlag : env vFlag = .bool flag)
    (hMsg : env vMsg = .bytes msg) (hSig : env vSig = .bytes sig)
    (hNe : vPk ≠ 19 ∧ vFlag ≠ 19 ∧ vFlag ≠ 17 ∧ vMsg ≠ 19 ∧ vMsg ≠ 17 ∧ vMsg ≠ vFlag ∧
      vSig ≠ 19 ∧ vSig ≠ 17 ∧ vSig ≠ vFlag)
    (hFuel : spks.length ≤ f)
    {fbRes : Option (Bytes × Bytes)} {Sfb Hfb : Nat} {Pfb : Nat → Prop} {Bfb : Nat → Nat}
    (hFb : ∀ eF, (∀ r, r ≠ 17 → r ≠ 19 → r ≠ vFlag → eF r = env r) →
      EvalOk oracleSem (sigFProg tO S b) (f + 1) sFallback eF (pure fbRes)
        (fun res e' c => res = fbRes ∧ e' 0 = optToFVal bytesPairToFVal fbRes ∧
          c.q = 0 ∧ c.steps ≤ Sfb ∧ c.heap ≤ Hfb ∧
          (∀ {maxB : Nat}, Pfb maxB →
            (∀ e ∈ spks, e.2.spkPk.length ≤ maxB ∧ e.2.pqspkPk.length ≤ maxB) → c.bulk ≤ Bfb maxB))) :
    let minted := spks.any fun e => e.1.1 == k && (if isPq then e.2.pqspkPk else e.2.spkPk) == pk
    EvalOk oracleSem (sigFProg tO S b) (f + 1)
      (seqList [
        .constBool 19 isPq, .call 17 idSigSpkMinted [3, 16, vPk, 19], .boolNot 17 17,
        .ifTrue vFlag (.mov vFlag 17) .skip,
        .ifTrue vFlag (seqList [.mkTuple 18 [vMsg, vSig], .mkTag 0 1 18]) sFallback ]) env
      (pure (if flag && !minted then some (msg, sig) else fbRes))
      (fun res e' c => res = (if flag && !minted then some (msg, sig) else fbRes) ∧
        e' 0 = optToFVal bytesPairToFVal res ∧
        c.q = 0 ∧ c.steps ≤ 18 * spks.length + max 24 (Sfb + 20) ∧
        c.heap ≤ 8 * spks.length + max 20 (Hfb + 12) ∧
        (∀ {maxB : Nat}, pk.length ≤ maxB → Pfb maxB →
          (∀ e ∈ spks, e.2.spkPk.length ≤ maxB ∧ e.2.pqspkPk.length ≤ maxB) →
          c.bulk ≤ spks.length * maxB + Bfb maxB)) := by
  intro minted
  rcases hNe with ⟨hPk19, hF19, hF17, hM19, hM17, hMF, hS19, hS17, hSF⟩
  dsimp only [seqList]
  have hSt1 : evalPureBlock (.constBool 19 isPq) env =
      some (Function.update env 19 (.bool isPq), { steps := 1, heap := 2 }) := rfl
  refine EvalOk.seq_pureBlock hSt1 ?_
  set e1 := Function.update env 19 (.bool isPq)
  obtain ⟨cM, hM, hqM, hSM, hHM, hBkM⟩ :=
    eval_call_spkMinted_sig (oracleSem := oracleSem) tO S b (fuel := f) e1 3 16 vPk 19
      spks k pk isPq (by simp [e1, h3]) (by simp [e1, h16]) (by simp [e1, hPk19, hPk]) (by simp [e1]) hFuel
  refine evalOk_seq_pureStmt hM ?_
  set e2 := Function.update e1 17 (.bool minted)
  have hNot : evalPureBlock (.boolNot 17 17) e2 =
      some (Function.update e2 17 (.bool (!minted)), { steps := 1, heap := 2 }) := by
    simp only [evalPureBlock, FunVM.Syntax.evalPureAtom, e2, Function.update]; rfl
  refine EvalOk.seq_pureBlock hNot ?_
  set e2' := Function.update e2 17 (.bool (!minted))
  have hUpd : ∃ e3 c3, evalPureBlock (.ifTrue vFlag (.mov vFlag 17) .skip) e2' = some (e3, c3) ∧
      e3 vFlag = .bool (flag && !minted) ∧ (∀ r, r ≠ 17 → r ≠ 19 → r ≠ vFlag → e3 r = env r) ∧
      c3.q = 0 ∧ c3.bulk = 0 ∧ c3.steps ≤ 2 ∧ c3.heap ≤ 2 := by
    cases flag with
    | false =>
      exact ⟨e2', { steps := 1 }, by simp only [evalPureBlock, e2', e2, e1, Function.update, hF17, hF19, hFlag]; rfl,
        by simp [e2', e2, e1, hF17, hF19, hFlag], fun r h17 h19 _ => by simp [e2', e2, e1, h17, h19],
        rfl, rfl, nat_le_ble rfl, nat_le_ble rfl⟩
    | true =>
      exact ⟨Function.update e2' vFlag (.bool (!minted)), { steps := 2 },
        by simp only [evalPureBlock, FunVM.Syntax.evalPureAtom, e2', e2, e1, Function.update, hF17, hF19, hFlag, dite_false, dite_true]; rfl,
        by simp, fun r h17 h19 hF => by simp [e2', e2, e1, h17, h19, hF],
        rfl, rfl, nat_le_ble rfl, nat_le_ble rfl⟩
  rcases hUpd with ⟨e3, c3, hUpdB, h3F, h3Eq, h3Q, h3B, h3S, h3H⟩
  refine EvalOk.seq_pureBlock hUpdB ?_
  cases hCond : (flag && !minted) with
  | true =>
    refine EvalOk.ifTrue_true (by simpa [hCond] using h3F) ?_
    have hRetB : evalPureBlock (seqList [.mkTuple 18 [vMsg, vSig], .mkTag 0 1 18]) e3 =
        some (Function.update (Function.update e3 18 (.tuple [.bytes msg, .bytes sig])) 0
          (.tagged 1 (.tuple [.bytes msg, .bytes sig])), { steps := 4, heap := 7 }) := by
      simp only [seqList, evalPureBlock, FunVM.Syntax.evalPureAtom, List.map,
        h3Eq vMsg hM17 hM19 hMF, hMsg, h3Eq vSig hS17 hS19 hSF, hSig, Function.update]; rfl
    refine EvalOk.of_evalPureBlock hRetB ?_
    simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq,
      hqM, h3Q, h3B, Nat.zero_add, Nat.add_zero]
    exact ⟨trivial, by simp [Function.update, optToFVal, bytesPairToFVal], trivial,
      Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add hSM (Nat.add_le_add_left (Nat.add_le_add_right h3S 5) 1)) 1)
        (Nat.le_trans (linLe_sound [spks.length] (1 + (ls 18 0 + 14 + (1 + (2 + 5)))) (ls 18 0 + 24) rfl)
          (Nat.add_le_add_left (Nat.le_max_left _ _) _)),
      Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add hHM (Nat.add_le_add_left (Nat.add_le_add_right h3H 7) 2)) 2)
        (Nat.le_trans (linLe_sound [spks.length] (2 + (ls 8 0 + 6 + (2 + (2 + 7)))) (ls 8 0 + 20) rfl)
          (Nat.add_le_add_left (Nat.le_max_left _ _) _)),
      fun hPkB _ hSpksB => Nat.le_trans (hBkM hPkB hSpksB) (Nat.le_add_right _ _)⟩
  | false =>
    refine EvalOk.ifTrue_false (by simpa [hCond] using h3F)
      ((hFb e3 h3Eq).conseq rfl fun res eFb cFb ⟨rfl, heFb, hqFb, hSFb, hHFb, hBkFb⟩ => by
        simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq,
          hqM, h3Q, hqFb, h3B, Nat.zero_add, Nat.add_zero]
        exact ⟨rfl, heFb, trivial,
          Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add hSM (Nat.add_le_add_left (Nat.add_le_add h3S (Nat.add_le_add_left hSFb 1)) 1)) 1)
            (Nat.le_trans (linLe_sound [spks.length, Sfb] (1 + (ls 18 0 + 14 + (1 + (2 + (1 + lv 1))))) (ls 18 0 + (lv 1 + 20)) rfl)
              (Nat.add_le_add_left (Nat.le_max_right _ _) _)),
          Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add hHM (Nat.add_le_add_left (Nat.add_le_add h3H hHFb) 2)) 2)
            (Nat.le_trans (linLe_sound [spks.length, Hfb] (2 + (ls 8 0 + 6 + (2 + (2 + lv 1)))) (ls 8 0 + (lv 1 + 12)) rfl)
              (Nat.add_le_add_left (Nat.le_max_right _ _) _)),
          fun hPkB hPfb hSpksB => Nat.add_le_add (hBkM hPkB hSpksB) (hBkFb hPfb hSpksB)⟩)

private theorem evalOk_extractForgeryTail {ι : Type} {W : OracleSpec ι}
    {oracleSem : OracleHandler W} (tO : Nat) (S : Setup) (b : QueryBudget)
    {fuel : Nat} (env : FEnv)
    (resolvedPrin? : Option Nat) (spks : List ((Nat × Nat) × SpkBundleEntry))
    (bundle : PreKeyBundleInput) (peer? : Option (Nat × PrincipalEntry)) (v1 v2 : Bool)
    (hA : EnvAgrees env [(0, optToFVal FVal.nat resolvedPrin?),
      (3, .list (spks.map fun e => spkEntryToFVal e.1 e.2)),
      (7, .bytes bundle.spkB), (8, .bytes bundle.spkSig),
      (9, .bytes bundle.pqspkB), (10, .bytes bundle.pqspkSig),
      (11, optToFVal (fun e => prinEntryToFVal e.1 e.2) peer?),
      (12, .bytes (encodeEC bundle.spkB)), (13, .bool v1),
      (14, .bytes (encodeKEM bundle.pqspkB)), (15, .bool v2)])
    (hFuel : spks.length + 1 ≤ fuel) :
    EvalOk oracleSem (sigFProg tO S b) fuel fgTailStmt env
      (pure (sigExtractForgeryTailVal resolvedPrin? spks bundle peer? v1 v2))
      (fun res e' c => res = sigExtractForgeryTailVal resolvedPrin? spks bundle peer? v1 v2 ∧
        e' 0 = optToFVal bytesPairToFVal res ∧
        c.q = 0 ∧ c.steps ≤ 36 * spks.length + 64 ∧ c.heap ≤ 16 * spks.length + 64 ∧
        (∀ {maxB : Nat}, bundle.spkB.length ≤ maxB → bundle.pqspkB.length ≤ maxB →
          (∀ e ∈ spks, e.2.spkPk.length ≤ maxB ∧ e.2.pqspkPk.length ≤ maxB) →
          c.bulk ≤ 2 * spks.length * maxB)) := by
  obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 1 _) hFuel)
  have hf : spks.length ≤ f := Nat.le_of_succ_le_succ hFuel
  dsimp only [fgTailStmt, seqList]
  cases peer? with
  | none =>
    refine evalOk_peel (n := 3) hA rfl fun e1 hA1 =>
      EvalOk.ifTrue_false (hA1.get 18 rfl) (evalOk_block hA1 rfl rfl fun e2 hA2 => by
        simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq, Nat.zero_add, Nat.add_zero]
        exact ⟨trivial, hA2.get 0 rfl, trivial, Nat.le_trans (nat_le_ble rfl) (Nat.le_add_left _ _),
          Nat.le_trans (nat_le_ble rfl) (Nat.le_add_left _ _), fun _ _ _ => Nat.zero_le _⟩)
  | some p =>
    rcases p with ⟨k, entry⟩
    refine evalOk_peel (n := 3) hA rfl fun e1 hA1 =>
      EvalOk.ifTrue_true (hA1.get 18 rfl) (evalOk_peel (n := 3) hA1 rfl fun e2 hA2 => ?_)
    cases hCorr : entry.corrupted with
    | true =>
      refine EvalOk.ifTrue_false (by rw [hA2.get 18 rfl, hCorr]; rfl) (evalOk_block hA2 rfl rfl fun e3 hA3 => by
        simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq,
          Nat.zero_add, Nat.add_zero, sigExtractForgeryTailVal, hCorr]
        exact ⟨trivial, hA3.get 0 rfl, trivial, Nat.le_trans (nat_le_ble rfl) (Nat.le_add_left _ _),
          Nat.le_trans (nat_le_ble rfl) (Nat.le_add_left _ _), fun _ _ _ => Nat.zero_le _⟩)
    | false =>
      refine EvalOk.ifTrue_true (by rw [hA2.get 18 rfl, hCorr]; rfl) ?_
      suffices h3 : EvalOk oracleSem (sigFProg tO S b) (f + 1)
            (seqList [.getField 16 16 0, .getTag 19 0, .natOp 18 .eq 19 17,
              .ifTrue 18 (seqList [.getPay 19 0, .natOp 18 .eq 16 19]) .skip,
              .ifTrue 18 fgSpk1Stmt fgNoneStmt]) e2
            (pure (sigExtractForgeryTailVal resolvedPrin? spks bundle (some (k, entry)) v1 v2))
            (fun res e' c => res = sigExtractForgeryTailVal resolvedPrin? spks bundle (some (k, entry)) v1 v2 ∧
              e' 0 = optToFVal bytesPairToFVal res ∧
              c.q = 0 ∧ c.steps ≤ 36 * spks.length + 54 ∧ c.heap ≤ 16 * spks.length + 50 ∧
              (∀ {maxB : Nat}, bundle.spkB.length ≤ maxB → bundle.pqspkB.length ≤ maxB →
                (∀ e ∈ spks, e.2.spkPk.length ≤ maxB ∧ e.2.pqspkPk.length ≤ maxB) →
                c.bulk ≤ 2 * spks.length * maxB)) by
        exact h3.conseq rfl fun res e' c ⟨rfl, he', hq, hS, hH, hBk⟩ => by
          simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq,
            Nat.zero_add, Nat.add_zero, hq]
          exact ⟨trivial, he', trivial,
            Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left hS 1) 3) 1) 3)
              (linLe_sound [spks.length] (3 + (1 + (3 + (1 + (ls 36 0 + 54))))) (ls 36 0 + 64) rfl),
            Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left hH 2) 6)
              (linLe_sound [spks.length] (6 + (2 + (ls 16 0 + 50))) (ls 16 0 + 64) rfl), hBk⟩
      have hCont : ∀ {e3} {c3 : FCost},
          EnvAgrees e3 [(3, .list (spks.map fun e => spkEntryToFVal e.1 e.2)),
            (7, .bytes bundle.spkB), (8, .bytes bundle.spkSig),
            (9, .bytes bundle.pqspkB), (10, .bytes bundle.pqspkSig),
            (12, .bytes (encodeEC bundle.spkB)), (13, .bool v1),
            (14, .bytes (encodeKEM bundle.pqspkB)), (15, .bool v2),
            (16, .nat k), (18, .bool (optNatMatches resolvedPrin? k))] →
          c3.q = 0 → c3.bulk = 0 → c3.steps ≤ 6 → c3.heap ≤ 10 →
          EvalOk oracleSem (sigFProg tO S b) (f + 1) (.ifTrue 18 fgSpk1Stmt fgNoneStmt) e3
            (pure (sigExtractForgeryTailVal resolvedPrin? spks bundle (some (k, entry)) v1 v2))
            (fun res e' c => let c' := c3 + c
              res = sigExtractForgeryTailVal resolvedPrin? spks bundle (some (k, entry)) v1 v2 ∧
              e' 0 = optToFVal bytesPairToFVal res ∧
              c'.q = 0 ∧ c'.steps ≤ 36 * spks.length + 54 ∧ c'.heap ≤ 16 * spks.length + 50 ∧
              (∀ {maxB : Nat}, bundle.spkB.length ≤ maxB → bundle.pqspkB.length ≤ maxB →
                (∀ e ∈ spks, e.2.spkPk.length ≤ maxB ∧ e.2.pqspkPk.length ≤ maxB) →
                c'.bulk ≤ 2 * spks.length * maxB)) := fun hA3 hc3q hc3b hc3s hc3h => by
        cases hMatch : optNatMatches resolvedPrin? k with
        | false =>
          refine EvalOk.ifTrue_false (by rw [hA3.get 18 rfl, hMatch])
            (evalOk_block hA3 rfl rfl fun e4 hA4 => by
              simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq,
                hc3q, hc3b, Nat.zero_add, Nat.add_zero, sigExtractForgeryTailVal, hCorr, hMatch]
              exact ⟨trivial, hA4.get 0 rfl, trivial,
                Nat.le_trans (Nat.add_le_add_right hc3s 3) (Nat.le_trans (nat_le_ble rfl) (Nat.le_add_left _ _)),
                Nat.le_trans (Nat.add_le_add_right hc3h 4) (Nat.le_trans (nat_le_ble rfl) (Nat.le_add_left _ _)),
                fun _ _ _ => Nat.zero_le _⟩)
        | true =>
          have hSpk := evalOk_fgSpkCheck (oracleSem := oracleSem) tO S b (f := f) _
            false 7 13 12 8 fgSpk2Stmt spks k bundle.spkB (encodeEC bundle.spkB) bundle.spkSig v1
            (hA3.get 3 rfl) (hA3.get 16 rfl) (hA3.get 7 rfl) (hA3.get 13 rfl) (hA3.get 12 rfl) (hA3.get 8 rfl)
            (by decide) hf
            (fbRes := if v2 && !(spks.any fun e => e.1.1 == k && e.2.pqspkPk == bundle.pqspkB)
              then some (encodeKEM bundle.pqspkB, bundle.pqspkSig) else none)
            (Sfb := 18 * spks.length + 24) (Hfb := 8 * spks.length + 20)
            (Pfb := fun maxB => bundle.pqspkB.length ≤ maxB) (Bfb := fun maxB => spks.length * maxB)
            (fun eFb hFbEq =>
              (evalOk_fgSpkCheck (oracleSem := oracleSem) tO S b (f := f) eFb
                true 9 15 14 10 fgNoneStmt spks k bundle.pqspkB (encodeKEM bundle.pqspkB) bundle.pqspkSig v2
                ((hFbEq 3 (by decide) (by decide) (by decide)).trans (hA3.get 3 rfl))
                ((hFbEq 16 (by decide) (by decide) (by decide)).trans (hA3.get 16 rfl))
                ((hFbEq 9 (by decide) (by decide) (by decide)).trans (hA3.get 9 rfl))
                ((hFbEq 15 (by decide) (by decide) (by decide)).trans (hA3.get 15 rfl))
                ((hFbEq 14 (by decide) (by decide) (by decide)).trans (hA3.get 14 rfl))
                ((hFbEq 10 (by decide) (by decide) (by decide)).trans (hA3.get 10 rfl))
                (by decide) hf (fbRes := none) (Sfb := 2) (Hfb := 4) (Pfb := fun _ => True) (Bfb := fun _ => 0)
                (fun eN _ => evalOk_block (s := fgNoneStmt) (m := []) .nil rfl rfl fun eN' hN' =>
                  ⟨rfl, hN'.get 0 rfl, rfl, Nat.le_refl _, Nat.le_refl _, fun _ _ => Nat.le_refl _⟩)).conseq
                rfl fun res e' c ⟨rfl, he', hq, hS, hH, hBk⟩ =>
                  ⟨rfl, he', hq, by simpa using hS, by simpa using hH, fun hPq hSpks => by simpa using hBk hPq trivial hSpks⟩)
          refine EvalOk.ifTrue_true (by rw [hA3.get 18 rfl, hMatch])
            (hSpk.conseq (by dsimp only [sigExtractForgeryTailVal]; rw [hCorr, hMatch]; rfl)
              fun res e' c ⟨hRes, he', hq, hS, hH, hBk⟩ => by
                simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq,
                  hc3q, hc3b, hq, Nat.zero_add, Nat.add_zero]
                rw [Nat.max_eq_right (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))] at hS hH
                exact ⟨by rw [hRes]; dsimp only [sigExtractForgeryTailVal]; rw [hCorr, hMatch]; rfl, he', trivial,
                  Nat.le_trans (Nat.add_le_add hc3s (Nat.add_le_add_left hS 1))
                    (linLe_sound [spks.length] (6 + (1 + (ls 18 0 + (ls 18 0 + 24 + 20)))) (ls 36 0 + 54) rfl),
                  Nat.le_trans (Nat.add_le_add hc3h hH)
                    (linLe_sound [spks.length] (10 + (ls 8 0 + (ls 8 0 + 20 + 12))) (ls 16 0 + 50) rfl),
                  fun hSpkB hPqB hSpksB => Nat.le_trans (hBk hSpkB hPqB hSpksB)
                    (by rw [← Nat.two_mul, Nat.mul_assoc])⟩)
      dsimp only [seqList]
      cases resolvedPrin? with
      | none =>
        refine evalOk_peel (n := 4) hA2 rfl fun e3 hA3 =>
          hCont (.cons (hA3.get 3 rfl) (.cons (hA3.get 7 rfl) (.cons (hA3.get 8 rfl)
            (.cons (hA3.get 9 rfl) (.cons (hA3.get 10 rfl) (.cons (hA3.get 12 rfl) (.cons (hA3.get 13 rfl)
            (.cons (hA3.get 14 rfl) (.cons (hA3.get 15 rfl) (.cons (hA3.get 16 rfl) (.cons (hA3.get 18 rfl) .nil)))))))))))
            rfl rfl (nat_le_ble rfl) (nat_le_ble rfl)
      | some tp =>
        refine evalOk_peel (n := 4) hA2 rfl fun e3 hA3 =>
          hCont (.cons (hA3.get 3 rfl) (.cons (hA3.get 7 rfl) (.cons (hA3.get 8 rfl)
            (.cons (hA3.get 9 rfl) (.cons (hA3.get 10 rfl) (.cons (hA3.get 12 rfl) (.cons (hA3.get 13 rfl)
            (.cons (hA3.get 14 rfl) (.cons (hA3.get 15 rfl) (.cons (hA3.get 16 rfl)
            (.cons (by rw [hA3.get 18 rfl]; rfl) .nil)))))))))))
            rfl rfl (nat_le_ble rfl) (nat_le_ble rfl)

theorem eval_sigExtractForgeryFn {ι : Type} {W : OracleSpec ι}
    {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
    {emitSig : (q : SigQuery) → OracleComp (unifSpec + W) Bytes}
    {emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool}
    {oracleSem : OracleHandler W}
    {qCostPrim : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost}
    {qCostSig : (q : SigQuery) → Bytes → Nat → Nat → FCost}
    {qCostDdh : (q : DdhQuery) → Bool → Nat → Nat → FCost}
    {cS cB cH : Nat}
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : PrimCostBounded qCostPrim cS cB cH)
    (tO : Nat) (S : Setup) (b : QueryBudget)
    (resolvedPrin? : Option Nat) (targetPk : Bytes)
    (ps : List (Nat × PrincipalEntry)) (spks : List ((Nat × Nat) × SpkBundleEntry))
    (bundle : PreKeyBundleInput) {fuel : Nat}
    (hFuel : max (ps.length + 3) (spks.length + 1) ≤ fuel) :
    EvalOk oracleSem (sigFProg tO S b) fuel sigExtractForgeryFn.body
      (mkCalleeEnv [optToFVal FVal.nat resolvedPrin?, .bytes targetPk,
        .list (ps.map fun e => prinEntryToFVal e.1 e.2),
        .list (spks.map fun e => spkEntryToFVal e.1 e.2),
        preKeyBundleToFVal bundle])
      (sigExtractForgerySpec emitPrim resolvedPrin? targetPk ps spks bundle)
      (fun res e' c => e' 0 = optToFVal bytesPairToFVal res ∧
        c.q ≤ 2 * ps.length + 2 ∧
        (∀ {maxB : Nat}, 2 ^ 17 ≤ maxB →
          ∀ fg, res = some fg → fg.1.length ≤ maxB ∧ fg.2.length ≤ maxB) ∧
        ∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → targetPk.length ≤ maxB →
          (∀ e ∈ ps, e.2.ikAPk.length ≤ maxB) →
          (∀ e ∈ spks, e.2.spkPk.length ≤ maxB ∧ e.2.pqspkPk.length ≤ maxB) →
          c.steps ≤ ps.length * (2 * primUnitStep (cS + 2) maxB + 20) +
              2 * primUnitStep cS maxB + 36 * spks.length + 160 ∧
          c.bulk ≤ ps.length * (2 * primUnitBulk cB maxB + maxB) +
              2 * primUnitBulk cB maxB + 2 * spks.length * maxB + 3240 ∧
          c.heap ≤ ps.length * (2 * primUnitHeap (cH + 3) maxB + 20) +
              2 * primUnitHeap cH maxB + 16 * spks.length + 3360) := by
  dsimp only [sigExtractForgeryFn, seqList]
  refine evalOk_peel (n := 14) (envAgrees_mkCalleeEnv [optToFVal FVal.nat resolvedPrin?, .bytes targetPk,
    .list (ps.map fun e => prinEntryToFVal e.1 e.2),
    .list (spks.map fun e => spkEntryToFVal e.1 e.2),
    preKeyBundleToFVal bundle]) rfl fun e1 hA1 => ?_
  have h1_13 : e1 13 = .bool (bundle.ikB.length == 32) := by
    rw [hA1.get 13 rfl]; rfl
  obtain ⟨e2, c2, hL2, h2_13, h2_eq, hq2, hBk2, hS2, hH2⟩ :=
    eval_ifLenEqReuse (oracleSem := oracleSem) (p := sigFProg tO S b) (fuel := fuel)
      e1 7 bundle.spkB 32 (bundle.ikB.length == 32) h1_13 (hA1.get 7 rfl) (hA1.get 12 rfl)
  obtain ⟨e3, c3, hL3, h3_13, h3_eq, hq3, hBk3, hS3, hH3⟩ :=
    eval_ifLenEq (oracleSem := oracleSem) (p := sigFProg tO S b) (fuel := fuel)
      e2 9 bundle.pqspkB 1568 _ h2_13 ((h2_eq 9 (by decide) (by decide)).trans (hA1.get 9 rfl))
  obtain ⟨e4, c4, hL4, h4_13, h4_eq, hq4, hBk4, hS4, hH4⟩ :=
    eval_ifLenEq (oracleSem := oracleSem) (p := sigFProg tO S b) (fuel := fuel)
      e3 8 bundle.spkSig 64 _ h3_13 ((h3_eq 8 (by decide) (by decide) (by decide)).trans
        ((h2_eq 8 (by decide) (by decide)).trans (hA1.get 8 rfl)))
  obtain ⟨e5, c5, hL5, h5_13, h5_eq, hq5, hBk5, hS5, hH5⟩ :=
    eval_ifLenEq (oracleSem := oracleSem) (p := sigFProg tO S b) (fuel := fuel)
      e4 10 bundle.pqspkSig 64 _ h4_13 ((h4_eq 10 (by decide) (by decide) (by decide)).trans
        ((h3_eq 10 (by decide) (by decide) (by decide)).trans
          ((h2_eq 10 (by decide) (by decide)).trans (hA1.get 10 rfl))))
  have h5_eq1 : ∀ r, r ≠ 11 → r ≠ 12 → r ≠ 13 → e5 r = e1 r := fun r h11 h12 h13 => by
    rw [h5_eq r h11 h12 h13, h4_eq r h11 h12 h13, h3_eq r h11 h12 h13, h2_eq r h11 h13]
  have hA5 : EnvAgrees e5 [(0, optToFVal FVal.nat resolvedPrin?), (1, .bytes targetPk),
      (2, .list (ps.map fun e => prinEntryToFVal e.1 e.2)),
      (3, .list (spks.map fun e => spkEntryToFVal e.1 e.2)),
      (5, .bytes bundle.ikB), (7, .bytes bundle.spkB), (8, .bytes bundle.spkSig),
      (9, .bytes bundle.pqspkB), (10, .bytes bundle.pqspkSig)] :=
    .cons ((h5_eq1 0 (by decide) (by decide) (by decide)).trans (hA1.get 0 rfl))
    (.cons ((h5_eq1 1 (by decide) (by decide) (by decide)).trans (hA1.get 1 rfl))
    (.cons ((h5_eq1 2 (by decide) (by decide) (by decide)).trans (hA1.get 2 rfl))
    (.cons ((h5_eq1 3 (by decide) (by decide) (by decide)).trans (hA1.get 3 rfl))
    (.cons ((h5_eq1 5 (by decide) (by decide) (by decide)).trans (hA1.get 5 rfl))
    (.cons ((h5_eq1 7 (by decide) (by decide) (by decide)).trans (hA1.get 7 rfl))
    (.cons ((h5_eq1 8 (by decide) (by decide) (by decide)).trans (hA1.get 8 rfl))
    (.cons ((h5_eq1 9 (by decide) (by decide) (by decide)).trans (hA1.get 9 rfl))
    (.cons ((h5_eq1 10 (by decide) (by decide) (by decide)).trans (hA1.get 10 rfl)) .nil))))))))
  refine evalOk_seq_pureStmt hL2 (evalOk_seq_pureStmt hL3 (evalOk_seq_pureStmt hL4
    (evalOk_seq_pureStmt hL5 ?_)))
  let lenOk : Bool := bundle.ikB.length == 32 && bundle.spkB.length == 32 &&
    bundle.pqspkB.length == 1568 && bundle.spkSig.length == 64 && bundle.pqspkSig.length == 64
  cases hLen : lenOk with
  | false =>
    rw [show sigExtractForgerySpec emitPrim resolvedPrin? targetPk ps spks bundle = pure none by
      dsimp only [sigExtractForgerySpec]; rw [show (bundle.ikB.length == 32 && bundle.spkB.length == 32 &&
        bundle.pqspkB.length == 1568 && bundle.spkSig.length == 64 && bundle.pqspkSig.length == 64) = false from hLen]; rfl]
    refine EvalOk.ifTrue_false (by simpa [lenOk, hLen] using h5_13)
      (evalOk_block hA5 rfl rfl fun eN hAN => by
        simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq,
          hq2, hq3, hq4, hq5, hBk2, hBk3, hBk4, hBk5, Nat.zero_add, Nat.add_zero]
        exact ⟨hAN.get 0 rfl, Nat.zero_le _, (fun _ _ h => nomatch h), fun _ _ _ _ _ =>
          ⟨Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add hS2 (Nat.add_le_add hS3 (Nat.add_le_add hS4 (Nat.add_le_add_right hS5 3)))) 14)
              (Nat.le_trans (nat_le_ble rfl) (Nat.le_add_left _ _)),
            Nat.zero_le _,
            by refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add hH2 (Nat.add_le_add hH3 (Nat.add_le_add hH4 (Nat.add_le_add_right hH5 4)))) _) ?_
               exact Nat.le_trans (nat_le_ble rfl) (Nat.le_add_left _ _)⟩⟩)
  | true =>
    have hLens : bundle.ikB.length = 32 ∧ bundle.spkB.length = 32 ∧
        bundle.pqspkB.length = 1568 ∧ bundle.spkSig.length = 64 ∧ bundle.pqspkSig.length = 64 := by
      simp only [lenOk, Bool.and_eq_true, beq_iff_eq] at hLen
      exact ⟨hLen.1.1.1.1, hLen.1.1.1.2, hLen.1.1.2, hLen.1.2, hLen.2⟩
    obtain ⟨hIk32, hSpk32, hPq1568, hSS64, hPQS64⟩ := hLens
    obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 1 _) (Nat.le_trans (Nat.le_max_right _ _) hFuel))
    have hFuelPs : ps.length + 2 ≤ f := Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_max_left _ _) hFuel)
    have hFuelSpk : spks.length + 1 ≤ f + 1 := Nat.le_trans (Nat.le_max_right _ _) hFuel
    dsimp only [sigExtractForgerySpec]
    rw [show (bundle.ikB.length == 32 && bundle.spkB.length == 32 &&
      bundle.pqspkB.length == 1568 && bundle.spkSig.length == 64 && bundle.pqspkSig.length == 64) = true from hLen]
    refine EvalOk.ifTrue_true (by simpa [lenOk, hLen] using h5_13) ?_
    refine evalOk_seq_k (eval_call_findHonestPrin_sig hO hC tO S b (fuel := f) 11 2 5 e5 ps bundle.ikB
      (hA5.get 2 rfl) (hA5.get 5 rfl) hFuelPs) fun peer? eA cA ⟨heA, _, hqA, hCostA⟩ => ?_
    subst heA
    have hAA := hA5.update 11 (optToFVal (fun e => prinEntryToFVal e.1 e.2) peer?)
    refine evalOk_seq_pureStmt (eval_call_encodeEC_sig (oracleSem := oracleSem) tO S b (fuel := f) 12 7 _
      bundle.spkB (hAA.get 7 rfl)) ?_
    refine evalOk_peel (n := 2) (hAA.update 12 (.bytes (encodeEC bundle.spkB))) rfl fun eA2 hAA2 => ?_
    have hSl1 : evalPureBlock (.bytesSlice 12 12 16 17) eA2 =
        some (Function.update eA2 12 (.bytes (encodeEC bundle.spkB)), { steps := 1, bulk := 33, heap := 35 }) := by
      have hL33 : (encodeEC bundle.spkB).length = 33 := by simp only [encodeEC, List.length_cons, hSpk32]
      simp only [evalPureBlock, FunVM.Syntax.evalPureAtom, hAA2.get 12 rfl, hAA2.get 16 rfl, hAA2.get 17 rfl,
        hL33, Nat.zero_add, Nat.le_refl, ↓reduceIte, List.drop_zero, encodeEC_take33 hSpk32]
    refine EvalOk.seq_pureBlock hSl1 ?_
    have hAB := hAA2.update 12 (.bytes (encodeEC bundle.spkB))
    refine evalOk_seq_k (eval_call_sigVerify_sig hO hC tO S b (fuel := f) 13 1 12 8 _
      targetPk (encodeEC bundle.spkB) bundle.spkSig (hAB.get 1 rfl) (hAB.get 12 rfl) (hAB.get 8 rfl))
      fun v1 eV1 cV1 ⟨heV1, _, hqV1, hCostV1⟩ => ?_
    subst heV1
    have hAV1 := hAB.update 13 (.bool v1)
    refine evalOk_seq_pureStmt (eval_call_encodeKEM_sig (oracleSem := oracleSem) tO S b (fuel := f) 14 9 _
      bundle.pqspkB (hAV1.get 9 rfl)) ?_
    refine evalOk_peel (n := 1) (hAV1.update 14 (.bytes (encodeKEM bundle.pqspkB))) rfl fun eV1b hAV1b => ?_
    have hSl2 : evalPureBlock (.bytesSlice 14 14 16 17) eV1b =
        some (Function.update eV1b 14 (.bytes (encodeKEM bundle.pqspkB)), { steps := 1, bulk := 1569, heap := 1571 }) := by
      have hL1569 : (encodeKEM bundle.pqspkB).length = 1569 := by simp only [encodeKEM, List.length_cons, hPq1568]
      simp only [evalPureBlock, FunVM.Syntax.evalPureAtom, hAV1b.get 14 rfl, hAV1b.get 16 rfl, hAV1b.get 17 rfl,
        hL1569, Nat.zero_add, Nat.le_refl, ↓reduceIte, List.drop_zero, encodeKEM_take1569 hPq1568]
    refine EvalOk.seq_pureBlock hSl2 ?_
    have hAC := hAV1b.update 14 (.bytes (encodeKEM bundle.pqspkB))
    refine evalOk_seq_k (eval_call_sigVerify_sig hO hC tO S b (fuel := f) 15 1 14 10 _
      targetPk (encodeKEM bundle.pqspkB) bundle.pqspkSig (hAC.get 1 rfl) (hAC.get 14 rfl) (hAC.get 10 rfl))
      fun v2 eV2 cV2 ⟨heV2, _, hqV2, hCostV2⟩ => ?_
    subst heV2
    have hAV2 := hAC.update 15 (.bool v2)
    have hAT : EnvAgrees _ [(0, optToFVal FVal.nat resolvedPrin?),
        (3, .list (spks.map fun e => spkEntryToFVal e.1 e.2)),
        (7, .bytes bundle.spkB), (8, .bytes bundle.spkSig),
        (9, .bytes bundle.pqspkB), (10, .bytes bundle.pqspkSig),
        (11, optToFVal (fun e => prinEntryToFVal e.1 e.2) peer?),
        (12, .bytes (encodeEC bundle.spkB)), (13, .bool v1),
        (14, .bytes (encodeKEM bundle.pqspkB)), (15, .bool v2)] :=
      .cons (hAV2.get 0 rfl) (.cons (hAV2.get 3 rfl) (.cons (hAV2.get 7 rfl) (.cons (hAV2.get 8 rfl)
        (.cons (hAV2.get 9 rfl) (.cons (hAV2.get 10 rfl) (.cons (hAV2.get 11 rfl)
        (.cons (hAV2.get 12 rfl) (.cons (hAV2.get 13 rfl) (.cons (hAV2.get 14 rfl) (.cons (hAV2.get 15 rfl) .nil))))))))))
    refine (evalOk_extractForgeryTail (oracleSem := oracleSem) tO S b _ resolvedPrin? spks bundle
      peer? v1 v2 hAT hFuelSpk).conseq rfl fun res eT cT ⟨hRes, heT, hqT, hST, hHT, hBkT⟩ => ?_
    refine ⟨heT, ?_, fun hMax fg hFg => sigExtractForgeryTailVal_bytesLe hMax hSpk32 hPq1568 hSS64 hPQS64 fg (hRes.symm.trans hFg),
      fun {maxB} hShort hMax hTarB hPsB hSpksB => ?_⟩
    · simp only [fcost_add_q_eq, hq2, hq3, hq4, hq5, hqT, Nat.zero_add, Nat.add_zero]
      exact Nat.add_le_add hqA (Nat.add_le_add hqV1 hqV2)
    · have hIkLe : bundle.ikB.length ≤ maxB := by rw [hIk32]; exact Nat.le_trans (nat_le_ble rfl) hMax
      have hSpkLe : bundle.spkB.length ≤ maxB := by rw [hSpk32]; exact Nat.le_trans (nat_le_ble rfl) hMax
      have hPqLe : bundle.pqspkB.length ≤ maxB := by rw [hPq1568]; exact Nat.le_trans (nat_le_ble rfl) hMax
      have hSSLe : bundle.spkSig.length ≤ maxB := by rw [hSS64]; exact Nat.le_trans (nat_le_ble rfl) hMax
      have hPQSLe : bundle.pqspkSig.length ≤ maxB := by rw [hPQS64]; exact Nat.le_trans (nat_le_ble rfl) hMax
      have hECLe : (encodeEC bundle.spkB).length ≤ maxB + 1 := by
        simp only [encodeEC, List.length_cons, hSpk32]; exact Nat.le_trans (nat_le_ble rfl) (Nat.le_succ_of_le hMax)
      have hKEMLe : (encodeKEM bundle.pqspkB).length ≤ maxB + 1 := by
        simp only [encodeKEM, List.length_cons, hPq1568]; exact Nat.le_trans (nat_le_ble rfl) (Nat.le_succ_of_le hMax)
      obtain ⟨hSA, hBA, hHA⟩ := hCostA hShort hMax hIkLe hPsB
      obtain ⟨hSV1, hBV1, hHV1⟩ := hCostV1 hMax hTarB hECLe hSSLe
      obtain ⟨hSV2, hBV2, hHV2⟩ := hCostV2 hMax hTarB hKEMLe hPQSLe
      have hBkT' := hBkT hSpkLe hPqLe hSpksB
      simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_heap_eq,
        hBk2, hBk3, hBk4, hBk5, hSpk32, hPq1568, Nat.zero_add, Nat.add_zero]
      refine ⟨?_, ?_, ?_⟩
      · exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add hS2 (Nat.add_le_add hS3 (Nat.add_le_add hS4 (Nat.add_le_add hS5
            (Nat.add_le_add_left (Nat.add_le_add hSA (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
              (Nat.add_le_add hSV1 (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
                (Nat.add_le_add hSV2 hST) 1) 1) 6)) 1) 2) 6)) 1))))) 14)
          (linLe_sound [ps.length * (2 * primUnitStep (cS + 2) maxB + 20), primUnitStep cS maxB, spks.length]
            (14 + (4 + (5 + (5 + (5 + (1 + (lv 0 + 16 + (6 + (2 + (1 + (lv 1 + (6 + (1 + (1 + (lv 1 + (ls 36 2 + 64))))))))))))))))
            (lv 0 + ls 2 1 + ls 36 2 + 160) rfl)
      · exact Nat.le_trans (Nat.add_le_add hBA (Nat.add_le_add_left (Nat.add_le_add_left
            (Nat.add_le_add hBV1 (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add hBV2 hBkT') 1569) 1569)) 33) 33))
          (linLe_sound [ps.length * (2 * primUnitBulk cB maxB + maxB), primUnitBulk cB maxB, 2 * spks.length * maxB]
            (lv 0 + (33 + (33 + (lv 1 + (1569 + (1569 + (lv 1 + lv 2)))))))
            (lv 0 + ls 2 1 + lv 2 + 3240) rfl)
      · exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add hH2 (Nat.add_le_add hH3 (Nat.add_le_add hH4 (Nat.add_le_add hH5
            (Nat.add_le_add hHA (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
              (Nat.add_le_add hHV1 (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
                (Nat.add_le_add hHV2 hHT) 1571) 2) 1574)) 35) 4) 38)))))) 6)
          (linLe_sound [ps.length * (2 * primUnitHeap (cH + 3) maxB + 20), primUnitHeap cH maxB, spks.length]
            (6 + (6 + (8 + (8 + (8 + (lv 0 + 12 + (38 + (4 + (35 + (lv 1 + (1574 + (2 + (1571 + (lv 1 + (ls 16 2 + 64)))))))))))))))
            (lv 0 + ls 2 1 + ls 16 2 + 3360) rfl)

theorem eval_call_extractForgery_sig {ι : Type} {W : OracleSpec ι}
    {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
    {emitSig : (q : SigQuery) → OracleComp (unifSpec + W) Bytes}
    {emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool}
    {oracleSem : OracleHandler W}
    {qCostPrim : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost}
    {qCostSig : (q : SigQuery) → Bytes → Nat → Nat → FCost}
    {qCostDdh : (q : DdhQuery) → Bool → Nat → Nat → FCost}
    {cS cB cH : Nat}
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : PrimCostBounded qCostPrim cS cB cH)
    (tO : Nat) (S : Setup) (b : QueryBudget) {fuel : Nat}
    (dst vRp vTpk vPs vSpks vBun : FVar) (env : FEnv)
    (resolvedPrin? : Option Nat) (targetPk : Bytes)
    (ps : List (Nat × PrincipalEntry)) (spks : List ((Nat × Nat) × SpkBundleEntry))
    (bundle : PreKeyBundleInput)
    (hRp : env vRp = optToFVal FVal.nat resolvedPrin?)
    (hTpk : env vTpk = .bytes targetPk)
    (hPs : env vPs = .list (ps.map fun e => prinEntryToFVal e.1 e.2))
    (hSpks : env vSpks = .list (spks.map fun e => spkEntryToFVal e.1 e.2))
    (hBun : env vBun = preKeyBundleToFVal bundle)
    (hFuel : max (ps.length + 3) (spks.length + 1) ≤ fuel) :
    EvalOk oracleSem (sigFProg tO S b) (fuel + 1)
      (.call dst idSigExtractForgery [vRp, vTpk, vPs, vSpks, vBun]) env
      (sigExtractForgerySpec emitPrim resolvedPrin? targetPk ps spks bundle)
      (fun res e' c => e' = Function.update env dst (optToFVal bytesPairToFVal res) ∧
        c.q ≤ 2 * ps.length + 2 ∧
        (∀ {maxB : Nat}, 2 ^ 17 ≤ maxB →
          ∀ fg, res = some fg → fg.1.length ≤ maxB ∧ fg.2.length ≤ maxB) ∧
        ∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → targetPk.length ≤ maxB →
          (∀ e ∈ ps, e.2.ikAPk.length ≤ maxB) →
          (∀ e ∈ spks, e.2.spkPk.length ≤ maxB ∧ e.2.pqspkPk.length ≤ maxB) →
          c.steps ≤ ps.length * (2 * primUnitStep (cS + 2) maxB + 20) +
              2 * primUnitStep cS maxB + 36 * spks.length + 167 ∧
          c.bulk ≤ ps.length * (2 * primUnitBulk cB maxB + maxB) +
              2 * primUnitBulk cB maxB + 2 * spks.length * maxB + 3240 ∧
          c.heap ≤ ps.length * (2 * primUnitHeap (cH + 3) maxB + 20) +
              2 * primUnitHeap cH maxB + 16 * spks.length + 3360) := by
  refine EvalOk.call (sigFProg_get_extractForgery tO S b) rfl ?_
  simp only [List.map, hRp, hTpk, hPs, hSpks, hBun]
  refine (eval_sigExtractForgeryFn hO hC tO S b resolvedPrin? targetPk ps spks bundle hFuel).conseq
    rfl fun res e0 c ⟨he0, hq, hFgB, hCost⟩ =>
      ⟨by rw [he0], by simpa only [fcost_add_q_eq, Nat.zero_add] using hq, hFgB,
        fun hShort hMax hTpkB hPsB hSpksB =>
          let ⟨hS, hB0, hH⟩ := hCost hShort hMax hTpkB hPsB hSpksB
          ⟨by rw [fcost_add_steps_eq]
              exact Nat.le_trans (Nat.add_le_add_left hS 7)
                (linLe_sound [_] (7 + (lv 0 + 160)) (lv 0 + 167) rfl),
           by simpa only [fcost_add_bulk_eq, Nat.zero_add] using hB0,
           by simpa only [fcost_add_heap_eq, Nat.zero_add] using hH⟩⟩

end

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigExtractForgeryEval
