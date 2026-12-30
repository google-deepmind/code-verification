/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigDdhMatchEval -- proof-setup: allow-public-import

/-!
# Online `fgPatch` Evaluation & Shadow-AVL Preservation for `SigProg`

Evaluates `sigFgPatchOnlineFn` over `sigFProg` with zero `maxB` multiplier in loop bulk cost,
using `private structure` loop postconditions to keep proof terms small and avoid `maxRecDepth`,
and proves `SigShadowInv` / `FgListRelAt` preservation for online session insertions.
-/

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigPatchEval

public section

open _root_.SignalPqxdh (Bytes DRKey PrimQuery QueryBudget Setup SigQuery DdhQuery primSpec)
open _root_.SignalPqxdh.Security.FgGapDh (FgPatchEntry FgPoS)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FCost FEnv FProg FStmt FVal OracleHandler
  mkCalleeEnv)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Avl (AvlTree)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (drKeyToFVal idSampleDRKey96 optToFVal
  sampleDRKey96VM seqList)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib (DdhCostBounded
  HandlesSigDdhOracle)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg (cryptoBaseId)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase (EvalOk)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigProg (idSigFgEntryMatches
  sigFgPatchOnlineFn sigFProg)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigEvalBase (EnvAgrees FgListRelAt
  SigShadowInv envAgrees_mkCalleeEnv evalOk_block evalOk_call_regs evalOk_peel fgPatchEntryBytesLe
  fgPatchEntryToFVal fgPoSBytesLe fgPoSToFVal fgSessEntryToFVal linLe_sound ls lv nat_add_const_le
  nat_le_ble roTreeValToFVal sigFProg_get_fgEntryMatches)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigListEval (fcost_add_bulk_eq
  fcost_add_heap_eq fcost_add_q_eq fcost_add_steps_eq)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigDdhMatchEval (ddhUnitBulk ddhUnitHeap
  ddhUnitStep evalOk_seq_k eval_call_sampleDRKey96_sig eval_sigFgEntryMatchesFn fgMatchBulkCap
  sigFgEntryMatchesSpec)

private theorem loop_step_add {a b X k0 k1 k2 k3 n : Nat}
    (ha : a ≤ X + k1) (hb : b ≤ n * (X + k2) + k3) (hk : Nat.ble (k0 + k1) k2 = true) :
    k0 + a + b ≤ (n + 1) * (X + k2) + k3 := by
  rw [Nat.succ_mul]
  exact Nat.le_trans (Nat.add_le_add (nat_add_const_le (Nat.le_refl k0) ha hk) hb)
    (linLe_sound [X + k2, n * (X + k2), k3] (lv 0 + (lv 1 + lv 2)) (lv 1 + lv 0 + lv 2) rfl)

/-- Continuation-style `EvalOk.whileTrue_step` eliminating existential unpacking. -/
theorem evalOk_whileTrue_k {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {fuel : Nat} {cond : Nat} {body : FStmt} {env : FEnv}
    {α β : Type} {comp1 : OracleComp (unifSpec + W) α} {post1 : α → FEnv → FCost → Prop}
    {comp2 : α → OracleComp (unifSpec + W) β} {post : β → FEnv → FCost → Prop}
    (hc : env cond = .bool true)
    (h1 : EvalOk oracleSem p fuel body env comp1 post1)
    (h2 : ∀ a e1 c1, post1 a e1 c1 →
      EvalOk oracleSem p fuel (.whileTrue cond body) e1 (comp2 a)
        (fun b e2 c2 => post b e2 ({ steps := 1 } + c1 + c2))) :
    EvalOk oracleSem p (fuel + 1) (.whileTrue cond body) env (comp1 >>= comp2) post :=
  (EvalOk.whileTrue_step hc h1 h2).conseq rfl (fun _ _ _ ⟨_, _, _, _, _, hp, hcEq⟩ => hcEq ▸ hp)

/-! ## 1. `roTreeValToFVal` Injectivity & `SigShadowInv` Online Preservation -/

theorem drKeyToFVal_inj {d1 d2 : DRKey} (h : drKeyToFVal d1 = drKeyToFVal d2) : d1 = d2 := by
  cases d1; cases d2
  simp only [drKeyToFVal, FVal.tuple.injEq, List.cons.injEq, FVal.bytes.injEq, and_true] at h
  rcases h with ⟨rfl, rfl, rfl⟩; rfl

theorem roTreeValToFVal_inj {p1 p2 : Nat × DRKey}
    (h : roTreeValToFVal p1 = roTreeValToFVal p2) : p1 = p2 := by
  rcases p1 with ⟨c1, d1⟩; rcases p2 with ⟨c2, d2⟩
  simp only [roTreeValToFVal, FVal.tuple.injEq, List.cons.injEq, FVal.nat.injEq, and_true] at h
  exact Prod.ext h.1 (drKeyToFVal_inj h.2)

theorem sigShadowInv_consSess {fgL : List FgPatchEntry} {rawRoCache : List (Bytes × DRKey)}
    {roTree : AvlTree} {fgSess : List (Nat × FgPatchEntry)} {fgCtr : Nat}
    (hSh : SigShadowInv fgL rawRoCache roTree fgSess fgCtr) (e : FgPatchEntry) :
    SigShadowInv (e :: fgL) rawRoCache roTree ((fgCtr, e) :: fgSess) (fgCtr + 1) := by
  refine ⟨hSh.roTree_wf, .consSess (fun s c' d' hs hLk => ?_) hSh.listRel, ?_, hSh.unparsed_ro⟩
  · rcases hSh.parsed_below s _ hs hLk with ⟨c'', d'', hEq, hLt⟩
    have hP : c' = c'' := congrArg Prod.fst (roTreeValToFVal_inj hEq)
    rw [hP]; exact Nat.ne_of_lt hLt
  · intro s v hs hLk
    rcases hSh.parsed_below s v hs hLk with ⟨c', d', hEq, hLt⟩
    exact ⟨c', d', hEq, Nat.lt_succ_of_lt hLt⟩

/-! ## 2. Specifications for Online `fgPatch` -/

section WithSigDdh

variable {ι : Type} {W : OracleSpec ι}
  {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
  {emitSig : (q : SigQuery) → OracleComp (unifSpec + W) Bytes}
  {emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool}
  {oracleSem : OracleHandler W}
  {qCostPrim : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost}
  {qCostSig : (q : SigQuery) → Bytes → Nat → Nat → FCost}
  {qCostDdh : (q : DdhQuery) → Bool → Nat → Nat → FCost}
  {cS cB cH : Nat}

/-- Linear scan of `fgL` returning the first matching entry's `DRKey`. -/
@[expose] def sigFgFindMatchSpec
    (emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool)
    (pos1 pos2 pos3 : FgPoS) (pos4? : Option FgPoS) (ss : Bytes) :
    List FgPatchEntry → OracleComp (unifSpec + W) (Option DRKey)
  | [] => pure none
  | e :: rest => do
      let m ← sigFgEntryMatchesSpec emitDdh pos1 pos2 pos3 pos4? ss e
      if m then pure (some e.dk)
      else sigFgFindMatchSpec emitDdh pos1 pos2 pos3 pos4? ss rest

/-- Online `fgPatch`: scans `fgL`, and on miss samples a fresh `DRKey` and prepends to
    both `fgL` and `fgSess` while incrementing `fgCtr`. -/
@[expose] def sigFgPatchOnlineSpec
    (emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool)
    (pos1 pos2 pos3 : FgPoS) (pos4? : Option FgPoS) (ss : Bytes)
    (fgL : List FgPatchEntry) (fgSess : List (Nat × FgPatchEntry)) (fgCtr : Nat) :
    OracleComp (unifSpec + W)
      (DRKey × List FgPatchEntry × List (Nat × FgPatchEntry) × Nat) := do
  match ← sigFgFindMatchSpec emitDdh pos1 pos2 pos3 pos4? ss fgL with
  | some dk => pure (dk, fgL, fgSess, fgCtr)
  | none =>
      let dk ← sampleDRKey96VM (W := W)
      let e : FgPatchEntry := { pos1, pos2, pos3, pos4?, ss, dk }
      pure (dk, e :: fgL, (fgCtr, e) :: fgSess, fgCtr + 1)

/-! ## 3. Loop & Function Evaluation for `sigFgPatchOnlineFn` -/

private def patchLoopBody : FStmt :=
  seqList [
    .head 12 8, .tail 8 8, .call 13 idSigFgEntryMatches [0, 1, 2, 3, 4, 12],
    .ifTrue 13 (seqList [.getField 10 12 5, .constBool 9 true, .constBool 11 false])
      (seqList [.isNil 11 8, .boolNot 11 11]) ]

private def patchLoopStmt : FStmt := .whileTrue 11 patchLoopBody

private def patchTailStmt : FStmt :=
  .ifTrue 9 (.mkTuple 0 [10, 5, 6, 7])
    (seqList [
      .call 10 (cryptoBaseId + idSampleDRKey96) [],
      .mkTuple 12 [0, 1, 2, 3, 4, 10],
      .mkCons 5 12 5, .mkTuple 13 [7, 12], .mkCons 6 13 6,
      .constNat 14 1, .natOp 7 .add 7 14, .mkTuple 0 [10, 5, 6, 7] ])

private structure PatchBodyPost (pos1 pos2 pos3 : FgPoS) (pos4? : Option FgPoS) (ss : Bytes)
    (fgL : List FgPatchEntry) (fgSess : List (Nat × FgPatchEntry)) (fgCtr : Nat)
    (ent0 : FgPatchEntry) (rest : List FgPatchEntry) (cS cB cH : Nat)
    (matched : Bool) (e : FEnv) (c : FCost) : Prop where
  e0 : e 0 = fgPoSToFVal pos1
  e1 : e 1 = fgPoSToFVal pos2
  e2 : e 2 = fgPoSToFVal pos3
  e3 : e 3 = optToFVal fgPoSToFVal pos4?
  e4 : e 4 = .bytes ss
  e5 : e 5 = .list (fgL.map fgPatchEntryToFVal)
  e6 : e 6 = .list (fgSess.map fgSessEntryToFVal)
  e7 : e 7 = .nat fgCtr
  e8 : e 8 = .list (rest.map fgPatchEntryToFVal)
  e9 : e 9 = .bool matched
  e10 : matched = true → e 10 = drKeyToFVal ent0.dk
  e11 : e 11 = .bool (if matched then false else !rest.isEmpty)
  hq : c.q ≤ 4
  hs : c.steps ≤ 4 * ddhUnitStep cS + 64
  hbk : c.bulk ≤ 4 * ddhUnitBulk cB + fgMatchBulkCap pos1 pos2 pos3 pos4? ss
  hh : c.heap ≤ 4 * ddhUnitHeap cH + 30

private structure PatchLoopPost (pos1 pos2 pos3 : FgPoS) (pos4? : Option FgPoS) (ss : Bytes)
    (fgL : List FgPatchEntry) (fgSess : List (Nat × FgPatchEntry)) (fgCtr : Nat)
    (rem : List FgPatchEntry) (cS cB cH : Nat)
    (res : Option DRKey) (e : FEnv) (c : FCost) : Prop where
  e0 : e 0 = fgPoSToFVal pos1
  e1 : e 1 = fgPoSToFVal pos2
  e2 : e 2 = fgPoSToFVal pos3
  e3 : e 3 = optToFVal fgPoSToFVal pos4?
  e4 : e 4 = .bytes ss
  e5 : e 5 = .list (fgL.map fgPatchEntryToFVal)
  e6 : e 6 = .list (fgSess.map fgSessEntryToFVal)
  e7 : e 7 = .nat fgCtr
  e9 : e 9 = .bool res.isSome
  e10 : ∀ dk, res = some dk → e 10 = drKeyToFVal dk
  mem : ∀ dk, res = some dk → ∃ entry ∈ rem, entry.dk = dk
  hq : c.q ≤ 4 * rem.length
  hs : c.steps ≤ rem.length * (4 * ddhUnitStep cS + 68) + 4
  hbk : c.bulk ≤ rem.length * (4 * ddhUnitBulk cB + fgMatchBulkCap pos1 pos2 pos3 pos4? ss)
  hh : c.heap ≤ rem.length * (4 * ddhUnitHeap cH + 34) + 2

private theorem eval_patchLoopBody
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hDdh : DdhCostBounded qCostDdh cS cB cH)
    (tO : Nat) (S : Setup) (b : QueryBudget)
    (pos1 pos2 pos3 : FgPoS) (pos4? : Option FgPoS) (ss : Bytes)
    (fgL : List FgPatchEntry) (fgSess : List (Nat × FgPatchEntry)) (fgCtr : Nat)
    (e0 : FgPatchEntry) (rest : List FgPatchEntry) {fuel : Nat} (hFuel : 3 ≤ fuel)
    (env : FEnv)
    (h0 : env 0 = fgPoSToFVal pos1) (h1 : env 1 = fgPoSToFVal pos2)
    (h2 : env 2 = fgPoSToFVal pos3) (h3 : env 3 = optToFVal fgPoSToFVal pos4?)
    (h4 : env 4 = .bytes ss) (h5 : env 5 = .list (fgL.map fgPatchEntryToFVal))
    (h6 : env 6 = .list (fgSess.map fgSessEntryToFVal)) (h7 : env 7 = .nat fgCtr)
    (h8 : env 8 = .list ((e0 :: rest).map fgPatchEntryToFVal)) (h9 : env 9 = .bool false) :
    EvalOk oracleSem (sigFProg tO S b) fuel patchLoopBody env
      (sigFgEntryMatchesSpec emitDdh pos1 pos2 pos3 pos4? ss e0)
      (PatchBodyPost pos1 pos2 pos3 pos4? ss fgL fgSess fgCtr e0 rest cS cB cH) := by
  obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le' hFuel
  have hA0 : EnvAgrees env [(0, fgPoSToFVal pos1), (1, fgPoSToFVal pos2), (2, fgPoSToFVal pos3),
      (3, optToFVal fgPoSToFVal pos4?), (4, .bytes ss), (5, .list (fgL.map fgPatchEntryToFVal)),
      (6, .list (fgSess.map fgSessEntryToFVal)), (7, .nat fgCtr),
      (8, .list (fgPatchEntryToFVal e0 :: rest.map fgPatchEntryToFVal)), (9, .bool false)] :=
    .cons h0 (.cons h1 (.cons h2 (.cons h3 (.cons h4 (.cons h5 (.cons h6 (.cons h7 (.cons h8 (.cons h9 .nil)))))))))
  unfold patchLoopBody; dsimp only [seqList]
  refine evalOk_peel (n := 2) hA0 rfl fun e1 hA1 => ?_
  have hCall : EvalOk oracleSem (sigFProg tO S b) (f + 3)
      (.call 13 idSigFgEntryMatches [0, 1, 2, 3, 4, 12]) e1
      (sigFgEntryMatchesSpec emitDdh pos1 pos2 pos3 pos4? ss e0)
      (fun matched e2 c2 =>
        e2 = Function.update e1 13 (.bool matched) ∧ c2.q ≤ 4 ∧
        c2.steps ≤ 4 * ddhUnitStep cS + 56 ∧
        c2.bulk ≤ 4 * ddhUnitBulk cB + fgMatchBulkCap pos1 pos2 pos3 pos4? ss ∧
        c2.heap ≤ 4 * ddhUnitHeap cH + 24) :=
    evalOk_call_regs (sigFProg_get_fgEntryMatches tO S b) rfl hA1 rfl
      ((eval_sigFgEntryMatchesFn hO hDdh tO S b pos1 pos2 pos3 pos4? ss e0
        (fuel := f + 2) (Nat.le_add_left 2 f)).conseq rfl fun m e0' c0' ⟨hRet, hq, hs, hbk, hh⟩ => by
        simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq,
          Nat.zero_add, List.length_cons, List.length_nil]
        exact ⟨by rw [hRet], hq, nat_add_const_le (Nat.le_refl 8) hs rfl, hbk, hh⟩)
  refine (evalOk_seq_k (comp2 := pure) hCall fun matched e2 c2 ⟨he2Eq, hq2, hs2, hbk2, hh2⟩ => ?_).conseq
    (bind_pure _) (fun _ _ _ h => h)
  subst he2Eq
  cases matched with
  | true =>
      refine evalOk_block (hA1.update 13 (.bool true)) rfl rfl fun e3 hA3 =>
        ⟨hA3.get 0 rfl, hA3.get 1 rfl, hA3.get 2 rfl, hA3.get 3 rfl, hA3.get 4 rfl, hA3.get 5 rfl,
         hA3.get 6 rfl, hA3.get 7 rfl, hA3.get 8 rfl, hA3.get 9 rfl, (fun _ => hA3.get 10 rfl), hA3.get 11 rfl,
         by simpa [fcost_add_q_eq] using hq2,
         by simp only [fcost_add_steps_eq]
            exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right hs2 4) 2)
              (linLe_sound [ddhUnitStep cS] (2 + (ls 4 0 + 56 + 4)) (ls 4 0 + 64) rfl),
         by simpa [fcost_add_bulk_eq] using hbk2,
         by simp only [fcost_add_heap_eq, Nat.zero_add]
            exact Nat.le_trans (Nat.add_le_add_right hh2 4)
              (linLe_sound [ddhUnitHeap cH] (ls 4 0 + 24 + 4) (ls 4 0 + 30) rfl)⟩
  | false =>
      refine evalOk_block (hA1.update 13 (.bool false)) rfl rfl fun e3 hA3 =>
        ⟨hA3.get 0 rfl, hA3.get 1 rfl, hA3.get 2 rfl, hA3.get 3 rfl, hA3.get 4 rfl, hA3.get 5 rfl,
         hA3.get 6 rfl, hA3.get 7 rfl, hA3.get 8 rfl, hA3.get 9 rfl, (fun h => nomatch h),
         by rw [hA3.get 11 rfl, List.isEmpty_map]; rfl,
         by simpa [fcost_add_q_eq] using hq2,
         by simp only [fcost_add_steps_eq]
            exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right hs2 3) 2)
              (linLe_sound [ddhUnitStep cS] (2 + (ls 4 0 + 56 + 3)) (ls 4 0 + 64) rfl),
         by simpa [fcost_add_bulk_eq] using hbk2,
         by simp only [fcost_add_heap_eq, Nat.zero_add]
            exact Nat.le_trans (Nat.add_le_add_right hh2 4)
              (linLe_sound [ddhUnitHeap cH] (ls 4 0 + 24 + 4) (ls 4 0 + 30) rfl)⟩

private theorem eval_patchLoop
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hDdh : DdhCostBounded qCostDdh cS cB cH)
    (tO : Nat) (S : Setup) (b : QueryBudget)
    (pos1 pos2 pos3 : FgPoS) (pos4? : Option FgPoS) (ss : Bytes)
    (fgL : List FgPatchEntry) (fgSess : List (Nat × FgPatchEntry)) (fgCtr : Nat) :
    ∀ (rem : List FgPatchEntry) (fuel : Nat), rem.length + 3 ≤ fuel →
    ∀ (env : FEnv),
      env 0 = fgPoSToFVal pos1 → env 1 = fgPoSToFVal pos2 → env 2 = fgPoSToFVal pos3 →
      env 3 = optToFVal fgPoSToFVal pos4? → env 4 = .bytes ss →
      env 5 = .list (fgL.map fgPatchEntryToFVal) →
      env 6 = .list (fgSess.map fgSessEntryToFVal) → env 7 = .nat fgCtr →
      env 8 = .list (rem.map fgPatchEntryToFVal) → env 9 = .bool false →
      env 11 = .bool (!rem.isEmpty) →
      EvalOk oracleSem (sigFProg tO S b) fuel patchLoopStmt env
        (sigFgFindMatchSpec emitDdh pos1 pos2 pos3 pos4? ss rem)
        (PatchLoopPost pos1 pos2 pos3 pos4? ss fgL fgSess fgCtr rem cS cB cH) := by
  intro rem
  induction rem with
  | nil =>
      intro fuel _ env h0 h1 h2 h3 h4 h5 h6 h7 _ h9 h11
      exact EvalOk.whileTrue_false h11
        ⟨h0, h1, h2, h3, h4, h5, h6, h7, h9, (fun _ h => nomatch h), (fun _ h => nomatch h),
          Nat.zero_le _, Nat.le_trans (nat_le_ble rfl) (Nat.le_add_left 4 _),
          Nat.zero_le _, Nat.le_add_left 0 _⟩
  | cons e0 rest ih =>
      intro fuel hFuel env h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11
      obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) hFuel)
      have hRestFuel : rest.length + 3 ≤ f := by
        rw [List.length_cons, Nat.add_right_comm] at hFuel
        exact Nat.le_of_succ_le_succ hFuel
      have hBodyFuel : 3 ≤ f := Nat.le_trans (Nat.le_add_left 3 rest.length) hRestFuel
      dsimp only [patchLoopStmt, sigFgFindMatchSpec]
      refine evalOk_whileTrue_k (by simpa using h11)
        (eval_patchLoopBody hO hDdh tO S b pos1 pos2 pos3 pos4? ss fgL fgSess fgCtr
          e0 rest hBodyFuel env h0 h1 h2 h3 h4 h5 h6 h7 h8 h9) ?_
      intro matched e1 c1 hP
      cases matched with
      | true =>
          simp only [↓reduceIte]
          refine EvalOk.whileTrue_false hP.e11 ?_
          refine ⟨hP.e0, hP.e1, hP.e2, hP.e3, hP.e4, hP.e5, hP.e6, hP.e7, hP.e9,
            (fun dk hDk => by cases hDk; exact hP.e10 rfl),
            (fun dk hDk => by cases hDk; exact ⟨e0, List.mem_cons_self, rfl⟩),
            ?_, ?_, ?_, ?_⟩
          · simp only [fcost_add_q_eq, Nat.zero_add, Nat.add_zero]
            rw [List.length_cons, Nat.mul_succ]
            exact Nat.le_trans hP.hq (Nat.le_add_left 4 _)
          · simp only [fcost_add_steps_eq]
            rw [List.length_cons, Nat.succ_mul rest.length]
            exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left hP.hs 1) 1)
              (linLe_sound [4 * ddhUnitStep cS, rest.length * (4 * ddhUnitStep cS + 68)]
                (1 + (lv 0 + 64) + 1) (lv 1 + (lv 0 + 68) + 4) rfl)
          · simp only [fcost_add_bulk_eq, Nat.zero_add, Nat.add_zero]
            rw [List.length_cons, Nat.succ_mul rest.length]
            exact Nat.le_trans hP.hbk (Nat.le_add_left _ _)
          · simp only [fcost_add_heap_eq, Nat.zero_add, Nat.add_zero]
            rw [List.length_cons, Nat.succ_mul rest.length]
            exact Nat.le_trans hP.hh
              (linLe_sound [4 * ddhUnitHeap cH, rest.length * (4 * ddhUnitHeap cH + 34)]
                (lv 0 + 30) (lv 1 + (lv 0 + 34) + 2) rfl)
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine (ih f hRestFuel e1 hP.e0 hP.e1 hP.e2 hP.e3 hP.e4 hP.e5 hP.e6 hP.e7 hP.e8 hP.e9 hP.e11).conseq rfl ?_
          intro res e2 c2 hL
          refine ⟨hL.e0, hL.e1, hL.e2, hL.e3, hL.e4, hL.e5, hL.e6, hL.e7, hL.e9, hL.e10,
            (fun dk hDk => let ⟨ent, hMem, hEq⟩ := hL.mem dk hDk; ⟨ent, List.mem_cons_of_mem _ hMem, hEq⟩),
            ?_, ?_, ?_, ?_⟩
          · simp only [fcost_add_q_eq, Nat.zero_add]
            rw [List.length_cons, Nat.mul_succ, Nat.add_comm]; exact Nat.add_le_add hL.hq hP.hq
          · simp only [fcost_add_steps_eq]
            rw [List.length_cons]; exact loop_step_add hP.hs hL.hs rfl
          · simp only [fcost_add_bulk_eq, Nat.zero_add]
            rw [List.length_cons, Nat.succ_mul rest.length, Nat.add_comm]; exact Nat.add_le_add hL.hbk hP.hbk
          · simp only [fcost_add_heap_eq, Nat.zero_add]
            rw [List.length_cons]
            simpa only [Nat.zero_add] using loop_step_add (k0 := 0) hP.hh hL.hh rfl

/-- Evaluation theorem for `sigFgPatchOnlineFn`. Zero `maxB` multiplier in loop bulk cost! -/
theorem eval_sigFgPatchOnlineFn
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hDdh : DdhCostBounded qCostDdh cS cB cH)
    (tO : Nat) (S : Setup) (b : QueryBudget)
    (pos1 pos2 pos3 : FgPoS) (pos4? : Option FgPoS) (ss : Bytes)
    (fgL : List FgPatchEntry) (fgSess : List (Nat × FgPatchEntry)) (fgCtr : Nat)
    {fuel : Nat} (hFuel : fgL.length + 3 ≤ fuel) :
    EvalOk oracleSem (sigFProg tO S b) fuel sigFgPatchOnlineFn.body
      (mkCalleeEnv [fgPoSToFVal pos1, fgPoSToFVal pos2, fgPoSToFVal pos3,
        optToFVal fgPoSToFVal pos4?, .bytes ss,
        .list (fgL.map fgPatchEntryToFVal), .list (fgSess.map fgSessEntryToFVal), .nat fgCtr])
      (sigFgPatchOnlineSpec emitDdh pos1 pos2 pos3 pos4? ss fgL fgSess fgCtr)
      (fun r e' c =>
        e' 0 = .tuple [drKeyToFVal r.1, .list (r.2.1.map fgPatchEntryToFVal),
          .list (r.2.2.1.map fgSessEntryToFVal), .nat r.2.2.2] ∧
        r.2.1.length ≤ fgL.length + 1 ∧
        r.2.2.1.length ≤ fgSess.length + 1 ∧
        r.2.2.2 ≤ fgCtr + 1 ∧
        (∀ rawRoCache roTree, SigShadowInv fgL rawRoCache roTree fgSess fgCtr →
          SigShadowInv r.2.1 rawRoCache roTree r.2.2.1 r.2.2.2) ∧
        (∀ {maxB : Nat}, 32 ≤ maxB →
          fgPoSBytesLe maxB pos1 → fgPoSBytesLe maxB pos2 → fgPoSBytesLe maxB pos3 →
          (∀ p4, pos4? = some p4 → fgPoSBytesLe maxB p4) →
          ss.length ≤ 2 ^ 14 → ss.length ≤ maxB →
          (∀ e ∈ fgL, fgPatchEntryBytesLe maxB e) →
          (∀ e ∈ r.2.1, fgPatchEntryBytesLe maxB e) ∧
          r.1.rootKey.length ≤ maxB ∧ r.1.chainKey.length ≤ maxB ∧ r.1.pqrKey.length ≤ maxB) ∧
        c.q ≤ 4 * fgL.length ∧
        c.steps ≤ fgL.length * (4 * ddhUnitStep cS + 68) + 160 ∧
        c.bulk ≤ fgL.length * (4 * ddhUnitBulk cB + fgMatchBulkCap pos1 pos2 pos3 pos4? ss) ∧
        c.heap ≤ fgL.length * (4 * ddhUnitHeap cH + 34) + 160) := by
  unfold sigFgPatchOnlineFn sigFgPatchOnlineSpec; dsimp only [seqList]
  refine evalOk_peel (n := 5) (envAgrees_mkCalleeEnv _) rfl fun e1 hA1 => ?_
  refine evalOk_seq_k
    (eval_patchLoop hO hDdh tO S b pos1 pos2 pos3 pos4? ss fgL fgSess fgCtr
      fgL fuel hFuel e1 (hA1.get 0 rfl) (hA1.get 1 rfl) (hA1.get 2 rfl) (hA1.get 3 rfl)
      (hA1.get 4 rfl) (hA1.get 5 rfl) (hA1.get 6 rfl) (hA1.get 7 rfl) (hA1.get 8 rfl)
      (hA1.get 9 rfl) (by rw [hA1.get 11 rfl, List.isEmpty_map])) fun res e2 c2 hL => ?_
  cases res with
  | some dk =>
      have hA2 : EnvAgrees e2 [(5, .list (fgL.map fgPatchEntryToFVal)),
          (6, .list (fgSess.map fgSessEntryToFVal)), (7, .nat fgCtr), (10, drKeyToFVal dk)] :=
        .cons hL.e5 (.cons hL.e6 (.cons hL.e7 (.cons (hL.e10 dk rfl) .nil)))
      refine EvalOk.ifTrue_true hL.e9 (evalOk_block hA2 rfl rfl fun e3 hA3 => by
        simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq, Nat.zero_add, Nat.add_zero]
        refine ⟨hA3.get 0 rfl, Nat.le_succ _, Nat.le_succ _, Nat.le_succ _, fun _ _ h => h, ?_, hL.hq,
          Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right hL.hs 6) 5)
            (linLe_sound [fgL.length * (4 * ddhUnitStep cS + 68)] (5 + (lv 0 + 4 + 6)) (lv 0 + 160) rfl),
          hL.hbk,
          Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right hL.hh 6) 7)
            (linLe_sound [fgL.length * (4 * ddhUnitHeap cH + 34)] (7 + (lv 0 + 2 + 6)) (lv 0 + 160) rfl)⟩
        intro maxB _ _ _ _ _ _ _ hFgB
        rcases hL.mem dk rfl with ⟨ent, hMem, rfl⟩
        have hEnt := hFgB ent hMem
        exact ⟨hFgB, hEnt.2.2.2.2.2.2.1, hEnt.2.2.2.2.2.2.2.1, hEnt.2.2.2.2.2.2.2.2⟩)
  | none =>
      refine EvalOk.ifTrue_false hL.e9 ?_
      obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (nat_le_ble rfl : 1 ≤ 3)
        (Nat.le_trans (Nat.le_add_left 3 fgL.length) hFuel))
      refine evalOk_seq_k (eval_call_sampleDRKey96_sig tO S b (fuel := f) 10 e2)
        fun dk e3 c3 ⟨he3, hr1, hr2, hr3, hq3, hbk3, hs3, hh3⟩ => ?_
      subst he3
      let eNew : FgPatchEntry := { pos1, pos2, pos3, pos4?, ss, dk }
      have hA3 : EnvAgrees e2
          [(0, fgPoSToFVal pos1), (1, fgPoSToFVal pos2), (2, fgPoSToFVal pos3),
           (3, optToFVal fgPoSToFVal pos4?), (4, .bytes ss), (5, .list (fgL.map fgPatchEntryToFVal)),
           (6, .list (fgSess.map fgSessEntryToFVal)), (7, .nat fgCtr)] :=
        .cons hL.e0 (.cons hL.e1 (.cons hL.e2 (.cons hL.e3 (.cons hL.e4 (.cons hL.e5 (.cons hL.e6 (.cons hL.e7 .nil)))))))
      refine evalOk_block (hA3.update 10 (drKeyToFVal dk)) rfl rfl fun e4 hA4 => by
        simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq,
          Nat.zero_add, Nat.add_zero, hq3, hbk3]
        refine ⟨hA4.get 0 rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
          fun _ _ hSh => sigShadowInv_consSess hSh eNew, ?_, hL.hq,
          Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add hL.hs (Nat.add_le_add_left (Nat.add_le_add_right hs3 19) 1)) 5)
            (linLe_sound [fgL.length * (4 * ddhUnitStep cS + 68)] (5 + (lv 0 + 4 + (1 + (112 + 19)))) (lv 0 + 160) rfl),
          hL.hbk,
          Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add hL.hh (Nat.add_le_add_right hh3 28)) 7)
            (linLe_sound [fgL.length * (4 * ddhUnitHeap cH + 34)] (7 + (lv 0 + 2 + (116 + 28))) (lv 0 + 160) rfl)⟩
        intro maxB h32 hp1 hp2 hp3 hp4 hss14 hssB hFgB
        have hdk1 : dk.rootKey.length ≤ maxB := by rw [hr1]; exact h32
        have hdk2 : dk.chainKey.length ≤ maxB := by rw [hr2]; exact h32
        have hdk3 : dk.pqrKey.length ≤ maxB := by rw [hr3]; exact h32
        refine ⟨fun e hMem => ?_, hdk1, hdk2, hdk3⟩
        rcases List.mem_cons.mp hMem with rfl | hOld
        · exact ⟨hp1, hp2, hp3, hp4, hss14, hssB, hdk1, hdk2, hdk3⟩
        · exact hFgB e hOld

end WithSigDdh

end

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigPatchEval
