/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalBase -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPureHelpers -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPartnerRoHelpers -- proof-setup: allow-public-import

/-!
# Lifted `Shcr` Pure, Crypto, KOSK, Partner, and RO Helpers on `gdhFProg`

Transfers all reused `ShcrPureHelpers`, `ShcrKoskHelpers`, and `ShcrPartnerRoHelpers` evaluation
theorems to `gdhFProg cfg S b` over `HandlesSigDdhOracle` with zero proof duplication:
* Section 1: Call-remapped pure list helpers (`gdhFindSessBySidFn`, `gdhMapCorruptPrinFn`,
  `gdhMapConsumeOpkFn`, `gdhMapMarkSessFn`) via `evalFStmt_remapCall_gdh`.
* Section 2: Unlifted `Crypto` / `Kosk` / `Partner` / `RO` helpers (`pow8EqFn`,
  `sampleKemKeyGenFn`, `checkBundleSigsFn`, `findHonestPrinFn`, `isGameSpkFn`, `isGameOpkFn`,
  `findPartnerFn`, `evalRoFn`) via `SigDdhLib.evalFStmt_primSigDdh_eq_unlift`.
-/

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalLifted

public section

open _root_.SignalPqxdh (Bytes DdhQuery DRKey KeyIndInitiatorEntry KeyIndRespEntry OpkEntry
  PrimQuery PrincipalEntry QueryBudget SessionId Setup SigQuery SpkBundleEntry primSpec)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FCost FEnv FFunc FProg FStmt FVal OracleHandler
  evalFStmt evalFStmtStep mkCalleeEnv)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Avl (AvlTree HasAvlFns avlFns)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (bytesPairToFVal checkBundleSigsFn drKeyToFVal
  optToFVal pow8EqFn pow8EqSpec sampleKemKeyGenFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib (HandlesSigDdhOracle NoOracleStmt
  StmtCallsIn cryptoInstalled_unliftPrimCryptoProg evalFStmt_primSigDdh_eq_unlift
  eval_checkBundleSigsFn_sigDdh eval_pow8EqFn_sigDdh eval_sampleKemKeyGenFn_sigDdh
  handlesPrimOracle_lower primSigDdhInstalled_lookup unliftPrimCryptoProg)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg (avlBaseId cryptoBaseId evalRoFn
  findHonestPrinFn findPartnerFn findSessBySidFn idRevList idSidEq isGameOpkFn isGameSpkFn
  mapConsumeOpkFn mapCorruptPrinFn mapMarkSessFn revListFn sessionIdToFVal sessionPartnerFn sidEqFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase (EvalOk initSessToFVal
  opkEntryToFVal prinEntryToFVal respSessToFVal spkEntryToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPureHelpers (eval_findInitSessFn
  eval_findRespSessFn eval_mapConsumeOpkFn eval_mapCorruptPrinFn eval_mapMarkInitSessFn
  eval_mapMarkRespSessFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers (EmitShort
  checkBundleSigsSpec eval_checkBundleSigs_ok eval_findHonestPrinFn eval_isGameOpkFn
  eval_isGameSpkFn eval_pow8Eq_ok eval_sampleKemKeyGen_ok findHonestPrinSpec isGameOpkSpec
  isGameSpkSpec primUnitBulk primUnitHeap primUnitStep sampleKemKeyGenSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPartnerRoHelpers (HasPartnerFields
  PartnerFields evalRoSpec eval_evalRoFn eval_findPartnerFn findPartnerSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhProg (GdhCfg gdhFProg
  gdhFProg_array_size gdhFProg_hasAvlFns gdhFProg_primSigDdhInstalled gdhFindSessBySidFn
  gdhMapConsumeOpkFn gdhMapCorruptPrinFn gdhMapMarkSessFn idGdhEvalRo idGdhFindHonestPrin
  idGdhFindPartner idGdhIsGameOpk idGdhIsGameSpk idGdhRevList idGdhSessionPartner idGdhSidEq
  remapCallFn remapCallId remapCallStmt)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalBase (SigDdhCostBounded
  gdhFProg_get_evalRo gdhFProg_get_findHonestPrin gdhFProg_get_findPartner gdhFProg_get_isGameOpk
  gdhFProg_get_isGameSpk gdhFProg_get_revList gdhFProg_get_sessionPartner gdhFProg_get_sidEq
  primCostBounded_lower)

/-! ## 1. Call-Remapped Pure `ShcrProg` Helpers on `gdhFProg` -/

private def pureRemapProg : FProg := Array.replicate 33 revListFn ++ #[revListFn, sidEqFn]

private theorem pureRemapProg_rev : pureRemapProg[idRevList]? = some revListFn := rfl
private theorem pureRemapProg_sid : pureRemapProg[idSidEq]? = some sidEqFn := rfl

private def checkNoOracleCalls (allow : Nat → Bool) : FStmt → Bool
  | .seq s1 s2 => checkNoOracleCalls allow s1 && checkNoOracleCalls allow s2
  | .ifTrue _ sT sE => checkNoOracleCalls allow sT && checkNoOracleCalls allow sE
  | .whileTrue _ body => checkNoOracleCalls allow body
  | .call _ j _ => allow j
  | .oracle _ _ _ _ _ _ => false
  | _ => true

private theorem checkNoOracleCalls_sound {allow : Nat → Bool} {P : Nat → Prop}
    (hA : ∀ j, allow j = true → P j) :
    ∀ s : FStmt, checkNoOracleCalls allow s = true → NoOracleStmt s ∧ StmtCallsIn P s
  | .seq s1 s2, h => by
      simp only [checkNoOracleCalls, Bool.and_eq_true] at h
      exact ⟨⟨(checkNoOracleCalls_sound hA s1 h.1).1, (checkNoOracleCalls_sound hA s2 h.2).1⟩,
             ⟨(checkNoOracleCalls_sound hA s1 h.1).2, (checkNoOracleCalls_sound hA s2 h.2).2⟩⟩
  | .ifTrue _ sT sE, h => by
      simp only [checkNoOracleCalls, Bool.and_eq_true] at h
      exact ⟨⟨(checkNoOracleCalls_sound hA sT h.1).1, (checkNoOracleCalls_sound hA sE h.2).1⟩,
             ⟨(checkNoOracleCalls_sound hA sT h.1).2, (checkNoOracleCalls_sound hA sE h.2).2⟩⟩
  | .whileTrue _ body, h => checkNoOracleCalls_sound hA body h
  | .call _ j _, h => ⟨trivial, hA j h⟩
  | .oracle _ _ _ _ _ _, h => nomatch h
  | .skip, _ | .mov _ _, _ | .constUnit _, _ | .constBool _ _, _ | .constNat _ _, _
  | .constZeroBytes _ _, _ | .constBytesLit _ _, _ | .natOp _ _ _ _, _ | .boolNot _ _, _
  | .mkTuple _ _, _ | .getField _ _ _, _ | .setField _ _ _ _, _ | .mkTag _ _ _, _
  | .getTag _ _, _ | .getPay _ _, _ | .mkNil _, _ | .mkCons _ _ _, _ | .isNil _ _, _
  | .head _ _, _ | .tail _ _, _ | .bytesLen _ _, _ | .bytesEq _ _ _, _ | .bytesLt _ _ _, _
  | .bytesConcat _ _ _, _ | .bytesSlice _ _ _ _, _ | .bytesXor _ _ _, _ | .bytesAt _ _ _, _
  | .bytesOfByte _ _, _ | .randBytes _ _, _ => ⟨trivial, trivial⟩

private theorem evalFStmtStep_leaf {ι : Type} {W : OracleSpec ι} (oracleSem : OracleHandler W)
    (p1 p2 : FProg) (rec1 rec2 : FStmt → FEnv → OracleComp (unifSpec + W) (Option (FEnv × FCost)))
    (hRec : ∀ s, NoOracleStmt s → StmtCallsIn (fun _ => False) s → ∀ env, rec1 s env = rec2 s env) :
    ∀ s, NoOracleStmt s → StmtCallsIn (fun _ => False) s →
      ∀ env, evalFStmtStep oracleSem p1 rec1 s env = evalFStmtStep oracleSem p2 rec2 s env := by
  intro s hNo hCalls env
  induction s generalizing env with
  | seq s1 s2 ih1 ih2 =>
    rw [evalFStmtStep, evalFStmtStep, ih1 hNo.1 hCalls.1]
    exact congrArg (FunVM.Syntax.fOptBind _) (funext fun ⟨e1, c1⟩ => by
      dsimp only; rw [ih2 hNo.2 hCalls.2 e1])
  | ifTrue c sT sE ihT ihE =>
    rw [evalFStmtStep, evalFStmtStep]; cases env c with
    | bool b => cases b with
      | false => rw [ihE hNo.2 hCalls.2]
      | true => rw [ihT hNo.1 hCalls.1]
    | _ => rfl
  | whileTrue c body _ =>
    rw [evalFStmtStep, evalFStmtStep]; cases env c with
    | bool b => cases b with
      | false => rfl
      | true =>
        rw [hRec body hNo hCalls]
        exact congrArg (FunVM.Syntax.fOptBind _) (funext fun ⟨e1, c1⟩ => by
          dsimp only; rw [hRec (.whileTrue c body) hNo hCalls e1])
    | _ => rfl
  | call _ _ _ => exact False.elim hCalls
  | oracle _ _ _ _ _ _ => exact False.elim hNo
  | _ => rfl

private theorem evalFStmt_leaf {ι : Type} {W : OracleSpec ι} (oracleSem : OracleHandler W)
    (p1 p2 : FProg) :
    ∀ fuel s, NoOracleStmt s → StmtCallsIn (fun _ => False) s →
      ∀ env, evalFStmt oracleSem p1 fuel s env = evalFStmt oracleSem p2 fuel s env
  | 0, s, hNo, hCalls, env =>
      evalFStmtStep_leaf oracleSem p1 p2 _ _ (fun _ _ _ _ => rfl) s hNo hCalls env
  | fuel + 1, s, hNo, hCalls, env =>
      evalFStmtStep_leaf oracleSem p1 p2 _ _ (evalFStmt_leaf oracleSem p1 p2 fuel) s hNo hCalls env

private theorem revListFn_leaf :
    NoOracleStmt revListFn.body ∧ StmtCallsIn (fun _ => False) revListFn.body :=
  checkNoOracleCalls_sound (fun _ h => nomatch h) _ (rfl : checkNoOracleCalls (fun _ => false) revListFn.body = true)

private theorem sidEqFn_leaf :
    NoOracleStmt sidEqFn.body ∧ StmtCallsIn (fun _ => False) sidEqFn.body :=
  checkNoOracleCalls_sound (fun _ h => nomatch h) _ (rfl : checkNoOracleCalls (fun _ => false) sidEqFn.body = true)

private theorem evalFStmtStep_remap {ι : Type} {W : OracleSpec ι} (oracleSem : OracleHandler W)
    (p1 p2 : FProg)
    (hRev1 : p1[idGdhRevList]? = some revListFn) (hSid1 : p1[idGdhSidEq]? = some sidEqFn)
    (hRev2 : p2[idRevList]? = some revListFn) (hSid2 : p2[idSidEq]? = some sidEqFn)
    (rec1 rec2 : FStmt → FEnv → OracleComp (unifSpec + W) (Option (FEnv × FCost)))
    (hRec : ∀ s, NoOracleStmt s → StmtCallsIn (fun j => j = idRevList ∨ j = idSidEq) s →
      ∀ env, rec1 (remapCallStmt s) env = rec2 s env)
    (hRev : ∀ env, rec1 revListFn.body env = rec2 revListFn.body env)
    (hSid : ∀ env, rec1 sidEqFn.body env = rec2 sidEqFn.body env) :
    ∀ s, NoOracleStmt s → StmtCallsIn (fun j => j = idRevList ∨ j = idSidEq) s →
      ∀ env, evalFStmtStep oracleSem p1 rec1 (remapCallStmt s) env =
             evalFStmtStep oracleSem p2 rec2 s env := by
  intro s hNo hCalls env
  induction s generalizing env with
  | seq s1 s2 ih1 ih2 =>
    dsimp only [remapCallStmt]
    rw [evalFStmtStep, evalFStmtStep, ih1 hNo.1 hCalls.1]
    exact congrArg (FunVM.Syntax.fOptBind _) (funext fun ⟨e1, c1⟩ => by
      dsimp only; rw [ih2 hNo.2 hCalls.2 e1])
  | ifTrue c sT sE ihT ihE =>
    dsimp only [remapCallStmt]
    rw [evalFStmtStep, evalFStmtStep]; cases env c with
    | bool bv => cases bv with
      | false => rw [ihE hNo.2 hCalls.2]
      | true => rw [ihT hNo.1 hCalls.1]
    | _ => rfl
  | whileTrue c body _ =>
    dsimp only [remapCallStmt]
    rw [evalFStmtStep, evalFStmtStep]; cases env c with
    | bool bv => cases bv with
      | false => rfl
      | true =>
        rw [hRec body hNo hCalls]
        exact congrArg (FunVM.Syntax.fOptBind _) (funext fun ⟨e1, c1⟩ => by
          have hR := hRec (.whileTrue c body) hNo hCalls e1
          dsimp only [remapCallStmt] at hR ⊢; rw [hR])
    | _ => rfl
  | call dst fnId args =>
    rcases hCalls with rfl | rfl
    · have hId : remapCallId idRevList = idGdhRevList := rfl
      change evalFStmtStep oracleSem p1 rec1 (.call dst (remapCallId idRevList) args) env = _
      rw [hId, evalFStmtStep, evalFStmtStep, hRev1, hRev2]
      dsimp only
      by_cases hAr : args.length = revListFn.arity <;> simp only [hAr, ↓reduceIte, hRev]
    · have hId : remapCallId idSidEq = idGdhSidEq := rfl
      change evalFStmtStep oracleSem p1 rec1 (.call dst (remapCallId idSidEq) args) env = _
      rw [hId, evalFStmtStep, evalFStmtStep, hSid1, hSid2]
      dsimp only
      by_cases hAr : args.length = sidEqFn.arity <;> simp only [hAr, ↓reduceIte, hSid]
  | oracle _ _ _ _ _ _ => exact False.elim hNo
  | _ => rfl

private theorem evalFStmt_remapCall_gdh {ι : Type} {W : OracleSpec ι} (oracleSem : OracleHandler W)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget) :
    ∀ (fuel : Nat) (s : FStmt), NoOracleStmt s →
      StmtCallsIn (fun j => j = idRevList ∨ j = idSidEq) s →
      ∀ env, evalFStmt oracleSem (gdhFProg cfg S b) fuel (remapCallStmt s) env =
             evalFStmt oracleSem pureRemapProg fuel s env
  | 0, s, hNo, hCalls, env =>
      evalFStmtStep_remap oracleSem (gdhFProg cfg S b) pureRemapProg
        (gdhFProg_get_revList cfg S b) (gdhFProg_get_sidEq cfg S b)
        pureRemapProg_rev pureRemapProg_sid _ _
        (fun _ _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl) s hNo hCalls env
  | fuel + 1, s, hNo, hCalls, env =>
      evalFStmtStep_remap oracleSem (gdhFProg cfg S b) pureRemapProg
        (gdhFProg_get_revList cfg S b) (gdhFProg_get_sidEq cfg S b)
        pureRemapProg_rev pureRemapProg_sid _ _
        (evalFStmt_remapCall_gdh oracleSem cfg S b fuel)
        (evalFStmt_leaf oracleSem (gdhFProg cfg S b) pureRemapProg fuel _ revListFn_leaf.1 revListFn_leaf.2)
        (evalFStmt_leaf oracleSem (gdhFProg cfg S b) pureRemapProg fuel _ sidEqFn_leaf.1 sidEqFn_leaf.2)
        s hNo hCalls env

private theorem allowRevSid_sound (j : Nat) (h : ((j == idRevList) || (j == idSidEq)) = true) :
    j = idRevList ∨ j = idSidEq := by
  simp only [Bool.or_eq_true, beq_iff_eq] at h; exact h

private theorem gdhFindSess_calls :
    NoOracleStmt findSessBySidFn.body ∧ StmtCallsIn (fun j => j = idRevList ∨ j = idSidEq) findSessBySidFn.body :=
  checkNoOracleCalls_sound allowRevSid_sound _
    (rfl : checkNoOracleCalls (fun j => (j == idRevList) || (j == idSidEq)) findSessBySidFn.body = true)

private theorem gdhMapCorrupt_calls :
    NoOracleStmt mapCorruptPrinFn.body ∧ StmtCallsIn (fun j => j = idRevList ∨ j = idSidEq) mapCorruptPrinFn.body :=
  checkNoOracleCalls_sound allowRevSid_sound _
    (rfl : checkNoOracleCalls (fun j => (j == idRevList) || (j == idSidEq)) mapCorruptPrinFn.body = true)

private theorem gdhMapConsume_calls :
    NoOracleStmt mapConsumeOpkFn.body ∧ StmtCallsIn (fun j => j = idRevList ∨ j = idSidEq) mapConsumeOpkFn.body :=
  checkNoOracleCalls_sound allowRevSid_sound _
    (rfl : checkNoOracleCalls (fun j => (j == idRevList) || (j == idSidEq)) mapConsumeOpkFn.body = true)

private theorem gdhMapMark_calls :
    NoOracleStmt mapMarkSessFn.body ∧ StmtCallsIn (fun j => j = idRevList ∨ j = idSidEq) mapMarkSessFn.body :=
  checkNoOracleCalls_sound allowRevSid_sound _
    (rfl : checkNoOracleCalls (fun j => (j == idRevList) || (j == idSidEq)) mapMarkSessFn.body = true)

theorem eval_gdhFindInitSessFn {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget) (xs : List (KeyIndInitiatorEntry S))
    (target : SessionId S) {fuel : Nat} (hFuel : xs.length + 1 ≤ fuel) :
    ∃ e' c, evalFStmt oracleSem (gdhFProg cfg S b) fuel gdhFindSessBySidFn.body
        (mkCalleeEnv [.list (xs.map initSessToFVal), sessionIdToFVal target]) = pure (some (e', c)) ∧
      e' 0 = optToFVal initSessToFVal (xs.find? fun s => s.sid == target) ∧
      c.steps ≤ 40 * xs.length + 10 ∧ c.bulk = 0 ∧ c.q = 0 ∧ c.heap ≤ 32 * xs.length + 12 := by
  rw [gdhFindSessBySidFn, remapCallFn,
    evalFStmt_remapCall_gdh oracleSem cfg S b fuel _ gdhFindSess_calls.1 gdhFindSess_calls.2]
  exact eval_findInitSessFn pureRemapProg_sid xs target hFuel

theorem eval_gdhFindRespSessFn {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget) (xs : List (KeyIndRespEntry S))
    (target : SessionId S) {fuel : Nat} (hFuel : xs.length + 1 ≤ fuel) :
    ∃ e' c, evalFStmt oracleSem (gdhFProg cfg S b) fuel gdhFindSessBySidFn.body
        (mkCalleeEnv [.list (xs.map respSessToFVal), sessionIdToFVal target]) = pure (some (e', c)) ∧
      e' 0 = optToFVal respSessToFVal (xs.find? fun r => r.sid == target) ∧
      c.steps ≤ 40 * xs.length + 10 ∧ c.bulk = 0 ∧ c.q = 0 ∧ c.heap ≤ 32 * xs.length + 12 := by
  rw [gdhFindSessBySidFn, remapCallFn,
    evalFStmt_remapCall_gdh oracleSem cfg S b fuel _ gdhFindSess_calls.1 gdhFindSess_calls.2]
  exact eval_findRespSessFn pureRemapProg_sid xs target hFuel

theorem eval_gdhMapCorruptPrinFn {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget) (ps : List (Nat × PrincipalEntry))
    (u : Nat) {fuel : Nat} (hFuel : ps.length + 1 ≤ fuel) :
    ∃ e' c, evalFStmt oracleSem (gdhFProg cfg S b) fuel gdhMapCorruptPrinFn.body
        (mkCalleeEnv [.list (ps.map fun e => prinEntryToFVal e.1 e.2), .nat u]) = pure (some (e', c)) ∧
      e' 0 = .list ((ps.map fun e => if e.1 == u then (e.1, { e.2 with corrupted := true }) else e).map
        fun e => prinEntryToFVal e.1 e.2) ∧
      c.steps ≤ 24 * ps.length + 20 ∧ c.bulk ≤ 4 * ps.length ∧ c.q = 0 ∧ c.heap ≤ 28 * ps.length + 16 := by
  rw [gdhMapCorruptPrinFn, remapCallFn,
    evalFStmt_remapCall_gdh oracleSem cfg S b fuel _ gdhMapCorrupt_calls.1 gdhMapCorrupt_calls.2]
  exact eval_mapCorruptPrinFn pureRemapProg_rev ps u hFuel

theorem eval_gdhMapConsumeOpkFn {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget) (opks : List ((Nat × Nat × Nat) × OpkEntry))
    (u j o : Nat) {fuel : Nat} (hFuel : opks.length + 1 ≤ fuel) :
    ∃ e' c, evalFStmt oracleSem (gdhFProg cfg S b) fuel gdhMapConsumeOpkFn.body
        (mkCalleeEnv [.list (opks.map fun e => opkEntryToFVal e.1 e.2), .nat u, .nat j, .nat o]) =
        pure (some (e', c)) ∧
      e' 0 = .list ((opks.map fun e => if e.1 == (u, j, o) then (e.1, { e.2 with consumed := true }) else e).map
        fun e => opkEntryToFVal e.1 e.2) ∧
      c.steps ≤ 32 * opks.length + 20 ∧ c.bulk ≤ 6 * opks.length ∧ c.q = 0 ∧ c.heap ≤ 36 * opks.length + 16 := by
  rw [gdhMapConsumeOpkFn, remapCallFn,
    evalFStmt_remapCall_gdh oracleSem cfg S b fuel _ gdhMapConsume_calls.1 gdhMapConsume_calls.2]
  exact eval_mapConsumeOpkFn pureRemapProg_rev opks u j o hFuel

theorem eval_gdhMapMarkInitSessFn {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget) (xs : List (KeyIndInitiatorEntry S))
    (target : SessionId S) (isTest : Bool) {fuel : Nat} (hFuel : xs.length + 1 ≤ fuel) :
    ∃ e' c, evalFStmt oracleSem (gdhFProg cfg S b) fuel gdhMapMarkSessFn.body
        (mkCalleeEnv [.list (xs.map initSessToFVal), sessionIdToFVal target, .bool isTest]) =
        pure (some (e', c)) ∧
      e' 0 = .list ((xs.map fun s => if s.sid == target then
        if isTest then { s with tested := true } else { s with revealed := true } else s).map initSessToFVal) ∧
      c.steps ≤ 54 * xs.length + 20 ∧ c.bulk ≤ 13 * xs.length ∧ c.q = 0 ∧ c.heap ≤ 62 * xs.length + 16 := by
  rw [gdhMapMarkSessFn, remapCallFn,
    evalFStmt_remapCall_gdh oracleSem cfg S b fuel _ gdhMapMark_calls.1 gdhMapMark_calls.2]
  exact eval_mapMarkInitSessFn pureRemapProg_sid pureRemapProg_rev xs target isTest hFuel

theorem eval_gdhMapMarkRespSessFn {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget) (xs : List (KeyIndRespEntry S))
    (target : SessionId S) (isTest : Bool) {fuel : Nat} (hFuel : xs.length + 1 ≤ fuel) :
    ∃ e' c, evalFStmt oracleSem (gdhFProg cfg S b) fuel gdhMapMarkSessFn.body
        (mkCalleeEnv [.list (xs.map respSessToFVal), sessionIdToFVal target, .bool isTest]) =
        pure (some (e', c)) ∧
      e' 0 = .list ((xs.map fun r => if r.sid == target then
        if isTest then { r with tested := true } else { r with revealed := true } else r).map respSessToFVal) ∧
      c.steps ≤ 54 * xs.length + 20 ∧ c.bulk ≤ 13 * xs.length ∧ c.q = 0 ∧ c.heap ≤ 62 * xs.length + 16 := by
  rw [gdhMapMarkSessFn, remapCallFn,
    evalFStmt_remapCall_gdh oracleSem cfg S b fuel _ gdhMapMark_calls.1 gdhMapMark_calls.2]
  exact eval_mapMarkRespSessFn pureRemapProg_sid pureRemapProg_rev xs target isTest hFuel

/-! ## 2. Unlifted `Crypto` / `Kosk` / `Partner` / `RO` Helpers on `gdhFProg` -/

private def GdhPureUnliftSet (j : Nat) : Prop :=
  j < 5 ∨ (cryptoBaseId + 19 ≤ j ∧ j < cryptoBaseId + 28) ∨
  j = idGdhFindHonestPrin ∨ j = idGdhIsGameSpk ∨ j = idGdhIsGameOpk ∨
  j = idGdhSessionPartner ∨ j = idGdhFindPartner ∨ j = idGdhEvalRo

private def allowPureUnlift (j : Nat) : Bool :=
  Nat.ble j 4 || (Nat.ble 5 j && Nat.ble j 32) ||
  j == 41 || j == 42 || j == 43 || j == 46 || j == 47 || j == 52

private theorem allowPureUnlift_sound (j : Nat) (h : allowPureUnlift j = true) :
    GdhPureUnliftSet j ∨ (cryptoBaseId ≤ j ∧ j < cryptoBaseId + 19) := by
  simp only [allowPureUnlift, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7
  · exact Or.inl (Or.inl (Nat.lt_succ_of_le (Nat.le_of_ble_eq_true h0)))
  · have h5 := Nat.le_of_ble_eq_true h1.1; have h32 := Nat.le_of_ble_eq_true h1.2
    by_cases hlt : j < 24
    · exact Or.inr ⟨h5, hlt⟩
    · exact Or.inl (Or.inr (Or.inl ⟨Nat.le_of_not_lt hlt, Nat.lt_succ_of_le h32⟩))
  · exact Or.inl (Or.inr (Or.inr (Or.inl h2)))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h3))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6)))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h7)))))))

private theorem avl_pureUnlift_ok :
    (avlFns avlBaseId).toList.all (fun f => checkNoOracleCalls allowPureUnlift f.body) = true := rfl
private theorem cryptoHelpers_pureUnlift_ok :
    ((FunVM.Lib.Crypto.cryptoFns cryptoBaseId).toList.drop 19).all
      (fun f => checkNoOracleCalls allowPureUnlift f.body) = true := rfl
private theorem tailUnlift_ok :
    ([findHonestPrinFn, isGameSpkFn, isGameOpkFn, sessionPartnerFn, findPartnerFn, evalRoFn].all
      fun f => checkNoOracleCalls allowPureUnlift f.body) = true := rfl

private theorem gdhFProg_unlift_closed (cfg : GdhCfg) (S : Setup) (b : QueryBudget) :
    ∀ id fn, GdhPureUnliftSet id → (gdhFProg cfg S b)[id]? = some fn →
      NoOracleStmt fn.body ∧
      StmtCallsIn (fun j => GdhPureUnliftSet j ∨ (cryptoBaseId ≤ j ∧ j < cryptoBaseId + 19)) fn.body := by
  intro id fn hP hfn
  have ofList : ∀ {l : List FFunc}, l.all (fun f => checkNoOracleCalls allowPureUnlift f.body) = true →
      ∀ {k : Nat} (hk : k < l.length), checkNoOracleCalls allowPureUnlift l[k].body = true :=
    fun {_} ha {_} hk => List.all_eq_true.mp ha _ (List.getElem_mem hk)
  rcases hP with h5 | ⟨hGe, hLt⟩ | rfl | rfl | rfl | rfl | rfl | rfl
  · have hEq := gdhFProg_hasAvlFns cfg S b id h5
    rw [show avlBaseId + id = id from Nat.zero_add id, hfn] at hEq
    cases Option.some.inj hEq
    exact checkNoOracleCalls_sound allowPureUnlift_sound _ (ofList avl_pureUnlift_ok (k := id) h5)
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hGe
    have hm : m < 9 := Nat.lt_of_add_lt_add_left (show 24 + m < 24 + 9 from hLt)
    have hEq := primSigDdhInstalled_lookup (gdhFProg_primSigDdhInstalled cfg S b)
      (i := 19 + m) (Nat.lt_trans (Nat.add_lt_add_left hm 19) (by decide : 28 < 31))
    rw [show cryptoBaseId + (19 + m) = cryptoBaseId + 19 + m from (Nat.add_assoc _ _ _).symm, hfn] at hEq
    cases Option.some.inj hEq
    rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _
    · exact checkNoOracleCalls_sound allowPureUnlift_sound _ (ofList cryptoHelpers_pureUnlift_ok (k := 0) (by decide))
    · exact checkNoOracleCalls_sound allowPureUnlift_sound _ (ofList cryptoHelpers_pureUnlift_ok (k := 1) (by decide))
    · exact checkNoOracleCalls_sound allowPureUnlift_sound _ (ofList cryptoHelpers_pureUnlift_ok (k := 2) (by decide))
    · exact checkNoOracleCalls_sound allowPureUnlift_sound _ (ofList cryptoHelpers_pureUnlift_ok (k := 3) (by decide))
    · exact checkNoOracleCalls_sound allowPureUnlift_sound _ (ofList cryptoHelpers_pureUnlift_ok (k := 4) (by decide))
    · exact checkNoOracleCalls_sound allowPureUnlift_sound _ (ofList cryptoHelpers_pureUnlift_ok (k := 5) (by decide))
    · exact checkNoOracleCalls_sound allowPureUnlift_sound _ (ofList cryptoHelpers_pureUnlift_ok (k := 6) (by decide))
    · exact checkNoOracleCalls_sound allowPureUnlift_sound _ (ofList cryptoHelpers_pureUnlift_ok (k := 7) (by decide))
    · exact checkNoOracleCalls_sound allowPureUnlift_sound _ (ofList cryptoHelpers_pureUnlift_ok (k := 8) (by decide))
    · exact absurd hm (Nat.not_lt_of_ge (Nat.le_add_left 9 _))
  · rw [gdhFProg_get_findHonestPrin] at hfn; cases Option.some.inj hfn
    exact checkNoOracleCalls_sound allowPureUnlift_sound _ (ofList tailUnlift_ok (k := 0) (by decide))
  · rw [gdhFProg_get_isGameSpk] at hfn; cases Option.some.inj hfn
    exact checkNoOracleCalls_sound allowPureUnlift_sound _ (ofList tailUnlift_ok (k := 1) (by decide))
  · rw [gdhFProg_get_isGameOpk] at hfn; cases Option.some.inj hfn
    exact checkNoOracleCalls_sound allowPureUnlift_sound _ (ofList tailUnlift_ok (k := 2) (by decide))
  · rw [gdhFProg_get_sessionPartner] at hfn; cases Option.some.inj hfn
    exact checkNoOracleCalls_sound allowPureUnlift_sound _ (ofList tailUnlift_ok (k := 3) (by decide))
  · rw [gdhFProg_get_findPartner] at hfn; cases Option.some.inj hfn
    exact checkNoOracleCalls_sound allowPureUnlift_sound _ (ofList tailUnlift_ok (k := 4) (by decide))
  · rw [gdhFProg_get_evalRo] at hfn; cases Option.some.inj hfn
    exact checkNoOracleCalls_sound allowPureUnlift_sound _ (ofList tailUnlift_ok (k := 5) (by decide))

private theorem unlift_hasAvl (cfg : GdhCfg) (S : Setup) (b : QueryBudget) :
    HasAvlFns (unliftPrimCryptoProg cryptoBaseId (gdhFProg cfg S b)) avlBaseId := by
  intro i hi
  have h1 := gdhFProg_hasAvlFns cfg S b i hi
  have hlt : i < 5 := hi
  have hltSz : i < Array.size (gdhFProg cfg S b) := by
    rw [gdhFProg_array_size]; exact Nat.lt_trans hlt (by decide)
  have hNotGe : ¬ cryptoBaseId ≤ i := Nat.not_le_of_lt hlt
  rw [show avlBaseId + i = i from Nat.zero_add i] at h1 ⊢
  rw [unliftPrimCryptoProg, Array.getElem?_ofFn]
  simp only [hltSz, ↓reduceDIte, hNotGe]
  rw [← Array.getElem?_eq_getElem hltSz, h1]

private theorem unlift_get_sessionPartner (cfg : GdhCfg) (S : Setup) (b : QueryBudget) :
    (unliftPrimCryptoProg cryptoBaseId (gdhFProg cfg S b))[idGdhSessionPartner]? = some sessionPartnerFn := by
  have h1 := gdhFProg_get_sessionPartner cfg S b
  have hltSz : idGdhSessionPartner < Array.size (gdhFProg cfg S b) := by
    rw [gdhFProg_array_size]; decide
  rw [unliftPrimCryptoProg, Array.getElem?_ofFn]
  have hGe : cryptoBaseId ≤ idGdhSessionPartner := by decide
  have hNotLt : ¬ idGdhSessionPartner - cryptoBaseId < 19 := by decide
  simp only [hltSz, ↓reduceDIte, hGe, hNotLt]
  rw [← Array.getElem?_eq_getElem hltSz, h1]

section LiftedShcr

variable {ι : Type} {W : OracleSpec ι}
  {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
  {emitSig : (q : SigQuery) → OracleComp (unifSpec + W) Bytes}
  {emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool}
  {oracleSem : OracleHandler W} {qCostPrim qCostSig qCostDdh} {cS cB cH : Nat}

theorem eval_pow8Eq_gdh
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget) {fuel : Nat} (hFuel : 1 ≤ fuel) (x y : Bytes) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel (pow8EqFn cryptoBaseId).body
      (mkCalleeEnv [.bytes x, .bytes y]) (pow8EqSpec emitPrim x y)
      (fun eq e' c => e' 0 = .bool eq ∧ c.q ≤ 2 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → x.length ≤ maxB → y.length ≤ maxB →
          c.steps ≤ 2 * primUnitStep (cS + 2) maxB ∧ c.bulk ≤ 2 * primUnitBulk cB maxB + maxB ∧
          c.heap ≤ 2 * primUnitHeap (cH + 3) maxB)) := by
  unfold EvalOk
  rw [eval_pow8EqFn_sigDdh (gdhFProg_primSigDdhInstalled cfg S b)]
  exact eval_pow8Eq_ok (handlesPrimOracle_lower hO) (primCostBounded_lower hC.prim)
    (cryptoInstalled_unliftPrimCryptoProg (gdhFProg_primSigDdhInstalled cfg S b)) hFuel x y

theorem eval_sampleKemKeyGen_gdh
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget) {fuel : Nat} (hFuel : 1 ≤ fuel) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel (sampleKemKeyGenFn cryptoBaseId).body
      (mkCalleeEnv []) (sampleKemKeyGenSpec emitPrim)
      (fun kp e' c => e' 0 = bytesPairToFVal kp ∧ c.q ≤ 1 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
          kp.1.length ≤ 2 ^ 14 ∧ kp.2.length ≤ 2 ^ 14 ∧
          c.steps ≤ primUnitStep (cS + 2) maxB + 64 ∧ c.bulk ≤ primUnitBulk cB maxB ∧
          c.heap ≤ primUnitHeap (cH + 3) maxB + 64)) := by
  unfold EvalOk
  rw [eval_sampleKemKeyGenFn_sigDdh (gdhFProg_primSigDdhInstalled cfg S b)]
  exact eval_sampleKemKeyGen_ok (handlesPrimOracle_lower hO) (primCostBounded_lower hC.prim)
    (cryptoInstalled_unliftPrimCryptoProg (gdhFProg_primSigDdhInstalled cfg S b)) hFuel

theorem eval_checkBundleSigs_gdh
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget) {fuel : Nat} (hFuel : 1 ≤ fuel)
    (sigPkB spkB spkSig pqspkB pqspkSig : Bytes) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel (checkBundleSigsFn cryptoBaseId).body
      (mkCalleeEnv [.bytes sigPkB, .bytes spkB, .bytes spkSig, .bytes pqspkB, .bytes pqspkSig])
      (checkBundleSigsSpec emitPrim sigPkB spkB spkSig pqspkB pqspkSig)
      (fun ok e' c => e' 0 = .bool ok ∧ c.q ≤ 2 ∧
        (∀ {maxB : Nat}, 2 ^ 17 ≤ maxB →
          sigPkB.length ≤ maxB → spkB.length ≤ maxB → spkSig.length ≤ maxB →
          pqspkB.length ≤ maxB → pqspkSig.length ≤ maxB →
          c.steps ≤ 2 * primUnitStep (cS + 2) maxB ∧ c.bulk ≤ 2 * primUnitBulk cB maxB + 2 * maxB ∧
          c.heap ≤ 2 * primUnitHeap (cH + 3) maxB + 2 * maxB)) := by
  unfold EvalOk
  rw [eval_checkBundleSigsFn_sigDdh (gdhFProg_primSigDdhInstalled cfg S b)]
  exact eval_checkBundleSigs_ok (handlesPrimOracle_lower hO) (primCostBounded_lower hC.prim)
    (cryptoInstalled_unliftPrimCryptoProg (gdhFProg_primSigDdhInstalled cfg S b)) hFuel
    sigPkB spkB spkSig pqspkB pqspkSig

theorem eval_findHonestPrin_gdh
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    (ps : List (Nat × PrincipalEntry)) (ikB : Bytes) {fuel : Nat} (hFuel : ps.length + 2 ≤ fuel) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel findHonestPrinFn.body
      (mkCalleeEnv [.list (ps.map fun e => prinEntryToFVal e.1 e.2), .bytes ikB])
      (findHonestPrinSpec emitPrim ps ikB)
      (fun res e' c => e' 0 = optToFVal (fun e => prinEntryToFVal e.1 e.2) res ∧
        (∀ e, res = some e → e ∈ ps) ∧ c.q ≤ 2 * ps.length ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → ikB.length ≤ maxB →
          (∀ e ∈ ps, e.2.ikAPk.length ≤ maxB) →
          c.steps ≤ ps.length * (2 * primUnitStep (cS + 2) maxB + 20) + 12 ∧
          c.bulk ≤ ps.length * (2 * primUnitBulk cB maxB + maxB) ∧
          c.heap ≤ ps.length * (2 * primUnitHeap (cH + 3) maxB + 20) + 12)) := by
  unfold EvalOk
  have hU := gdhFProg_unlift_closed cfg S b idGdhFindHonestPrin findHonestPrinFn
    (Or.inr (Or.inr (Or.inl rfl))) (gdhFProg_get_findHonestPrin cfg S b)
  rw [evalFStmt_primSigDdh_eq_unlift oracleSem (gdhFProg_primSigDdhInstalled cfg S b)
    GdhPureUnliftSet (gdhFProg_unlift_closed cfg S b) fuel _ hU.1 hU.2]
  exact eval_findHonestPrinFn (handlesPrimOracle_lower hO) (primCostBounded_lower hC.prim)
    (cryptoInstalled_unliftPrimCryptoProg (gdhFProg_primSigDdhInstalled cfg S b)) ps ikB hFuel

theorem eval_isGameSpk_gdh
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    (spks : List ((Nat × Nat) × SpkBundleEntry)) (pk : Bytes) {fuel : Nat}
    (hFuel : spks.length + 2 ≤ fuel) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel isGameSpkFn.body
      (mkCalleeEnv [.list (spks.map fun e => spkEntryToFVal e.1 e.2), .bytes pk])
      (isGameSpkSpec emitPrim spks pk)
      (fun ok e' c => e' 0 = .bool ok ∧ c.q ≤ 2 * spks.length ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → pk.length ≤ maxB →
          (∀ e ∈ spks, e.2.spkPk.length ≤ maxB) →
          c.steps ≤ spks.length * (2 * primUnitStep (cS + 2) maxB + 20) + 12 ∧
          c.bulk ≤ spks.length * (2 * primUnitBulk cB maxB + maxB) ∧
          c.heap ≤ spks.length * (2 * primUnitHeap (cH + 3) maxB + 20) + 12)) := by
  unfold EvalOk
  have hU := gdhFProg_unlift_closed cfg S b idGdhIsGameSpk isGameSpkFn
    (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (gdhFProg_get_isGameSpk cfg S b)
  rw [evalFStmt_primSigDdh_eq_unlift oracleSem (gdhFProg_primSigDdhInstalled cfg S b)
    GdhPureUnliftSet (gdhFProg_unlift_closed cfg S b) fuel _ hU.1 hU.2]
  exact eval_isGameSpkFn (handlesPrimOracle_lower hO) (primCostBounded_lower hC.prim)
    (cryptoInstalled_unliftPrimCryptoProg (gdhFProg_primSigDdhInstalled cfg S b)) spks pk hFuel

theorem eval_isGameOpk_gdh
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    (opks : List ((Nat × Nat × Nat) × OpkEntry)) (pk : Bytes) {fuel : Nat}
    (hFuel : opks.length + 2 ≤ fuel) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel isGameOpkFn.body
      (mkCalleeEnv [.list (opks.map fun e => opkEntryToFVal e.1 e.2), .bytes pk])
      (isGameOpkSpec emitPrim opks pk)
      (fun ok e' c => e' 0 = .bool ok ∧ c.q ≤ 2 * opks.length ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → pk.length ≤ maxB →
          (∀ e ∈ opks, e.2.opkPk.length ≤ maxB) →
          c.steps ≤ opks.length * (2 * primUnitStep (cS + 2) maxB + 20) + 12 ∧
          c.bulk ≤ opks.length * (2 * primUnitBulk cB maxB + maxB) ∧
          c.heap ≤ opks.length * (2 * primUnitHeap (cH + 3) maxB + 20) + 12)) := by
  unfold EvalOk
  have hU := gdhFProg_unlift_closed cfg S b idGdhIsGameOpk isGameOpkFn
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (gdhFProg_get_isGameOpk cfg S b)
  rw [evalFStmt_primSigDdh_eq_unlift oracleSem (gdhFProg_primSigDdhInstalled cfg S b)
    GdhPureUnliftSet (gdhFProg_unlift_closed cfg S b) fuel _ hU.1 hU.2]
  exact eval_isGameOpkFn (handlesPrimOracle_lower hO) (primCostBounded_lower hC.prim)
    (cryptoInstalled_unliftPrimCryptoProg (gdhFProg_primSigDdhInstalled cfg S b)) opks pk hFuel

theorem eval_findPartner_gdh
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget) {α : Type} (enc : α → FVal)
    (pfOf : α → PartnerFields) (hEnc : ∀ x, HasPartnerFields (enc x) (pfOf x))
    (xs : List α) {vT : FVal} {target : PartnerFields} (hT : HasPartnerFields vT target)
    {fuel : Nat} (hFuel : xs.length + 3 ≤ fuel) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel findPartnerFn.body
      (mkCalleeEnv [.list (xs.map enc), vT]) (findPartnerSpec emitPrim pfOf xs target)
      (fun res e' c => e' 0 = optToFVal enc res ∧ (∀ x, res = some x → x ∈ xs) ∧
        c.q ≤ 8 * xs.length ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → target.bytesLe maxB →
          (∀ x ∈ xs, (pfOf x).bytesLe maxB) →
          c.steps ≤ xs.length * (8 * primUnitStep (cS + 2) maxB + 95) + 12 ∧
          c.bulk ≤ xs.length * (8 * primUnitBulk cB maxB + 7 * maxB) ∧
          c.heap ≤ xs.length * (8 * primUnitHeap (cH + 3) maxB + 95) + 12)) := by
  unfold EvalOk
  have hU := gdhFProg_unlift_closed cfg S b idGdhFindPartner findPartnerFn
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) (gdhFProg_get_findPartner cfg S b)
  rw [evalFStmt_primSigDdh_eq_unlift oracleSem (gdhFProg_primSigDdhInstalled cfg S b)
    GdhPureUnliftSet (gdhFProg_unlift_closed cfg S b) fuel _ hU.1 hU.2]
  exact eval_findPartnerFn (handlesPrimOracle_lower hO) (primCostBounded_lower hC.prim)
    (cryptoInstalled_unliftPrimCryptoProg (gdhFProg_primSigDdhInstalled cfg S b))
    (unlift_get_sessionPartner cfg S b) enc pfOf hEnc xs hT hFuel

theorem eval_evalRo_gdh (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    (t : AvlTree) (roCache : List (Bytes × DRKey)) (k : Bytes) (hwf : t.wf)
    (hSync : ∀ q, t.lookup q = (roCache.find? fun p => p.1 == q).map fun p => drKeyToFVal p.2)
    (hDRKey : t.AllKV fun _ v =>
      ∃ dk, v = drKeyToFVal dk ∧ dk.rootKey.length = 32 ∧ dk.chainKey.length = 32 ∧ dk.pqrKey.length = 32)
    {fuel : Nat} (hFuel : t.height + 3 ≤ fuel) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel evalRoFn.body (mkCalleeEnv [t.toFVal, .bytes k])
      (evalRoSpec (W := W) roCache k)
      (fun res e' c => ∃ t' : AvlTree, e' 0 = .tuple [drKeyToFVal res.1, t'.toFVal] ∧
        t'.wf ∧ t'.size ≤ t.size + 1 ∧
        (∀ q, t'.lookup q = (res.2.find? fun p => p.1 == q).map fun p => drKeyToFVal p.2) ∧
        t'.AllKV (fun _ v =>
          ∃ dk, v = drKeyToFVal dk ∧ dk.rootKey.length = 32 ∧ dk.chainKey.length = 32 ∧ dk.pqrKey.length = 32) ∧
        (∀ {maxB : Nat}, k.length ≤ maxB →
          t.AllKV (fun q v => q.length ≤ maxB ∧
            ∃ dk, v = drKeyToFVal dk ∧ dk.rootKey.length = 32 ∧ dk.chainKey.length = 32 ∧ dk.pqrKey.length = 32) →
          t'.AllKV (fun q v => q.length ≤ maxB ∧
            ∃ dk, v = drKeyToFVal dk ∧ dk.rootKey.length = 32 ∧ dk.chainKey.length = 32 ∧ dk.pqrKey.length = 32)) ∧
        res.1.rootKey.length = 32 ∧ res.1.chainKey.length = 32 ∧ res.1.pqrKey.length = 32 ∧
        c.q = 0 ∧
        c.steps ≤ 200 * (t.height + 1) + 130 ∧
        c.bulk ≤ 4 * (t.height + 1) * k.length ∧
        c.heap ≤ 140 * (t.height + 1) + 135) := by
  unfold EvalOk
  have hU := gdhFProg_unlift_closed cfg S b idGdhEvalRo evalRoFn
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))) (gdhFProg_get_evalRo cfg S b)
  rw [evalFStmt_primSigDdh_eq_unlift oracleSem (gdhFProg_primSigDdhInstalled cfg S b)
    GdhPureUnliftSet (gdhFProg_unlift_closed cfg S b) fuel _ hU.1 hU.2]
  exact eval_evalRoFn (unlift_hasAvl cfg S b)
    (cryptoInstalled_unliftPrimCryptoProg (gdhFProg_primSigDdhInstalled cfg S b))
    t roCache k hwf hSync hDRKey hFuel

end LiftedShcr

end

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalLifted
