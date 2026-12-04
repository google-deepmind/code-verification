/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.OpQueryModelSim  -- proof-setup: allow-public-import modelE, modelTbl and modelAdapterTbl appear in exported signatures
public import Computational.Proofs.WordRAM.Form1.ModelRunSim  -- proof-setup: allow-public-import SimBound and wQ appear in exported signatures
public import Computational.Proofs.WordRAM.Session.LiftCompileJ  -- proof-setup: allow-public-import BridgeCompatJ, liftRestRed and liftRestRed2 appear in exported signatures
public import Computational.Proofs.WordRAM.Compile.StatefulChal  -- proof-setup: allow-public-import implA appears in exported signatures
import Computational.Proofs.ReductionDsl.Soundness

/-!
# Op-query bounds of `liftRed` / `liftRed2` and `SimBound` bridge (SC1)

Untrusted, proofs only. Connects the static DSL cost and query bounds of `R` (before op-as-query
lifting) to:

1. **Static `Comp.queries` bounds of `liftE` / `liftC`**:
   * `liftC_queries_wOp_le_cost`: when every tabled op has `1 ≤ O.cost o`, the number of tabled
     op-queries (`wOp`) of `liftC … c` is at most `c.cost` (1x, with zero syntactic-overhead blowup).
   * `liftC_queries_wOrig`: original target queries (`wOrig wT`) of `liftC … c` equal `c.queries wT 0`.
2. **All-branch `IsQueryBoundP` bounds of `liftRed` / `liftRed2` (and `liftRestRed` / `liftRestRed2`)**,
   and their specialization to `modelCls ℓ Pt ιW` (`![qW, c]`): discharges the `hY`, `hY₁`, `hY₂`
   side conditions of `LiftCompile` / `LiftCompileJ` / `Composition.Link` from `R.totalCost q ≤ c`
   and `R`'s static target-query counts.
3. **`ModelTblOK` for `e2eTbl` / `modelTbl` and `adapterTbl` / `modelAdapterTbl`**, closed under
   `OpQTbl.none'` and `OpQTbl.sum`.
4. **`SimBound` bridge for compiled RAM transducers** (`simBound_of_kernel_eq`,
   `simBound_compileJ_of_isQueryBoundP`, `simBound_liftRestCompileB_modelCls1`):
   transfers `IsQueryBoundP` (or `R.totalCost qFuel ≤ c`) of the lifted DSL reduction across any
   wire-kernel equality (including both `compileRedB` and `withKindFuels (compileRedB …) ks`) to
   `SimBound` of the compiled RAM transducer along `ans`-branches, needing only the stateless
   answer-support condition `himpl` on `ans`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.LiftModelCaps

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec OracleRAMTransducer RAMMacros RAMSnapshot TransducerWireSpec)
open _root_.ReductionDsl (Sig Ty Ops Expr Comp Iface GameCodec CostedReduction
  TwoStageCostedReduction Mid isGameQuery atomicPureOps AtomicSymOp AtomicGroupOp AtomicSpqrKemOp
  AtomicPqxdhOp)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoGames.CKA (DHFun)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (MPrimG ModelPrimArgs modelCls)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed OpQ OpQTbl SampQTbl withOpQ qFree
  guardQ liftE liftC liftRed liftRed2 RestQ Iface.addRest inlRed_eval inlRed2_eval1 inlRed2_eval2)
open Computational.Proofs.ReductionDsl.OpQuerySess (OpQTbl.none' OpQTbl.sum curveTbl ptEncTbl
  ptDecTbl symTbl grpTbl spqrTbl adapterTbl)
open Computational.Proofs.ReductionDsl.OpQueryE2E (pqxdhTbl e2eTbl)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE modelPP modelPE modelTbl
  modelAdapterTbl)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs wireSpec wireBridge AnsPred)
open Computational.Proofs.WordRAM.Compile.Simulation (wireRedR)
open Computational.Proofs.WordRAM.Compile.GuardInv (AnswersInSInv)
open Computational.Proofs.WordRAM.Compile.StatefulChal (implA transducer_eval_eq_stateful_of_kernel)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompileRed (RedCode)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB RedHolesRB AllGameQueries
  compileRedB_kernel_eq_implA)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT wireBridgeT_toQueryImpl)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (BridgeCompatJ liftRestRed liftRestRed2)
open Computational.Proofs.WordRAM.Form1.ModelRunSim (cntSim run_simulateQ_cntSim_query_bind
  SimBound wQ simBound_of_isQueryBoundP)

/-! ## 1. Static `Comp.queries` bounds of `liftE` and `liftC` -/

section StaticQueries

variable {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
  (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')

/-- Tag weight counting `1` on tabled op-queries (`.inl _`) and `0` on samplers and original tags. -/
@[expose] def wOp : (withOpQ I Emb tbl stbl).Tag → ℕ :=
  Sum.elim (fun _ => 1) (fun _ => 0)

/-- Tag weight lifting `wT : I.Tag → ℕ` to original tags (`.inr (.inr g)`) and `0` elsewhere. -/
@[expose] def wOrig (wT : I.Tag → ℕ) : (withOpQ I Emb tbl stbl).Tag → ℕ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) wT)

variable {I Emb tbl stbl}

@[simp] theorem wOp_inl (g : {o : O.Op // (tbl o).isSome = true}) :
    wOp I Emb tbl stbl (.inl g) = 1 := rfl

@[simp] theorem wOp_inr (g : {s : I.smp.Samp // (stbl s).isSome = true} ⊕ I.Tag) :
    wOp I Emb tbl stbl (.inr g) = 0 := rfl

@[simp] theorem wOrig_inl (wT : I.Tag → ℕ) (g : {o : O.Op // (tbl o).isSome = true}) :
    wOrig I Emb tbl stbl wT (.inl g) = 0 := rfl

@[simp] theorem wOrig_inr_inl (wT : I.Tag → ℕ) (g : {s : I.smp.Samp // (stbl s).isSome = true}) :
    wOrig I Emb tbl stbl wT (.inr (.inl g)) = 0 := rfl

@[simp] theorem wOrig_inr_inr (wT : I.Tag → ℕ) (g : I.Tag) :
    wOrig I Emb tbl stbl wT (.inr (.inr g)) = wT g := rfl

private theorem mul_le_mul_left_add1 (K a b : ℕ) (h : a ≤ b) : K * a ≤ K * (b + 1) :=
  Nat.mul_le_mul_left K (by omega)

/-- When every tabled op has `1 ≤ O.cost o`, `liftE` emits at most `e.cost` tabled op-queries. -/
theorem liftE_queries_wOp_le_cost (hcost : ∀ o io, tbl o = some io → 1 ≤ O.cost o)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    (liftE I Emb tbl stbl e).queries (wOp I Emb tbl stbl) (fun _ => 0) ≤ e.cost := by
  induction e with
  | op o a iha =>
    by_cases h : (tbl o).isSome = true
    · obtain ⟨io, hio⟩ := Option.isSome_iff_exists.mp h
      have hc := hcost o io hio
      simp only [liftE, h, ↓reduceDIte, Comp.queries, wOp_inl, Expr.cost]
      omega
    · simp only [liftE, guardQ, h, ↓reduceDIte, Bool.false_eq_true]
      split_ifs <;> simp only [Comp.queries, Expr.cost] <;> omega
  | findB K l p ihl ihp | anyB K l p ihl ihp | mapB K l p ihl ihp =>
    have hm := mul_le_mul_left_add1 K _ _ ihp
    simp only [liftE, guardQ]
    split_ifs <;> simp only [Comp.queries, Expr.cost, Comp.renameM_queries] <;> omega
  | foldrB K l z f ihl ihz ihf =>
    have hm := mul_le_mul_left_add1 K _ _ ihf
    simp only [liftE, guardQ]
    split_ifs <;> simp only [Comp.queries, Expr.cost, Comp.wk2, Comp.renameM_queries] <;> omega
  | ite c a b ihc iha ihb | caseOpt c a b ihc iha ihb | caseSum c a b ihc iha ihb =>
    have hmx : max ((liftE I Emb tbl stbl a).queries (wOp I Emb tbl stbl) (fun _ => 0))
        ((liftE I Emb tbl stbl b).queries (wOp I Emb tbl stbl) (fun _ => 0)) ≤
        max a.cost b.cost := max_le_max iha ihb
    simp only [liftE, guardQ]
    split_ifs <;> simp only [Comp.queries, Expr.cost, Comp.wk1, Comp.renameM_queries] <;> omega
  | _ =>
    simp only [liftE, guardQ]
    try split_ifs
    all_goals
      simp only [Comp.queries, Expr.cost, Comp.wk1, Comp.wk2, Comp.renameM_queries,
        ReductionDsl.bits] at *
    all_goals omega

/-- When every tabled op has `1 ≤ O.cost o`, `liftC` emits at most `c.cost` tabled op-queries. -/
theorem liftC_queries_wOp_le_cost (hcost : ∀ o io, tbl o = some io → 1 ≤ O.cost o)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    (liftC I Emb tbl stbl c).queries (wOp I Emb tbl stbl) (fun _ => 0) ≤ c.cost := by
  induction c with
  | ret e =>
    have he := liftE_queries_wOp_le_cost (I := I) (Emb := Emb) (stbl := stbl) hcost e
    simp only [liftC, Comp.cost]
    omega
  | bind c k ihc ihk =>
    simp only [liftC, Comp.queries, Comp.cost]
    omega
  | ite b c d ihc ihd | caseOpt b c d ihc ihd | caseSum b c d ihc ihd =>
    have hb := liftE_queries_wOp_le_cost (I := I) (Emb := Emb) (stbl := stbl) hcost b
    have hmx := max_le_max ihc ihd
    simp only [liftC]
    split_ifs <;> simp only [Comp.queries, Comp.cost, Comp.wk1, Comp.renameM_queries] <;> omega
  | sample s e =>
    have he := liftE_queries_wOp_le_cost (I := I) (Emb := Emb) (stbl := stbl) hcost e
    simp only [liftC, Comp.cost]
    by_cases hs : (stbl s).isSome = true
    · rw [dite_eq_left_of_eq_true (eq_true hs)]
      by_cases hq : qFree tbl e = true <;>
        simp only [hq, ↓reduceIte, Bool.false_eq_true, Comp.queries, wOp_inr] <;> omega
    · rw [dite_eq_right_of_eq_false (eq_false hs)]
      by_cases hq : qFree tbl e = true <;>
        simp only [hq, ↓reduceIte, Bool.false_eq_true, Comp.queries] <;> omega
  | query g e =>
    have he := liftE_queries_wOp_le_cost (I := I) (Emb := Emb) (stbl := stbl) hcost e
    simp only [liftC, Comp.cost]
    by_cases hq : qFree tbl e = true <;>
      simp only [hq, ↓reduceIte, Bool.false_eq_true, Comp.queries, wOp_inr] <;> omega
  | iter n e body ih =>
    have he := liftE_queries_wOp_le_cost (I := I) (Emb := Emb) (stbl := stbl) hcost e
    have hm := mul_le_mul_left_add1 n _ _ ih
    simp only [liftC]
    split_ifs <;> simp only [Comp.queries, Comp.cost, Comp.renameM_queries] <;> omega
  | findM K l p ih | anyM K l p ih | mapM K l p ih =>
    have hl := liftE_queries_wOp_le_cost (I := I) (Emb := Emb) (stbl := stbl) hcost l
    have hm := mul_le_mul_left_add1 K _ _ ih
    simp only [liftC]
    split_ifs <;> simp only [Comp.queries, Comp.cost, Comp.renameM_queries] <;> omega
  | consumeFirstM K l p mk ih =>
    have hl := liftE_queries_wOp_le_cost (I := I) (Emb := Emb) (stbl := stbl) hcost l
    have hmk := liftE_queries_wOp_le_cost (I := I) (Emb := Emb) (stbl := stbl) hcost mk
    have hm : K * (liftE I Emb tbl stbl mk).queries (wOp I Emb tbl stbl) (fun _ => 0) +
        K * (liftC I Emb tbl stbl p).queries (wOp I Emb tbl stbl) (fun _ => 0) ≤
        K * (p.cost + mk.cost + 1) := by
      have hsum : (liftE I Emb tbl stbl mk).queries (wOp I Emb tbl stbl) (fun _ => 0) +
          (liftC I Emb tbl stbl p).queries (wOp I Emb tbl stbl) (fun _ => 0) ≤
          p.cost + mk.cost + 1 := by omega
      have hmul := Nat.mul_le_mul_left K hsum
      rw [Nat.mul_add] at hmul
      omega
    have hm0 := Nat.mul_le_mul_left K (show (liftC I Emb tbl stbl p).queries
        (wOp I Emb tbl stbl) (fun _ => 0) ≤ p.cost + mk.cost + 1 by omega)
    simp only [liftC]
    split_ifs <;>
      simp only [Comp.queries, Comp.cost, Comp.renameM_queries, Nat.add_zero, Nat.zero_add] <;>
      omega
  | foldM K l z f ih =>
    have hl := liftE_queries_wOp_le_cost (I := I) (Emb := Emb) (stbl := stbl) hcost l
    have hz := liftE_queries_wOp_le_cost (I := I) (Emb := Emb) (stbl := stbl) hcost z
    have hm := mul_le_mul_left_add1 K _ _ ih
    simp only [liftC]
    split_ifs <;> simp only [Comp.queries, Comp.cost, Comp.wk1, Comp.renameM_queries] <;> omega

/-- `liftE` emits no original target queries. -/
theorem liftE_queries_wOrig (wT : I.Tag → ℕ) {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    (liftE I Emb tbl stbl e).queries (wOrig I Emb tbl stbl wT) (fun _ => 0) = 0 := by
  induction e with
  | op o a iha =>
    by_cases h : (tbl o).isSome = true
    · simp [liftE, h, Comp.queries, iha]
    · simp only [liftE, guardQ, h, ↓reduceDIte, Bool.false_eq_true]
      split_ifs <;> simp [Comp.queries, iha]
  | _ =>
    simp only [liftE, guardQ]
    try split_ifs
    all_goals
      simp only [Comp.queries, Comp.wk1, Comp.wk2, Comp.renameM_queries, *]
    all_goals simp

/-- `liftC` preserves static original-tag query counts (`ws = 0`). -/
theorem liftC_queries_wOrig (wT : I.Tag → ℕ) {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    (liftC I Emb tbl stbl c).queries (wOrig I Emb tbl stbl wT) (fun _ => 0) =
      c.queries wT (fun _ => 0) := by
  induction c with
  | ret e =>
    simp [liftC, Comp.queries, liftE_queries_wOrig]
  | bind c k ihc ihk =>
    simp [liftC, Comp.queries, ihc, ihk]
  | ite b c d ihc ihd | caseOpt b c d ihc ihd | caseSum b c d ihc ihd =>
    simp only [liftC]
    split_ifs <;>
      simp [Comp.queries, Comp.wk1, Comp.renameM_queries, liftE_queries_wOrig, ihc, ihd]
  | sample s e =>
    simp only [liftC, Comp.queries]
    by_cases hs : (stbl s).isSome = true
    · rw [dite_eq_left_of_eq_true (eq_true hs)]
      by_cases hq : qFree tbl e = true <;>
        simp [hq, Comp.queries, liftE_queries_wOrig]
    · rw [dite_eq_right_of_eq_false (eq_false hs)]
      by_cases hq : qFree tbl e = true <;>
        simp [hq, Comp.queries, liftE_queries_wOrig]
  | query g e =>
    simp only [liftC, Comp.queries]
    by_cases hq : qFree tbl e = true <;>
      simp [hq, Comp.queries, liftE_queries_wOrig]
  | iter n e body ih | findM K e body ih | anyM K e body ih | mapM K e body ih =>
    simp only [liftC]
    split_ifs <;> simp [Comp.queries, Comp.renameM_queries, liftE_queries_wOrig, ih]
  | consumeFirstM K l p mk ih =>
    simp only [liftC]
    split_ifs <;> simp [Comp.queries, Comp.renameM_queries, liftE_queries_wOrig, ih]
  | foldM K l z f ih =>
    simp only [liftC]
    split_ifs <;> simp [Comp.queries, Comp.wk1, Comp.renameM_queries, liftE_queries_wOrig, ih]

/-- **1x op-query bound on `liftRed`**: tabled op-queries of `liftRed … R` are at most
`R.totalCost q`. -/
theorem liftRed_totalQueries_wOp_le_totalCost {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S} (hcost : ∀ o io, tbl o = some io → 1 ≤ O.cost o)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (q : ℕ) :
    (liftRed I Emb tbl stbl R).totalQueries (wOp I Emb tbl stbl) (fun _ => 0) q ≤
      R.totalCost q := by
  have hi := liftC_queries_wOp_le_cost (I := I) (Emb := Emb) (stbl := stbl) hcost R.init
  have hh := liftC_queries_wOp_le_cost (I := I) (Emb := Emb) (stbl := stbl) hcost R.handle
  have hf := liftC_queries_wOp_le_cost (I := I) (Emb := Emb) (stbl := stbl) hcost R.finish
  have hm : (liftC I Emb tbl stbl R.handle).queries (wOp I Emb tbl stbl) (fun _ => 0) ≤
      max I.uCost (R.handle.cost + Cd.codecCost) :=
    le_trans (by omega) (le_max_right _ _)
  have hqm := Nat.mul_le_mul_left q hm
  simp only [CostedReduction.totalQueries, CostedReduction.totalCost, liftRed]
  omega

/-- Stage-1 tabled op-queries of `liftRed2 … R` are at most `R.totalCost q`. -/
theorem liftRed2_stage1_queries_wOp_le_totalCost {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S} (hcost : ∀ o io, tbl o = some io → 1 ≤ O.cost o)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (q : ℕ) :
    (liftRed2 I Emb tbl stbl R).init.queries (wOp I Emb tbl stbl) (fun _ => 0) +
      q * (liftRed2 I Emb tbl stbl R).handlePre.queries (wOp I Emb tbl stbl) (fun _ => 0) +
      (liftRed2 I Emb tbl stbl R).chDone.queries (wOp I Emb tbl stbl) (fun _ => 0) ≤
      R.totalCost q := by
  have hi := liftC_queries_wOp_le_cost (I := I) (Emb := Emb) (stbl := stbl) hcost R.init
  have hp := liftC_queries_wOp_le_cost (I := I) (Emb := Emb) (stbl := stbl) hcost R.handlePre
  have hc := liftC_queries_wOp_le_cost (I := I) (Emb := Emb) (stbl := stbl) hcost R.chDone
  have hm : (liftC I Emb tbl stbl R.handlePre).queries (wOp I Emb tbl stbl) (fun _ => 0) ≤
      max I.uCost (max R.handlePre.cost R.handlePost.cost + Cd.codecCost) :=
    le_trans (le_trans hp (le_max_left _ _)) (le_trans (Nat.le_add_right _ _) (le_max_right _ _))
  have hqm := Nat.mul_le_mul_left q hm
  have hcm : (liftC I Emb tbl stbl R.chDone).queries (wOp I Emb tbl stbl) (fun _ => 0) ≤
      max R.chDone.cost R.resume.cost := le_trans hc (le_max_left _ _)
  simp only [TwoStageCostedReduction.totalCost, liftRed2]
  omega

/-- Stage-2 tabled op-queries of `liftRed2 … R` are at most `R.totalCost q`. -/
theorem liftRed2_stage2_queries_wOp_le_totalCost {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S} (hcost : ∀ o io, tbl o = some io → 1 ≤ O.cost o)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (q : ℕ) :
    (liftRed2 I Emb tbl stbl R).resume.queries (wOp I Emb tbl stbl) (fun _ => 0) +
      q * (liftRed2 I Emb tbl stbl R).handlePost.queries (wOp I Emb tbl stbl) (fun _ => 0) +
      (liftRed2 I Emb tbl stbl R).finish.queries (wOp I Emb tbl stbl) (fun _ => 0) ≤
      R.totalCost q := by
  have hr := liftC_queries_wOp_le_cost (I := I) (Emb := Emb) (stbl := stbl) hcost R.resume
  have hp := liftC_queries_wOp_le_cost (I := I) (Emb := Emb) (stbl := stbl) hcost R.handlePost
  have hf := liftC_queries_wOp_le_cost (I := I) (Emb := Emb) (stbl := stbl) hcost R.finish
  have hm : (liftC I Emb tbl stbl R.handlePost).queries (wOp I Emb tbl stbl) (fun _ => 0) ≤
      max I.uCost (max R.handlePre.cost R.handlePost.cost + Cd.codecCost) :=
    le_trans (le_trans hp (le_max_right _ _)) (le_trans (Nat.le_add_right _ _) (le_max_right _ _))
  have hqm := Nat.mul_le_mul_left q hm
  have hrm : (liftC I Emb tbl stbl R.resume).queries (wOp I Emb tbl stbl) (fun _ => 0) ≤
      max R.chDone.cost R.resume.cost := le_trans hr (le_max_right _ _)
  simp only [TwoStageCostedReduction.totalCost, liftRed2]
  omega

/-- Original-tag `totalQueries` of `liftRed … R` equals `R.totalQueries`. -/
theorem liftRed_totalQueries_wOrig {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S} (wT : I.Tag → ℕ)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (q : ℕ) :
    (liftRed I Emb tbl stbl R).totalQueries (wOrig I Emb tbl stbl wT) (fun _ => 0) q =
      R.totalQueries wT (fun _ => 0) q := by
  simp only [CostedReduction.totalQueries, liftRed, liftC_queries_wOrig]

/-- Stage-1 original-tag queries of `liftRed2 … R`. -/
theorem liftRed2_stage1_queries_wOrig {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S} (wT : I.Tag → ℕ)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (q : ℕ) :
    (liftRed2 I Emb tbl stbl R).init.queries (wOrig I Emb tbl stbl wT) (fun _ => 0) +
      q * (liftRed2 I Emb tbl stbl R).handlePre.queries (wOrig I Emb tbl stbl wT) (fun _ => 0) +
      (liftRed2 I Emb tbl stbl R).chDone.queries (wOrig I Emb tbl stbl wT) (fun _ => 0) =
      R.init.queries wT (fun _ => 0) + q * R.handlePre.queries wT (fun _ => 0) +
        R.chDone.queries wT (fun _ => 0) := by
  simp only [liftRed2, liftC_queries_wOrig]

/-- Stage-2 original-tag queries of `liftRed2 … R` are at most `R.totalQueries wT 0 q`. -/
theorem liftRed2_stage2_queries_wOrig_le_totalQueries {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S} (wT : I.Tag → ℕ)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (q : ℕ) :
    (liftRed2 I Emb tbl stbl R).resume.queries (wOrig I Emb tbl stbl wT) (fun _ => 0) +
      q * (liftRed2 I Emb tbl stbl R).handlePost.queries (wOrig I Emb tbl stbl wT) (fun _ => 0) +
      (liftRed2 I Emb tbl stbl R).finish.queries (wOrig I Emb tbl stbl wT) (fun _ => 0) ≤
      R.totalQueries wT (fun _ => 0) q := by
  simp only [liftRed2, liftC_queries_wOrig, TwoStageCostedReduction.totalQueries]
  have h1 : R.resume.queries wT (fun _ => 0) ≤
      max (R.chDone.queries wT (fun _ => 0)) (R.resume.queries wT (fun _ => 0)) :=
    le_max_right _ _
  have h2 : q * R.handlePost.queries wT (fun _ => 0) ≤
      q * max (R.handlePre.queries wT (fun _ => 0)) (R.handlePost.queries wT (fun _ => 0)) :=
    Nat.mul_le_mul_left q (le_max_right _ _)
  omega

end StaticQueries

/-! ## 2. Semantic `IsQueryBoundP` bounds of `liftRed` and `liftRed2` -/

section SemanticBounds

variable {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
  {I : Iface S T} {Emb : TEmbed T T'} {tbl : OpQTbl O T'} {stbl : SampQTbl I T'}
  {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}

theorem isQueryBoundP_simulateQ_emb_zero (P : ι' → Prop) [DecidablePred P]
    {α : Type} {X : OracleComp T α} (hX : X.IsQueryBoundP (fun i => P (Emb.emb i)) 0) :
    (simulateQ Emb.impl X).IsQueryBoundP P 0 := by
  induction X using OracleComp.inductionOn with
  | pure a => simp
  | query_bind i k ih =>
    rw [isQueryBoundP_query_bind_iff] at hX
    have hi : ¬ P (Emb.emb i) := hX.1.resolve_right (Nat.lt_irrefl 0)
    have hk : ∀ u, (k u).IsQueryBoundP (fun j => P (Emb.emb j)) 0 := fun u => by
      simpa [hi] using hX.2 u
    simp only [simulateQ_bind, simulateQ_spec_query, TEmbed.impl, map_eq_bind_pure_comp,
      Function.comp, bind_assoc, pure_bind]
    rw [isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl hi, fun u => by simpa [hi] using ih (Emb.cast i u) (hk (Emb.cast i u))⟩

theorem fwdU_withOpQ_isQueryBoundP_zero (P : ι' → Prop) [DecidablePred P]
    (hU : ∀ n, (I.fwdU n).IsQueryBoundP (fun i => P (Emb.emb i)) 0) (n : ℕ) :
    ((withOpQ I Emb tbl stbl).fwdU n).IsQueryBoundP P 0 :=
  isQueryBoundP_simulateQ_emb_zero P (hU n)

private theorem isGameQuery_iff_isRight (q : (unifSpec + G).Domain) :
    isGameQuery q ↔ q.isRight = true := by
  cases q <;> simp [isGameQuery]

/-- **All-branch op-query bound on `liftRed.eval`**: if `P` holds on neither coins nor embedded
original queries (and `stbl` is empty), then `P`-queries of `(liftRed … R).eval Adv x` are bounded
by `R.totalCost qFuel`. -/
theorem liftRed_eval_isQueryBoundP_op (P : ι' → Prop) [DecidablePred P]
    (hcost : ∀ o io, tbl o = some io → 1 ≤ O.cost o)
    (hstbl : ∀ s, stbl s = none)
    (hU : ∀ n, (I.fwdU n).IsQueryBoundP (fun i => P (Emb.emb i)) 0)
    (horig : ∀ g x, ¬ P (Emb.emb (I.enc g x)))
    (R : CostedReduction O I G Cd rIn aIn aOut out)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) {qFuel c : ℕ}
    (hQ : ∀ a, IsQueryBoundP (Adv a) (fun q => q.isRight = true) qFuel)
    (hc : R.totalCost qFuel ≤ c) (x : rIn.denote) :
    IsQueryBoundP ((liftRed I Emb tbl stbl R).eval Adv x) P c := by
  refine ((liftRed I Emb tbl stbl R).queryBound_eval P (wOp I Emb tbl stbl) (fun _ => 0) ?_
    (fwdU_withOpQ_isQueryBoundP_zero P hU) Adv qFuel
    (fun a => IsQueryBoundP.of_imp (fun q h => (isGameQuery_iff_isRight q).1 h) (hQ a)) x).mono
    ((liftRed_totalQueries_wOp_le_totalCost hcost R qFuel).trans hc)
  rintro (g | (⟨s, hs⟩ | g)) z hp
  · simp [wOp]
  · simp [hstbl s] at hs
  · exact absurd hp (horig g z)

/-- **All-branch op-query bound on `liftRed2.eval1`** (no `Adv` hypothesis needed). -/
theorem liftRed2_eval1_isQueryBoundP_op (P : ι' → Prop) [DecidablePred P]
    (hcost : ∀ o io, tbl o = some io → 1 ≤ O.cost o)
    (hstbl : ∀ s, stbl s = none)
    (hU : ∀ n, (I.fwdU n).IsQueryBoundP (fun i => P (Emb.emb i)) 0)
    (horig : ∀ g x, ¬ P (Emb.emb (I.enc g x)))
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote)
    {q₁ c : ℕ} (dflt : aOut.denote) (hc : R.totalCost q₁ ≤ c) :
    IsQueryBoundP ((liftRed2 I Emb tbl stbl R).eval1 Adv x q₁ dflt) P c := by
  refine ((liftRed2 I Emb tbl stbl R).eval1_queryBound P (wOp I Emb tbl stbl) (fun _ => 0) ?_
    (fwdU_withOpQ_isQueryBoundP_zero P hU) Adv x q₁ dflt).mono
    ((liftRed2_stage1_queries_wOp_le_totalCost hcost R q₁).trans hc)
  rintro (g | (⟨s, hs⟩ | g)) z hp
  · simp [wOp]
  · simp [hstbl s] at hs
  · exact absurd hp (horig g z)

/-- **All-branch op-query bound on `liftRed2.eval2`** (unconditional in `m` and `y`). -/
theorem liftRed2_eval2_isQueryBoundP_op (P : ι' → Prop) [DecidablePred P]
    (hcost : ∀ o io, tbl o = some io → 1 ≤ O.cost o)
    (hstbl : ∀ s, stbl s = none)
    (hU : ∀ n, (I.fwdU n).IsQueryBoundP (fun i => P (Emb.emb i)) 0)
    (horig : ∀ g x, ¬ P (Emb.emb (I.enc g x)))
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (m : Mid G aOut.denote R.π.denote R.σ.denote ch.denote) (y : rIn2.denote)
    {q₂ c : ℕ} (dflt : aOut.denote) (hc : R.totalCost q₂ ≤ c) :
    IsQueryBoundP ((liftRed2 I Emb tbl stbl R).eval2 m y q₂ dflt) P c := by
  refine ((liftRed2 I Emb tbl stbl R).eval2_queryBound P (wOp I Emb tbl stbl) (fun _ => 0) ?_
    (fwdU_withOpQ_isQueryBoundP_zero P hU) m y q₂ dflt).mono
    ((liftRed2_stage2_queries_wOp_le_totalCost hcost R q₂).trans hc)
  rintro (g | (⟨s, hs⟩ | g)) z hp
  · simp [wOp]
  · simp [hstbl s] at hs
  · exact absurd hp (horig g z)

/-- **All-branch original-query bound on `liftRed.eval`**: if `P` never holds on tabled ops (and
`stbl` is empty), then `P`-queries of `(liftRed … R).eval Adv x` are bounded by
`R.totalQueries 1 0 qFuel`. -/
theorem liftRed_eval_isQueryBoundP_orig (P : ι' → Prop) [DecidablePred P]
    (hop : ∀ o io, tbl o = some io → ∀ x, ¬ P (io.q x))
    (hstbl : ∀ s, stbl s = none)
    (hU : ∀ n, (I.fwdU n).IsQueryBoundP (fun i => P (Emb.emb i)) 0)
    (R : CostedReduction O I G Cd rIn aIn aOut out)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) {qFuel qW : ℕ}
    (hQ : ∀ a, IsQueryBoundP (Adv a) (fun q => q.isRight = true) qFuel)
    (hqW : R.totalQueries (fun _ => 1) (fun _ => 0) qFuel ≤ qW) (x : rIn.denote) :
    IsQueryBoundP ((liftRed I Emb tbl stbl R).eval Adv x) P qW := by
  refine ((liftRed I Emb tbl stbl R).queryBound_eval P (wOrig I Emb tbl stbl (fun _ => 1))
    (fun _ => 0) ?_ (fwdU_withOpQ_isQueryBoundP_zero P hU) Adv qFuel
    (fun a => IsQueryBoundP.of_imp (fun q h => (isGameQuery_iff_isRight q).1 h) (hQ a)) x).mono
    (by rw [liftRed_totalQueries_wOrig]; exact hqW)
  rintro (⟨o, ho⟩ | (⟨s, hs⟩ | g)) z hp
  · obtain ⟨io, hio⟩ := Option.isSome_iff_exists.mp ho
    exact absurd (by simpa [withOpQ, hio] using hp) (hop o io hio z)
  · simp [hstbl s] at hs
  · simp [wOrig]

/-- **All-branch original-query bound on `liftRed2.eval1`**. -/
theorem liftRed2_eval1_isQueryBoundP_orig (P : ι' → Prop) [DecidablePred P]
    (hop : ∀ o io, tbl o = some io → ∀ x, ¬ P (io.q x))
    (hstbl : ∀ s, stbl s = none)
    (hU : ∀ n, (I.fwdU n).IsQueryBoundP (fun i => P (Emb.emb i)) 0)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote)
    {q₁ qW₁ : ℕ} (dflt : aOut.denote)
    (hqW₁ : R.init.queries (fun _ => 1) (fun _ => 0) +
      q₁ * R.handlePre.queries (fun _ => 1) (fun _ => 0) +
      R.chDone.queries (fun _ => 1) (fun _ => 0) ≤ qW₁) :
    IsQueryBoundP ((liftRed2 I Emb tbl stbl R).eval1 Adv x q₁ dflt) P qW₁ := by
  refine ((liftRed2 I Emb tbl stbl R).eval1_queryBound P (wOrig I Emb tbl stbl (fun _ => 1))
    (fun _ => 0) ?_ (fwdU_withOpQ_isQueryBoundP_zero P hU) Adv x q₁ dflt).mono
    (by rw [liftRed2_stage1_queries_wOrig]; exact hqW₁)
  rintro (⟨o, ho⟩ | (⟨s, hs⟩ | g)) z hp
  · obtain ⟨io, hio⟩ := Option.isSome_iff_exists.mp ho
    exact absurd (by simpa [withOpQ, hio] using hp) (hop o io hio z)
  · simp [hstbl s] at hs
  · simp [wOrig]

/-- **All-branch original-query bound on `liftRed2.eval2`**. -/
theorem liftRed2_eval2_isQueryBoundP_orig (P : ι' → Prop) [DecidablePred P]
    (hop : ∀ o io, tbl o = some io → ∀ x, ¬ P (io.q x))
    (hstbl : ∀ s, stbl s = none)
    (hU : ∀ n, (I.fwdU n).IsQueryBoundP (fun i => P (Emb.emb i)) 0)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (m : Mid G aOut.denote R.π.denote R.σ.denote ch.denote) (y : rIn2.denote)
    {q₂ qW₂ : ℕ} (dflt : aOut.denote)
    (hqW₂ : R.totalQueries (fun _ => 1) (fun _ => 0) q₂ ≤ qW₂) :
    IsQueryBoundP ((liftRed2 I Emb tbl stbl R).eval2 m y q₂ dflt) P qW₂ := by
  refine ((liftRed2 I Emb tbl stbl R).eval2_queryBound P (wOrig I Emb tbl stbl (fun _ => 1))
    (fun _ => 0) ?_ (fwdU_withOpQ_isQueryBoundP_zero P hU) m y q₂ dflt).mono
    ((liftRed2_stage2_queries_wOrig_le_totalQueries (fun _ => 1) R q₂).trans hqW₂)
  rintro (⟨o, ho⟩ | (⟨s, hs⟩ | g)) z hp
  · obtain ⟨io, hio⟩ := Option.isSome_iff_exists.mp ho
    exact absurd (by simpa [withOpQ, hio] using hp) (hop o io hio z)
  · simp [hstbl s] at hs
  · simp [wOrig]

end SemanticBounds

/-! ## 3. Specialization to `modelCls ℓ Pt ιW` and concrete `OpQTbl`s -/

section ModelCls

variable {ℓ : ℕ} {Pt : Type} {ιW : Type} {W : OracleSpec ιW}

/-- Table invariant for composition op-tables: every tabled op costs at least `1` and never emits a
class-`0` (`W`) query. -/
@[expose] def ModelTblOK {S : Sig} {O : Ops S}
    (tbl : OpQTbl O (unifSpec + (MPrimG ℓ Pt + W))) : Prop :=
  ∀ (o : O.Op) (io : OpQ O (unifSpec + (MPrimG ℓ Pt + W)) o), tbl o = some io →
    1 ≤ O.cost o ∧ ∀ x, modelCls ℓ Pt ιW 0 (io.q x) = false

theorem ModelTblOK.none' {S : Sig} (O : Ops S) :
    ModelTblOK (W := W) (OpQTbl.none' (T' := unifSpec + (MPrimG ℓ Pt + W)) O) := by
  intro _ _ h; cases h

theorem ModelTblOK.sum {S : Sig} {O₁ O₂ : Ops S}
    {t₁ : OpQTbl O₁ (unifSpec + (MPrimG ℓ Pt + W))}
    {t₂ : OpQTbl O₂ (unifSpec + (MPrimG ℓ Pt + W))}
    (h₁ : ModelTblOK (W := W) t₁) (h₂ : ModelTblOK (W := W) t₂) :
    ModelTblOK (W := W) (OpQTbl.sum t₁ t₂) := by
  rintro (o | o) io h
  · simp only [OpQTbl.sum, Option.map_eq_some_iff] at h
    obtain ⟨e, he, rfl⟩ := h
    exact h₁ o e he
  · simp only [OpQTbl.sum, Option.map_eq_some_iff] at h
    obtain ⟨e, he, rfl⟩ := h
    exact h₂ o e he
private theorem modelCls1_modelE_false (i : ℕ ⊕ ιW) :
    modelCls ℓ Pt ιW 1 ((modelE ℓ Pt W).emb i) = false := by
  cases i <;> rfl

private theorem modelCls0_modelE_iff_wQ (i : ℕ ⊕ ιW) :
    modelCls ℓ Pt ιW 0 ((modelE ℓ Pt W).emb i) = true ↔ wQ ιW i := by
  cases i <;> simp [modelE, TEmbed.mid, modelCls, wQ]

private theorem isQueryBoundP_Pure_false {ι₀ : Type} {spec₀ : OracleSpec ι₀} {α : Type}
    (X : OracleComp spec₀ α) : X.IsQueryBoundP (fun _ => False) 0 := by
  induction X using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind t _ ih =>
    rw [isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl id, fun u => by simp [ih u]⟩

/-- **Class-`1` (primitive) bound on `liftRed.eval`** (no hypothesis on `I.fwdU` needed). -/
theorem liftRed_modelCls1_bound {S : Sig} {O : Ops S} {I : Iface S (unifSpec + W)}
    {tbl : OpQTbl O (unifSpec + (MPrimG ℓ Pt + W))}
    {stbl : SampQTbl I (unifSpec + (MPrimG ℓ Pt + W))}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (hcost : ∀ o io, tbl o = some io → 1 ≤ O.cost o) (hstbl : ∀ s, stbl s = none := by intro _; rfl)
    (R : CostedReduction O I G Cd rIn aIn aOut out)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) {qFuel c : ℕ}
    (hQ : ∀ a, IsQueryBoundP (Adv a) (fun q => q.isRight = true) qFuel)
    (hc : R.totalCost qFuel ≤ c) (x : rIn.denote) :
    IsQueryBoundP ((liftRed I (modelE ℓ Pt W) tbl stbl R).eval Adv x)
      (fun i => modelCls ℓ Pt ιW 1 i = true) c :=
  liftRed_eval_isQueryBoundP_op (fun i => modelCls ℓ Pt ιW 1 i = true) hcost hstbl
    (fun n => by simp [modelCls1_modelE_false, isQueryBoundP_Pure_false (I.fwdU n)])
    (fun g z => by simp [modelCls1_modelE_false]) R Adv hQ hc x

/-- **Full `![qW, c]` `modelCls` bounds (`hY`) on `liftRed.eval`**, matching
`Composition.Link.modelRun_liftCompileB_eq` and `LiftCompileJ.liftRest_capQ_eq`. -/
theorem liftRed_modelCls_bounds {S : Sig} {O : Ops S} {I : Iface S (unifSpec + W)}
    {tbl : OpQTbl O (unifSpec + (MPrimG ℓ Pt + W))}
    {stbl : SampQTbl I (unifSpec + (MPrimG ℓ Pt + W))}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (htbl : ModelTblOK (W := W) tbl) (hstbl : ∀ s, stbl s = none := by intro _; rfl)
    (hU : ∀ n, (I.fwdU n).IsQueryBoundP (wQ ιW) 0)
    (R : CostedReduction O I G Cd rIn aIn aOut out)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) {qFuel qW c : ℕ}
    (hQ : ∀ a, IsQueryBoundP (Adv a) (fun q => q.isRight = true) qFuel)
    (hqW : R.totalQueries (fun _ => 1) (fun _ => 0) qFuel ≤ qW)
    (hc : R.totalCost qFuel ≤ c) (x : rIn.denote) :
    ∀ j : Fin 2, IsQueryBoundP ((liftRed I (modelE ℓ Pt W) tbl stbl R).eval Adv x)
      (fun i => modelCls ℓ Pt ιW j i = true) (![qW, c] j) :=
  Fin.forall_fin_two.2 ⟨liftRed_eval_isQueryBoundP_orig _
      (fun o io h x => by simp [(htbl o io h).2 x]) hstbl
      (fun n => IsQueryBoundP.of_imp (fun i hi => (modelCls0_modelE_iff_wQ i).1 hi) (hU n))
      R Adv hQ hqW x,
    liftRed_modelCls1_bound (fun o io h => (htbl o io h).1) hstbl R Adv hQ hc x⟩

/-- **Full `![qW₁, c]` `modelCls` bounds (`hY₁`) on `liftRed2.eval1`**, matching
`Composition.Link.modelRun_liftCompile2B_pair_eq`. -/
theorem liftRed2_eval1_modelCls_bounds {S : Sig} {O : Ops S} {I : Iface S (unifSpec + W)}
    {tbl : OpQTbl O (unifSpec + (MPrimG ℓ Pt + W))}
    {stbl : SampQTbl I (unifSpec + (MPrimG ℓ Pt + W))}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}
    (htbl : ModelTblOK (W := W) tbl) (hstbl : ∀ s, stbl s = none := by intro _; rfl)
    (hU : ∀ n, (I.fwdU n).IsQueryBoundP (wQ ιW) 0)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote)
    {q₁ qW₁ c : ℕ} (dflt : aOut.denote)
    (hqW₁ : R.init.queries (fun _ => 1) (fun _ => 0) +
      q₁ * R.handlePre.queries (fun _ => 1) (fun _ => 0) +
      R.chDone.queries (fun _ => 1) (fun _ => 0) ≤ qW₁)
    (hc : R.totalCost q₁ ≤ c) :
    ∀ j : Fin 2, IsQueryBoundP ((liftRed2 I (modelE ℓ Pt W) tbl stbl R).eval1 Adv x q₁ dflt)
      (fun i => modelCls ℓ Pt ιW j i = true) (![qW₁, c] j) :=
  Fin.forall_fin_two.2 ⟨liftRed2_eval1_isQueryBoundP_orig _
      (fun o io h z => by simp [(htbl o io h).2 z]) hstbl
      (fun n => IsQueryBoundP.of_imp (fun i hi => (modelCls0_modelE_iff_wQ i).1 hi) (hU n))
      R Adv x dflt hqW₁,
    liftRed2_eval1_isQueryBoundP_op _ (fun o io h => (htbl o io h).1) hstbl
      (fun n => by simp [modelCls1_modelE_false, isQueryBoundP_Pure_false (I.fwdU n)])
      (fun g z => by simp [modelCls1_modelE_false]) R Adv x dflt hc⟩

/-- **Full `![qW₂, c]` `modelCls` bounds (`hY₂`) on `liftRed2.eval2`** (all `m, y`), matching
`Composition.Link.modelRun_liftCompile2B_pair_eq`. -/
theorem liftRed2_eval2_modelCls_bounds {S : Sig} {O : Ops S} {I : Iface S (unifSpec + W)}
    {tbl : OpQTbl O (unifSpec + (MPrimG ℓ Pt + W))}
    {stbl : SampQTbl I (unifSpec + (MPrimG ℓ Pt + W))}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}
    (htbl : ModelTblOK (W := W) tbl) (hstbl : ∀ s, stbl s = none := by intro _; rfl)
    (hU : ∀ n, (I.fwdU n).IsQueryBoundP (wQ ιW) 0)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (m : Mid G aOut.denote R.π.denote R.σ.denote ch.denote) (y : rIn2.denote)
    {q₂ qW₂ c : ℕ} (dflt : aOut.denote)
    (hqW₂ : R.totalQueries (fun _ => 1) (fun _ => 0) q₂ ≤ qW₂)
    (hc : R.totalCost q₂ ≤ c) :
    ∀ j : Fin 2, IsQueryBoundP ((liftRed2 I (modelE ℓ Pt W) tbl stbl R).eval2 m y q₂ dflt)
      (fun i => modelCls ℓ Pt ιW j i = true) (![qW₂, c] j) :=
  Fin.forall_fin_two.2 ⟨liftRed2_eval2_isQueryBoundP_orig _
      (fun o io h z => by simp [(htbl o io h).2 z]) hstbl
      (fun n => IsQueryBoundP.of_imp (fun i hi => (modelCls0_modelE_iff_wQ i).1 hi) (hU n))
      R m y dflt hqW₂,
    liftRed2_eval2_isQueryBoundP_op _ (fun o io h => (htbl o io h).1) hstbl
      (fun n => by simp [modelCls1_modelE_false, isQueryBoundP_Pure_false (I.fwdU n)])
      (fun g z => by simp [modelCls1_modelE_false]) R m y dflt hc⟩

/-- `liftRestRed2.eval1` version of `liftRed2_eval1_modelCls_bounds` (for `LiftCompileJ`). -/
theorem liftRestRed2_eval1_modelCls_bounds {S : Sig} {O : Ops S} {I : Iface S (unifSpec + W)}
    {tbl : OpQTbl O (unifSpec + (MPrimG ℓ Pt + W))}
    {stbl : SampQTbl I (unifSpec + (MPrimG ℓ Pt + W))}
    {Rt : RestQ S (unifSpec + (MPrimG ℓ Pt + W))}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}
    (htbl : ModelTblOK (W := W) tbl) (hstbl : ∀ s, stbl s = none := by intro _; rfl)
    (hU : ∀ n, (I.fwdU n).IsQueryBoundP (wQ ιW) 0)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote)
    {q₁ qW₁ c : ℕ} (dflt : aOut.denote)
    (hqW₁ : R.init.queries (fun _ => 1) (fun _ => 0) +
      q₁ * R.handlePre.queries (fun _ => 1) (fun _ => 0) +
      R.chDone.queries (fun _ => 1) (fun _ => 0) ≤ qW₁)
    (hc : R.totalCost q₁ ≤ c) :
    ∀ j : Fin 2, IsQueryBoundP
      ((liftRestRed2 I (modelE ℓ Pt W) tbl stbl Rt R).eval1 Adv x q₁ dflt)
      (fun i => modelCls ℓ Pt ιW j i = true) (![qW₁, c] j) := by
  simpa only [liftRestRed2, inlRed2_eval1] using
    liftRed2_eval1_modelCls_bounds htbl hstbl hU R Adv x dflt hqW₁ hc

/-- `liftRestRed2.eval2` version of `liftRed2_eval2_modelCls_bounds` (for `LiftCompileJ`). -/
theorem liftRestRed2_eval2_modelCls_bounds {S : Sig} {O : Ops S} {I : Iface S (unifSpec + W)}
    {tbl : OpQTbl O (unifSpec + (MPrimG ℓ Pt + W))}
    {stbl : SampQTbl I (unifSpec + (MPrimG ℓ Pt + W))}
    {Rt : RestQ S (unifSpec + (MPrimG ℓ Pt + W))}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}
    (htbl : ModelTblOK (W := W) tbl) (hstbl : ∀ s, stbl s = none := by intro _; rfl)
    (hU : ∀ n, (I.fwdU n).IsQueryBoundP (wQ ιW) 0)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (m : Mid G aOut.denote R.π.denote R.σ.denote ch.denote) (y : rIn2.denote)
    {q₂ qW₂ c : ℕ} (dflt : aOut.denote)
    (hqW₂ : R.totalQueries (fun _ => 1) (fun _ => 0) q₂ ≤ qW₂)
    (hc : R.totalCost q₂ ≤ c) :
    ∀ j : Fin 2, IsQueryBoundP
      ((liftRestRed2 I (modelE ℓ Pt W) tbl stbl Rt R).eval2 m y q₂ dflt)
      (fun i => modelCls ℓ Pt ιW j i = true) (![qW₂, c] j) := by
  simpa only [liftRestRed2, inlRed2_eval2] using
    liftRed2_eval2_modelCls_bounds htbl hstbl hU R m y dflt hqW₂ hc

end ModelCls

/-! ## 4. `SimBound` bridge for compiled RAM transducers -/

section SimBoundBridge

variable {S : Sig} {O : Ops S} {ι' ι₀ : Type} {T' : OracleSpec ι'} {spec₀ : OracleSpec ι₀}
  {J : Iface S T'} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
  [BitCodec (Σ g : J.Tag, (J.dom g).denote)]
  [BitCodec (Σ q : (Σ g : J.Tag, (J.dom g).denote), (wireSpec J).Range q)]
  {ιS' : Type} {S' : OracleSpec ιS'} [BitCodec S'.Domain] [BitCodec (Σ q : S'.Domain, S'.Range q)]

omit [BitCodec (Σ g : J.Tag, (J.dom g).denote)]
  [BitCodec (Σ q : (Σ g : J.Tag, (J.dom g).denote), (wireSpec J).Range q)] in
/-- Stateless answer-support validity `himpl` suffices for `AnswersInSInv` of `cntSim ps sim` at
invariant `True`. -/
theorem answersInSInv_cntSim (ps : ι' → Bool) (sim : QueryImpl T' (OracleComp spec₀))
    (A : AnsPred J) (himpl : ∀ g x u, u ∈ support (sim (J.enc g x)) → A g x (J.dec g x u)) :
    AnswersInSInv ((cntSim ps sim) ∘ₛ wireBridge J) A (fun _ => True) := by
  refine ⟨fun _ _ _ _ _ => trivial, fun g x s _ ⟨(y : (J.cod g).denote), s'⟩ hp => ⟨?_, trivial⟩⟩
  have hrun : (((cntSim ps sim ∘ₛ wireBridge J) (.inr ⟨g, x⟩)).run s :
      OracleComp spec₀ ((J.cod g).denote × ℕ)) =
      (sim (J.enc g x) >>= fun u =>
        pure (J.dec g x u, if ps (J.enc g x) = true then s + 1 else s)) := by
    change (simulateQ (cntSim ps sim) (J.dec g x <$> liftM (T'.query (J.enc g x)))).run s = _
    rw [map_eq_bind_pure_comp]
    exact (run_simulateQ_cntSim_query_bind ps sim (J.enc g x)
      (fun u => pure (J.dec g x u)) s).trans (by simp)
  have hp' : (y, s') ∈ support (sim (J.enc g x) >>= fun u =>
      pure (J.dec g x u, if ps (J.enc g x) = true then s + 1 else s)) := by
    rw [← hrun]; exact hp
  obtain ⟨u, hu, hy⟩ := (mem_support_bind_iff _ _ _).mp hp'
  simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hy
  exact hy.1 ▸ himpl g x u hu

end SimBoundBridge

end Computational.Proofs.WordRAM.Form1.LiftModelCaps
