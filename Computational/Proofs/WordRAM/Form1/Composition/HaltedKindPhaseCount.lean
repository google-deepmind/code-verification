/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.LiftModelCaps  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.KindedQueries  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt  -- proof-setup: allow-public-import
import Computational.Specifications.Composition.AbstractInSec
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps

/-!
# `MPrim` query-count bounds on `haltedPureKindRedSat` (`HaltedKindPhaseCount`, C11B)

Untrusted, proofs only.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseCount

open OracleSpec
open _root_.MainSecurity (BitCodec RAMCfg RAMMacros RAMProgram RAMSnapshot RAMWordWindow ShortAnsAt)
open _root_.ReductionDsl (Comp Env Expr Iface Ops Sig Ty Var atomicE2EOps atomicSig bits
  e2eKeyIndTargetIface)
open _root_.CryptoVerification.E2E (bhQueryKind bhTargetGameSpec)
open CryptoVerification.E2E.RAM (MPrimG ModelPrimArgs)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Comp.inlR_queries Iface.addRest OpQTbl
  RestQ SampQTbl TEmbed liftC withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eRest modelRawTbl)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn cost_reSampC reSampC reSampI)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred numRegs wireSpec)
open Computational.Proofs.WordRAM.Compile.Transducer (PhaseOK)
open Computational.Proofs.WordRAM.Form1.LiftModelCaps (wOp liftC_queries_wOp_le_cost)
open Computational.Proofs.WordRAM.Form1.ReSampModelLink (atomicSampFn)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (CompBoundL
  comp_renameM_pureEval? liftE_noExecOpLoop redsHalted_kindRed_roQuery_compBoundL)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (ramMPrimCountAt
  RAMPhaseMPrimCountAt)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  haltedPureKindRedSat)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (atomicE2EOps_one_le_cost compKindBij
  compKindIface compKindIso e2eKeyIndTargetIfaceR hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsInlOp compUnInl
  compUnInl_queries exprUnInl_eval)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt
  (ramPhaseMPrimCountAt_queriesAt_of_phaseOK decode_sum_head_false_isLeft)

/-! ## 1. The `MPrim` tag weight `wtC` -/

instance instCompKindDomCodecC (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w) :
    BitCodec (Σ g : (compKindIface S ℓ Pt MP w hw).Tag,
      ((compKindIface S ℓ Pt MP w hw).dom g).denote) :=
  (compKindBij S ℓ Pt MP w hw).domCodec

instance instCompKindPairCodecC (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w) :
    BitCodec (Σ q : (Σ g : (compKindIface S ℓ Pt MP w hw).Tag,
      ((compKindIface S ℓ Pt MP w hw).dom g).denote),
      (wireSpec (compKindIface S ℓ Pt MP w hw)).Range q) :=
  (compKindBij S ℓ Pt MP w hw).pairCodec

section Weights

variable {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
  {w : ℕ} {hw : 0 < w}

local notation "KI" => compKindIface S ℓ Pt MP w hw
local notation "KIR" => e2eKeyIndTargetIfaceR S ℓ Pt w hw
local notation "ME" => modelE ℓ Pt (SignalPqxdh.keyIndSpec S)
local notation "MT" => modelRawTbl ℓ Pt (SignalPqxdh.keyIndSpec S) MP

/-- `1` on `MPrimG` tags (tabled ops, samplers, `e2eRest` tags), `0` on `KeyInd` tags. -/
@[expose] def wtC : (KI).Tag → ℕ
  | .inl (.inr (.inr _)) => 0
  | .inl (.inl _) | .inl (.inr (.inl _)) | .inr _ => 1

private theorem wtC_eq_toQ (g : (KI).Tag) (x : ((KI).dom g).denote) :
    wtC g = Sum.elim (fun _ => 1) (fun _ => 0) ((compKindIso S ℓ Pt MP w hw).toQ ⟨g, x⟩) := by
  rcases g with ((_ | _ | _) | _) <;> rfl

private theorem wtC_inl_eq_wOp :
    (fun g => wtC (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (w := w) (hw := hw) (.inl g)) =
      wOp KIR ME MT (noStbl KIR) := by
  funext g
  rcases g with _ | s | _
  · rfl
  · exact absurd s.2 (by simp [noStbl])
  · rfl

private theorem inlR_liftC_reSampC_queries_wtC_le {Γ : List (Ty (atomicSig ℓ Pt))}
    {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) Γ t) :
    (Comp.inlR (withOpQ KIR ME MT (noStbl KIR)) (e2eRest ℓ Pt (SignalPqxdh.keyIndSpec S))
      (liftC KIR ME MT (noStbl KIR) (reSampC (I := e2eKeyIndTargetIface S ℓ Pt)
        (atomicSampFn ℓ Pt w hw) c))).queries
      (wtC (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (w := w) (hw := hw)) (fun _ => 0) ≤ c.cost := by
  refine (Comp.inlR_queries _ _ _).trans_le ?_
  rw [wtC_inl_eq_wOp]
  refine (liftC_queries_wOp_le_cost
    (fun o _ _ => atomicE2EOps_one_le_cost ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT o) _).trans ?_
  rw [cost_reSampC]

end Weights

/-! ## 2. `queriesAt` transfer & `CompBoundL` soundness -/

section QueriesAtTransfer

private theorem get_liftRen_qa {S₀ : Sig} {Γ₁ Γ₂ : List (Ty S₀)} {a : Ty S₀}
    {ξ : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u} {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
    (hξ : ∀ ⦃u⦄ (v : Var Γ₁ u), ρ₂.get (ξ v) = ρ₁.get v) (x : a.denote) :
    ∀ ⦃u⦄ (v : Var (a :: Γ₁) u),
      (Env.cons x ρ₂).get (_root_.ReductionDsl.liftRen ξ v) = (Env.cons x ρ₁).get v
  | _, .zero => rfl
  | _, .succ v => hξ v

private theorem queriesAt_renameM {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (wt : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) {Γ₁ Γ₂ : List (Ty S₀)} {t : Ty S₀}
    {ξ : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u} (c : Comp O I Γ₁ t) {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
    (hξ : ∀ ⦃u⦄ (v : Var Γ₁ u), ρ₂.get (ξ v) = ρ₁.get v) :
    (c.renameM ξ).queriesAt wt ws ρ₂ = c.queriesAt wt ws ρ₁ := by
  induction c generalizing Γ₂ with
  | ret _ => rfl
  | bind c _ ihc ihk =>
    simp only [Comp.renameM, Comp.queriesAt, ihc hξ, comp_renameM_pureEval? c hξ, Comp.renameM_queries]
    cases c.pureEval? ρ₁ with
    | none => rfl
    | some x => simp [ihk (get_liftRen_qa hξ x)]
  | ite b _ _ ihc ihd =>
    simp [Comp.renameM, Comp.queriesAt, Expr.renameM_eval b hξ, ihc hξ, ihd hξ]
  | caseOpt e _ _ ihn ihs =>
    simp only [Comp.renameM, Comp.queriesAt, Expr.renameM_eval e hξ]
    cases e.eval ρ₁ with | none => exact ihn hξ | some v => exact ihs (get_liftRen_qa hξ v)
  | caseSum e _ _ ihl ihr =>
    simp only [Comp.renameM, Comp.queriesAt, Expr.renameM_eval e hξ]
    cases e.eval ρ₁ with | inl x => exact ihl (get_liftRen_qa hξ x) | inr y => exact ihr (get_liftRen_qa hξ y)
  | sample _ _ | query _ _ | iter _ _ _ | findM _ _ _ | anyM _ _ _ | mapM _ _ _
  | consumeFirstM _ _ _ _ | foldM _ _ _ _ =>
    simp [Comp.renameM, Comp.queriesAt, Comp.renameM_queries]

private theorem inlR_pureEval?_queriesAt {S₀ : Sig} {O : Ops S₀} {ι : Type} {T' : OracleSpec ι}
    {I' : Iface S₀ T'} (Rt : RestQ S₀ T') (wt : (Iface.addRest I' Rt).Tag → ℕ)
    (ws : I'.smp.Samp → ℕ) {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I' Γ t) (ρ : Env Γ) :
    (Comp.inlR I' Rt c).pureEval? ρ = c.pureEval? ρ ∧
      (Comp.inlR I' Rt c).queriesAt wt ws ρ = c.queriesAt (fun g => wt (.inl g)) ws ρ := by
  induction c with
  | ret _ => exact ⟨rfl, rfl⟩
  | bind c _ ihc ihk =>
    simp only [Comp.inlR, Comp.pureEval?, Comp.queriesAt, (ihc ρ).1, (ihc ρ).2, Comp.inlR_queries]
    cases c.pureEval? ρ with
    | none => exact ⟨rfl, rfl⟩
    | some x => exact ⟨(ihk (.cons x ρ)).1, by simp [(ihk (.cons x ρ)).2]⟩
  | ite _ _ _ ihc ihd =>
    simp only [Comp.inlR, Comp.pureEval?, Comp.queriesAt]
    split <;> [exact ihc ρ; exact ihd ρ]
  | caseOpt e _ _ ihn ihs =>
    simp only [Comp.inlR, Comp.pureEval?, Comp.queriesAt]
    cases e.eval ρ with | none => exact ihn ρ | some x => exact ihs (.cons x ρ)
  | caseSum e _ _ ihl ihr =>
    simp only [Comp.inlR, Comp.pureEval?, Comp.queriesAt]
    cases e.eval ρ with | inl x => exact ihl (.cons x ρ) | inr y => exact ihr (.cons y ρ)
  | sample _ _ | query _ _ | iter _ _ _ | findM _ _ _ | anyM _ _ _ | mapM _ _ _
  | consumeFirstM _ _ _ _ | foldM _ _ _ _ =>
    exact ⟨rfl, by simp [Comp.inlR, Comp.queriesAt, Comp.inlR_queries]⟩

private theorem compUnInl_pureEval?_queriesAt {S₀ : Sig} {O₁ O₂ : Ops S₀} {ι : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} (wt : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp (Ops.sum O₁ O₂) I Γ t) (h : CompOps IsInlOp c)
    (ρ : Env Γ) :
    (compUnInl c h).pureEval? ρ = c.pureEval? ρ ∧
      (compUnInl c h).queriesAt wt ws ρ = c.queriesAt wt ws ρ := by
  induction c with
  | ret e => exact ⟨congrArg some (exprUnInl_eval e h ρ), rfl⟩
  | bind c _ ihc ihk =>
    simp only [compUnInl, Comp.pureEval?, Comp.queriesAt, (ihc h.1 ρ).1, (ihc h.1 ρ).2,
      compUnInl_queries]
    cases c.pureEval? ρ with
    | none => exact ⟨rfl, rfl⟩
    | some x => exact ⟨(ihk h.2 (.cons x ρ)).1, by simp [(ihk h.2 (.cons x ρ)).2]⟩
  | ite _ _ _ ihc ihd =>
    simp only [compUnInl, Comp.pureEval?, Comp.queriesAt, exprUnInl_eval]
    split <;> [exact ihc h.2.1 ρ; exact ihd h.2.2 ρ]
  | caseOpt e _ _ ihn ihs =>
    simp only [compUnInl, Comp.pureEval?, Comp.queriesAt, exprUnInl_eval]
    cases e.eval ρ with | none => exact ihn h.2.1 ρ | some v => exact ihs h.2.2 (.cons v ρ)
  | caseSum e _ _ ihl ihr =>
    simp only [compUnInl, Comp.pureEval?, Comp.queriesAt, exprUnInl_eval]
    cases e.eval ρ with | inl x => exact ihl h.2.1 (.cons x ρ) | inr y => exact ihr h.2.2 (.cons y ρ)
  | sample _ _ | query _ _ | iter _ _ _ | findM _ _ _ | anyM _ _ _ | mapM _ _ _
  | consumeFirstM _ _ _ _ | foldM _ _ _ _ =>
    exact ⟨rfl, by simp [compUnInl, Comp.queriesAt, compUnInl_queries]⟩

private theorem queriesAt_bind_of_pureEval_qa {S₀ : Sig} {O : Ops S₀} {ι : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} (wt : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    {Γ : List (Ty S₀)} {t u : Ty S₀}
    (c : Comp O I Γ t) (k : Comp O I (t :: Γ) u) (ρ : Env Γ) {x : t.denote}
    (h : c.pureEval? ρ = some x) :
    (Comp.bind c k).queriesAt wt ws ρ = k.queriesAt wt ws (.cons x ρ) := by
  simp [Comp.queriesAt, h, Comp.queriesAt_eq_zero_of_pureEval? wt ws c ρ h]

private theorem queriesAt_liftC_reSampC_le_of_compBoundL {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} {I : Iface S₀ T} (fn : SampFn I)
    (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl (reSampI I fn) T')
    (hcost : ∀ o io, tbl o = some io → 1 ≤ O.cost o)
    {Γ : List (Ty S₀)} {u : Ty S₀} {c : Comp O I Γ u} {ρ : Env Γ} {D : Nat}
    (h : CompBoundL c ρ D) :
    122 * (liftC (reSampI I fn) Emb tbl stbl (reSampC fn c)).queriesAt
      (wOp (reSampI I fn) Emb tbl stbl) (fun _ => 0) ρ ≤ D := by
  have hQ : ∀ {Δ : List (Ty S₀)} {v : Ty S₀} (d : Comp O I Δ v),
      (liftC (reSampI I fn) Emb tbl stbl (reSampC fn d)).queries
        (wOp (reSampI I fn) Emb tbl stbl) (fun _ => 0) ≤ d.cost := fun d => by
    have := liftC_queries_wOp_le_cost (I := reSampI I fn) (Emb := Emb) (stbl := stbl) hcost
      (reSampC fn d)
    rwa [cost_reSampC] at this
  have hQA : ∀ {Δ : List (Ty S₀)} {v : Ty S₀} (d : Comp O I Δ v) (σ : Env Δ),
      (liftC (reSampI I fn) Emb tbl stbl (reSampC fn d)).queriesAt
        (wOp (reSampI I fn) Emb tbl stbl) (fun _ => 0) σ ≤ d.cost := fun d σ =>
    (Comp.queriesAt_le_queries _ _ _ σ).trans (hQ d)
  induction h with
  | static c ρ hD => have := hQA c ρ; omega
  | bind_ret hno _ hD ihk =>
    obtain ⟨pe, _⟩ := liftE_noExecOpLoop (reSampI I fn) Emb tbl stbl _ _ hno
    dsimp only [reSampC, liftC]
    rw [queriesAt_bind_of_pureEval_qa _ _ _ _ _ pe]; omega
  | bind_cost _ hD ihc =>
    rename_i c0 k0 ρ0 _ _ _
    have hk := hQ k0
    simp only [reSampC, liftC, Comp.queriesAt]
    rcases (liftC (reSampI I fn) Emb tbl stbl (reSampC fn c0)).pureEval? ρ0 with _ | x
    · dsimp only; omega
    · have := hQA k0 (.cons x ρ0); dsimp only; omega
  | ite hno h₁ h₂ hD ih₁ ih₂ =>
    rename_i b0 c₁ c₂ ρ0 _ _ _
    obtain ⟨pb, _⟩ := liftE_noExecOpLoop (reSampI I fn) Emb tbl stbl b0 ρ0 hno
    simp only [reSampC, liftC]; split_ifs with hqf
    · simp only [Comp.queriesAt]
      cases hbv : b0.eval ρ0 <;>
        [have := ih₂ hbv; have := ih₁ hbv] <;> simp only [hbv, Bool.false_eq_true, ↓reduceIte] at hD ⊢ <;> omega
    · rw [queriesAt_bind_of_pureEval_qa _ _ _ _ _ pb]
      cases hbv : b0.eval ρ0
      · have := ih₂ hbv
        have hwk := queriesAt_renameM (wOp (reSampI I fn) Emb tbl stbl) (fun _ => 0)
          (ξ := fun ⦃_⦄ v => .succ v) (ρ₂ := Env.cons (t := .bool) false ρ0)
          (liftC (reSampI I fn) Emb tbl stbl (reSampC fn c₂)) fun _ _ => rfl
        simp only [Comp.queriesAt, hbv, Bool.false_eq_true, ↓reduceIte, Expr.eval, Env.get, hwk] at hD ⊢
        omega
      · have := ih₁ hbv
        have hwk := queriesAt_renameM (wOp (reSampI I fn) Emb tbl stbl) (fun _ => 0)
          (ξ := fun ⦃_⦄ v => .succ v) (ρ₂ := Env.cons (t := .bool) true ρ0)
          (liftC (reSampI I fn) Emb tbl stbl (reSampC fn c₁)) fun _ _ => rfl
        simp only [Comp.queriesAt, hbv, ↓reduceIte, Expr.eval, Env.get, hwk] at hD ⊢
        omega
  | caseSum_inl hno he _ hD ihl =>
    rename_i _ t₁ t₂ _ e0 l0 _ ρ0 x0 _ _ _
    obtain ⟨pe, _⟩ := liftE_noExecOpLoop (reSampI I fn) Emb tbl stbl e0 ρ0 hno
    simp only [reSampC, liftC]; split_ifs
    · simp only [Comp.queriesAt, he]; omega
    · have hwk := queriesAt_renameM (wOp (reSampI I fn) Emb tbl stbl) (fun _ => 0)
        (ξ := _root_.ReductionDsl.liftRen fun _ v => v.succ)
        (ρ₁ := Env.cons (t := t₁) x0 ρ0) (ρ₂ := Env.cons x0 (Env.cons (t := .sum t₁ t₂) (.inl x0) ρ0))
        (liftC (reSampI I fn) Emb tbl stbl (reSampC fn l0)) fun _ v => by cases v <;> rfl
      rw [queriesAt_bind_of_pureEval_qa _ _ _ _ _ pe]
      simp only [Comp.queriesAt, he, Expr.eval, Env.get, hwk]; omega
  | caseSum_inr hno he _ hD ihr =>
    rename_i _ t₁ t₂ _ e0 _ r0 ρ0 y0 _ _ _
    obtain ⟨pe, _⟩ := liftE_noExecOpLoop (reSampI I fn) Emb tbl stbl e0 ρ0 hno
    simp only [reSampC, liftC]; split_ifs
    · simp only [Comp.queriesAt, he]; omega
    · have hwk := queriesAt_renameM (wOp (reSampI I fn) Emb tbl stbl) (fun _ => 0)
        (ξ := _root_.ReductionDsl.liftRen fun _ v => v.succ)
        (ρ₁ := Env.cons (t := t₂) y0 ρ0) (ρ₂ := Env.cons y0 (Env.cons (t := .sum t₁ t₂) (.inr y0) ρ0))
        (liftC (reSampI I fn) Emb tbl stbl (reSampC fn r0)) fun _ v => by cases v <;> rfl
      rw [queriesAt_bind_of_pureEval_qa _ _ _ _ _ pe]
      simp only [Comp.queriesAt, he, Expr.eval, Env.get, hwk]; omega

end QueriesAtTransfer

/-! ## 3. Count bounds on `haltedPureKindRedSat` -/

section RkCount

variable {Pt : Type} [BitCodec Pt] (S : SignalPqxdh.Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt)
  (qep w : ℕ) (hw : RAMWordWindow w) (b : SignalPqxdh.QueryBudget) (qStart qDR qInst : ℕ)

/-- The original (unlifted) `KeyInd` reduction underlying `haltedPureKindRedSat`. -/
abbrev rOrig :=
  (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
    b qStart qDR qInst).kindRed

/-- Per-kind `MPrim`-query caps: kind `1` (`.roQuery`) gets the tighter RO bound. -/
@[expose] def cStepKC : Fin 2 → ℕ := fun k =>
  if k = 1 then min (rOrig S ℓ MP qep b qStart qDR qInst).handle.cost
      (2 * bits (onlineClampedBudget b).q_total + 1610)
  else (rOrig S ℓ MP qep b qStart qDR qInst).handle.cost

theorem Rk_init_queries_wtC_le :
    (haltedPureKindRedSat S ℓ MP qep w hw b qStart qDR qInst).init.queries
      (wtC (hw := hwPos hw)) (fun _ => 0) ≤ (rOrig S ℓ MP qep b qStart qDR qInst).init.cost :=
  ((compUnInl_queries _ _ _ _).trans (compUnInl_queries _ _ _ _)).trans_le
    (inlR_liftC_reSampC_queries_wtC_le _)

attribute [local irreducible] Computational.Proofs.E2E.Dsl.CompositionHaltedReds.redsHalted in
theorem Rk_finish_queries_wtC_le :
    (haltedPureKindRedSat S ℓ MP qep w hw b qStart qDR qInst).finish.queries
      (wtC (hw := hwPos hw)) (fun _ => 0) ≤ (rOrig S ℓ MP qep b qStart qDR qInst).finish.cost :=
  ((compUnInl_queries _ _ _ _).trans (compUnInl_queries _ _ _ _)).trans_le
    (inlR_liftC_reSampC_queries_wtC_le _)

theorem Rk_handle_queriesAt_wtC_le
    (s : (haltedPureKindRedSat S ℓ MP qep w hw b qStart qDR qInst).σ.denote)
    (t : (bhTargetGameSpec S ℓ (BitVec 512)).Domain) :
    (haltedPureKindRedSat S ℓ MP qep w hw b qStart qDR qInst).handle.queriesAt
      (wtC (hw := hwPos hw)) (fun _ => 0)
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) ≤
      cStepKC S ℓ MP qep b qStart qDR qInst (bhQueryKind t) := by
  have hst : (haltedPureKindRedSat S ℓ MP qep w hw b qStart qDR qInst).handle.queriesAt
      (wtC (hw := hwPos hw)) (fun _ => 0)
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) ≤
      (rOrig S ℓ MP qep b qStart qDR qInst).handle.cost :=
    (Comp.queriesAt_le_queries _ _ _ _).trans
      (((compUnInl_queries _ _ _ _).trans (compUnInl_queries _ _ _ _)).trans_le
        (inlR_liftC_reSampC_queries_wtC_le _))
  by_cases hk : bhQueryKind t = 1
  · obtain ⟨sec, rfl⟩ : ∃ sec, t = .inl (.inl (.roQuery sec)) := by
      rcases t with (q | _) | _ <;> try (simp [bhQueryKind] at hk)
      cases q <;> first | exact ⟨_, rfl⟩ | (simp at hk)
    simp only [cStepKC, hk, ↓reduceIte]
    refine le_min hst ?_
    have hS := queriesAt_liftC_reSampC_le_of_compBoundL (atomicSampFn ℓ Pt w (hwPos hw))
      (modelE ℓ Pt (SignalPqxdh.keyIndSpec S)) (modelRawTbl ℓ Pt (SignalPqxdh.keyIndSpec S) MP)
      (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hw)))
      (fun o _ _ => atomicE2EOps_one_le_cost ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT o)
      (redsHalted_kindRed_roQuery_compBoundL S ℓ Pt MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
        qep b qStart qDR qInst s sec)
    refine ((compUnInl_pureEval?_queriesAt _ _ _ _ _).2.trans
      ((compUnInl_pureEval?_queriesAt _ _ _ _ _).2.trans
        (inlR_pureEval?_queriesAt _ _ _ _ _).2)).trans_le ?_
    rw [wtC_inl_eq_wOp]
    exact Nat.le_of_mul_le_mul_left hS (by norm_num)
  · simp only [cStepKC, hk, ↓reduceIte]; exact hst

end RkCount

/-! ## 4. Packaging: `queriesAt wtC` bounds ⇒ `RAMPhaseMPrimCountAt` -/

section Package

private theorem ramMPrimCountAt_mono {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w : ℕ) (p : RAMProgram r) (maxTime : ℕ) (ansBudget : spec.Domain → ℕ) :
    ∀ (fuel : ℕ) {m n : ℕ} {c : RAMCfg r}, m ≤ n →
      ramMPrimCountAt spec w p maxTime ansBudget fuel m c →
      ramMPrimCountAt spec w p maxTime ansBudget fuel n c
  | 0, _, _, _, _, _ => trivial
  | fuel + 1, m, n, c, hmn, h => fun st hst => by
    have h1 := h st hst; revert h1
    split
    · split
      · split
        · rintro ⟨h1, h2⟩
          exact ⟨by omega, ramMPrimCountAt_mono w p maxTime ansBudget fuel (by omega) h2⟩
        · exact ramMPrimCountAt_mono w p maxTime ansBudget fuel hmn
      · exact ramMPrimCountAt_mono w p maxTime ansBudget fuel hmn
    · intro _; trivial

theorem ramPhaseMPrimCountAt_mono {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w : ℕ} {p : RAMProgram r} {T m n : ℕ} {ansBudget : spec.Domain → ℕ}
    {snap : RAMSnapshot r} {bs : List Bool}
    (h : RAMPhaseMPrimCountAt spec w p T m ansBudget snap bs) (hmn : m ≤ n) :
    RAMPhaseMPrimCountAt spec w p T n ansBudget snap bs :=
  fun c₀ hc₀ => ramMPrimCountAt_mono w p T ansBudget T hmn (h c₀ hc₀)

@[expose] def wtInl {α β : Type} : α ⊕ β → ℕ
  | .inl _ => 1
  | .inr _ => 0

theorem wtInl_head {α β : Type} [BitCodec α] [BitCodec β] (bs : List Bool) (q : α ⊕ β)
    (rest : List Bool) (h : BitCodec.decode (α := α ⊕ β) bs = some (q, rest))
    (hh : bs.head? = some false) : 1 ≤ wtInl q := by
  have := decode_sum_head_false_isLeft bs q rest h hh
  rcases q with _ | _
  · exact le_rfl
  · simp at this

variable {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
  {w : ℕ} {hw : 0 < w}

theorem wtInl_toQ_le_wtC (g : (compKindIface S ℓ Pt MP w hw).Tag)
    (x : ((compKindIface S ℓ Pt MP w hw).dom g).denote) :
    wtInl ((compKindIso S ℓ Pt MP w hw).toQ ⟨g, x⟩) ≤ wtC g := by
  rw [wtC_eq_toQ g x]
  rcases (compKindIso S ℓ Pt MP w hw).toQ ⟨g, x⟩ with _ | _ <;> exact le_rfl

theorem compKind_ramPhaseMPrimCountAt_of_phaseOK {O : Ops (atomicSig ℓ Pt)}
    (ansW : (MPrimG ℓ Pt + SignalPqxdh.keyIndSpec S).Domain → ℕ)
    (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
    (Ans : AnsPred (compKindIface S ℓ Pt MP w hw))
    (p : RAMProgram numRegs) (fuel : ℕ) (snap : RAMSnapshot numRegs) (bs : List Bool)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp O (compKindIface S ℓ Pt MP w hw) Γ t) (ρ : Env Γ) {β : Type}
    (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (h : PhaseOK w RAMMacros.none enc Ans p fuel snap bs cm ρ m Rel)
    (hPA : ∀ g x y, ShortAnsAt (wireSpec (compKindIface S ℓ Pt MP w hw))
      (ansW ∘ (compKindIso S ℓ Pt MP w hw).toQ) ⟨g, x⟩ y → Ans g x y)
    {cX : ℕ} (hc : cm.queriesAt wtC (fun _ => 0) ρ ≤ cX) :
    RAMPhaseMPrimCountAt (MPrimG ℓ Pt + SignalPqxdh.keyIndSpec S) w p fuel cX ansW snap bs :=
  ramPhaseMPrimCountAt_mono
    (ramPhaseMPrimCountAt_queriesAt_of_phaseOK (compKindIso S ℓ Pt MP w hw) ansW wtInl
      wtInl_head w enc Ans p fuel snap bs cm ρ m Rel h hPA wtC wtInl_toQ_le_wtC) hc

end Package

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseCount
