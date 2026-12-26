/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LegacySpec.Pqxdh.Security.Auth.Headline  -- proof-setup: allow-public-import
public import Computational.Proofs.LegacySpec.Pqxdh.Security.CostedBudgets  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKBranchCostPrf
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBaseClampedFixed
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.PqAstSpecs
import Computational.Proofs.SignalPqxdh.AtomicLift
import Computational.Proofs.ReductionDsl.KindedCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthAeadCpaProofs
import Computational.Proofs.WordRAM.Compile.Auto.AstMetric
meta import Computational.Proofs.WordRAM.Compile.Auto.AstTactic

/-!
# `aeadCpa1KeyKindProg` Cost, Query, and Size Bounds

Kind-split `costAt`, static `cost`, primitive `queries`, and `TwoStageCostedReduction.size` bounds
for `aeadCpa1KeyKindProg`. Also exports shared `AtomBounds`/`LegBounds` predicates, online-leg
lifting and sync helpers, parametric 12-arm dispatch bounds, and two-stage size bounds reused by
`AuthCoreKCostCpaH`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostCpa

open _root_.ReductionDsl (Ty Var Comp Expr pqAtomicSig pqAtomicOps PB bits reductionSizeBudget
  TwoStageCostedReduction)
open _root_.SignalPqxdh (Setup QueryBudget AuthQuery)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface)
open _root_.SignalPqxdh.Costed (authCodec pqAuthPrimIface)
open _root_.SignalPqxdh.Security
  (stepCostBudget authQueryKind authPrimIfacePrimQueryWeight samplerZeroQueryWeight)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift
  (aiAuthPrim embedTy embedCtx mapComp mapExpr compRename tlAuthPrim tlAuthPrim_primW
   tlAuthPrim_sizeLe mapComp_cost_two_mul_le mapComp_queries_le mapComp_size_le
   compRename_cost compRename_queries compRename_size compLitSize exprLitSize
   exprRename_cost exprRename_size mapExpr_size sampR64W samplerZeroQueryWeight_eq)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthAead
  (cpaStTy cpaInitC cpaDefaultChC cpaResumeC cpaFinishC
   cpa_init_cost cpa_chDone_cost cpa_resume_cost cpa_finish_cost
   cpa_init_queries cpa_chDone_queries cpa_resume_queries cpa_finish_queries)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf
  (Ext RSF authHybridStateFixedTy sendQTy authRespTy v letV caseSumV aNone
   queries_letC primW primWS)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs
  (avlHeightCap)
open Computational.Proofs.WordRAM.Compile.Auto.AstMetric (astCompW astCompM sqWeightSpec)
open AuthCoreK (AuthKindFuels roBothAvlTy emptyRoBothAvlE authFixedAtomicTy authRespAtomicTy
  authSendQAtomicTy authRecvQAtomicTy liftExpr1 fixedRoCacheE fixedRootRoCacheE dispatchAuthQ
  aNoneAtomicE initPrin1KeyFixedKB corruptFixedKB genSpkFixedKB genOpkFixedKB registerFixedKB
  roFixedShadowArmC roRootFixedShadowArmC syncRoBothC syncFixedShadowRespC)
open AuthCoreKArms (dropShadow1 liftAuthPrim1 cpaKindInitC cpaRebuildE cpaBaseArmC cpaRecvArmC
  cpaKindHandlePreC cpaKindChDoneC cpaKindResumeC cpaKindHandlePostC cpaKindFinishC
  aeadCpa1KeyKindProg)
open AuthCoreKCostBase (dispatchAuthQ_v1_costAt_kind1_le dispatchAuthQ_cost_le
  dispatchAuthQ_queries_le dispatchAuthQ_size_le roFixedShadowArmC_cost_le
  roFixedShadowArmC_queries_zero roFixedShadowArmC_size_le roRootFixedShadowArmC_cost_le
  roRootFixedShadowArmC_queries_zero roRootFixedShadowArmC_size_le syncRoBothC_cost_le
  syncRoBothC_queries_zero syncRoBothC_size_le syncFixedShadowRespC_cost_le
  syncFixedShadowRespC_queries_zero syncFixedShadowRespC_size_le)
open AuthCoreKCostBaseClampedFixed (initPrin1KeyFixedKB_cost_le initPrin1KeyFixedKB_r64_le
  initPrin1KeyFixedKB_queries_prim_le corruptFixedKB_cost_le corruptFixedKB_r64_le
  corruptFixedKB_queries_prim_le genSpkFixedKB_cost_le genSpkFixedKB_r64_le
  genSpkFixedKB_queries_prim_le genOpkFixedKB_cost_le genOpkFixedKB_r64_le
  genOpkFixedKB_queries_prim_le registerFixedKB_cost_le registerFixedKB_r64_le
  registerFixedKB_queries_prim_le)
open AuthCoreKBranchCostPrf (cpaSendSlotKB_cost_le cpaSendSlotKB_r64_le
  cpaSendSlotKB_queries_prim_le cpaSendSlotKB_size_le cpaSendSlotKB_litSize_le
  cpaRecvKC_cost_le cpaRecvKC_r64_le cpaRecvKC_queries_prim_le cpaRecvKC_size_le
  cpaRecvKC_litSize_le)
open PqAstSpecs (dslSizeSpec litSpec comp_size_eq_astM comp_queries_eq_astW comp_lit_le_astM
  sampR64W_tlAuthPrim aNoneAtomicE_cost_le aNoneAtomicE_size_le ofBudget_size_bits_m5
  bits_min_send_le_log_sess)

/-! ## Section 1: Shared Predicates, Budget, Lifting, and Sync Helpers -/

/-- Atomic CPA state paired with the dual-AVL RO shadow table. -/
abbrev cpaSRT : Ty pqAtomicSig := .prod (embedTy cpaStTy) roBothAvlTy

/-- Bundled static cost, primitive-query, and syntax-tree size bounds on an atomic `pqAtomicOps`
computation over `pqAuthPrimIface`. -/
abbrev AtomBounds {Γ : List (Ty pqAtomicSig)} {r : Ty pqAtomicSig}
    (m : Comp pqAtomicOps pqAuthPrimIface Γ r) (B Q Z : ℕ) : Prop :=
  m.cost ≤ B ∧ m.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q ∧ m.size ≤ Z

/-- Weakens an `AtomBounds` triple monotonically in cost, queries, and size. -/
theorem AtomBounds.mono {Γ : List (Ty pqAtomicSig)} {r : Ty pqAtomicSig}
    {m : Comp pqAtomicOps pqAuthPrimIface Γ r} {B Q Z B' Q' Z' : ℕ}
    (hm : AtomBounds m B Q Z) (h : B ≤ B' ∧ Q ≤ Q' ∧ Z ≤ Z') :
    AtomBounds m B' Q' Z' :=
  ⟨hm.1.trans h.1, hm.2.1.trans h.2.1, hm.2.2.trans h.2.2⟩

/-- Bundled step-cost, `.random64`-coin, primitive-query, AST-size, and byte-literal-size bounds
on a legacy `pqxdhOps` computation over `pqPrimIface`. -/
abbrev LegBounds {Γ : List (Ty pqSig)} {r : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ r) (C R Q Z L : ℕ) : Prop :=
  c.cost ≤ C ∧ c.queries (fun _ => 0) (sampR64W rfl) ≤ R ∧
    c.queries (fun _ => 1) (fun _ => 0) ≤ Q ∧ c.size ≤ Z ∧ compLitSize c ≤ L

/-- Parametric CPA arm / handler step-cost bound with base constant `base` and RO-sync offset `roC`. -/
abbrev cpaArmB (S : Setup) (F : AuthKindFuels) (base roC : ℕ) : ℕ :=
  base + 6100 * F.K_on + 2400 * min F.K_on S.N_dh + 11300 * min F.K_on S.N_sess_tot +
    797 * F.K_ro + (8500 * bits F.K_cap + roC)

abbrev cpaArmB0 (S : Setup) (F : AuthKindFuels) : ℕ :=
  128970 + 6100 * F.K_on + 2400 * min F.K_on S.N_dh + 11300 * min F.K_on S.N_sess_tot +
    797 * F.K_ro + (8500 * bits F.K_cap + 2055)

abbrev cpaArmQ0 (S : Setup) : ℕ :=
  40 + 30 * S.N_dh + 12 * S.N_sess_tot

/-- Shared online-arm syntax-tree size bound for CPA send and recv arms. -/
abbrev cpaOnlineArmSize (F : AuthKindFuels) : ℕ :=
  130000 + 300 * bits F.K_on + 100 * bits F.K_ro + 4 * bits (avlHeightCap F.K_cap)

/-- Shared handler syntax-tree size bound for CPA pre-stage and post-stage handlers. -/
abbrev cpaHandleSize (F : AuthKindFuels) : ℕ :=
  551000 + 1300 * bits F.K_on + 400 * bits F.K_ro + 20 * bits (avlHeightCap F.K_cap)

theorem emptyRoBothAvlE_size_le {Γ : List (Ty pqAtomicSig)} :
    (emptyRoBothAvlE (Γ := Γ)).size ≤ 500 :=
  PqAstSpecs.emptyRoBothAvlE_size_le

/-- Bundled `AtomBounds` for `mapComp tlAuthPrim c` from `LegBounds` on `c`. -/
theorem cpa_mapComp_bounds {Γ : List (Ty pqSig)} {r : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ r) {C R Q Z L B Q' Z' : ℕ}
    (hc : LegBounds c C R Q Z L)
    (hB : 3 * C + 78 * R ≤ 2 * B) (hQ : Q ≤ Q') (hZ : 10 * Z + L ≤ Z') :
    AtomBounds (mapComp tlAuthPrim c) B Q' Z' := by
  have hC := mapComp_cost_two_mul_le tlAuthPrim c
  rw [show sampR64W tlAuthPrim.hsmp = sampR64W rfl from funext sampR64W_tlAuthPrim] at hC
  have hQm := mapComp_queries_le tlAuthPrim primW primWS
    authPrimIfacePrimQueryWeight tlAuthPrim_primW c
  have hSz := mapComp_size_le tlAuthPrim tlAuthPrim_sizeLe c
  rw [AtomBounds, samplerZeroQueryWeight_eq]
  exact ⟨by omega, hQm.trans (hc.2.2.1.trans hQ), by omega⟩

private theorem cpa_mapComp_auto {Γ : List (Ty pqSig)} {r : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ r) {C Q B Q' : ℕ} (Z L Z' : ℕ)
    (hC : c.cost ≤ C) (hQ : c.queries primW primWS ≤ Q)
    (hB : 3 * C ≤ 2 * B) (hQQ' : Q ≤ Q') (hZZ' : 10 * Z + L ≤ Z')
    (hR : astCompW (sqWeightSpec pqPrimIface (sampR64W rfl) (fun _ => 0)) c ≤ 0 := by auto_ast)
    (hZ : astCompM (dslSizeSpec pqPrimIface) c ≤ Z := by auto_ast)
    (hL : astCompM (litSpec pqPrimIface) c ≤ L := by auto_ast) :
    AtomBounds (mapComp tlAuthPrim c) B Q' Z' := by
  rw [← comp_queries_eq_astW] at hR
  rw [← comp_size_eq_astM] at hZ
  exact cpa_mapComp_bounds c ⟨hC, hR, hQ, hZ, (comp_lit_le_astM c).trans hL⟩
    (by omega) hQQ' hZZ'

theorem liftAuthPrim1_cost_two_mul_le {a r : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface [a] r) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (embedTy a)) :
    2 * (liftAuthPrim1 c e).cost ≤
      4 + 2 * e.cost + 3 * c.cost + 78 * c.queries (fun _ => 0) (sampR64W rfl) := by
  have hm := mapComp_cost_two_mul_le tlAuthPrim c
  rw [show sampR64W tlAuthPrim.hsmp = sampR64W rfl from funext sampR64W_tlAuthPrim] at hm
  unfold liftAuthPrim1
  simp only [Comp.cost, compRename_cost]
  omega

theorem liftAuthPrim1_queries_prim_le {a r : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface [a] r) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (embedTy a)) :
    (liftAuthPrim1 c e).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      c.queries (fun _ => 1) (fun _ => 0) := by
  have hm := mapComp_queries_le tlAuthPrim (fun _ => 1) (fun _ => 0)
    authPrimIfacePrimQueryWeight tlAuthPrim_primW c
  unfold liftAuthPrim1 samplerZeroQueryWeight
  simp only [Comp.queries, compRename_queries, Nat.zero_add]
  exact hm

theorem liftAuthPrim1_size_le {a r : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface [a] r) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (embedTy a)) :
    (liftAuthPrim1 c e).size ≤ 2 + e.size + 10 * c.size + compLitSize c := by
  have hm := mapComp_size_le tlAuthPrim tlAuthPrim_sizeLe c
  unfold liftAuthPrim1
  simp only [Comp.size, compRename_size]
  omega

private theorem liftExpr1_bounds {a b : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqxdhOps [a] b) (argE : Expr pqAtomicOps Γ (embedTy a))
    (C Z : ℕ) (hC : (mapExpr e).cost + 1 ≤ C) (hZ : e.size + exprLitSize e + 1 ≤ Z) :
    (liftExpr1 e argE).cost ≤ argE.cost + C ∧ (liftExpr1 e argE).size ≤ argE.size + Z := by
  simp only [liftExpr1, Expr.cost, Expr.size, exprRename_cost, exprRename_size, mapExpr_size]
  omega

theorem fixedRoCacheE_cost {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ authFixedAtomicTy) :
    (fixedRoCacheE e).cost ≤ e.cost + 22 :=
  (liftExpr1_bounds _ e 22 25 (by decide) (by decide)).1

theorem fixedRootRoCacheE_cost {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ authFixedAtomicTy) :
    (fixedRootRoCacheE e).cost ≤ e.cost + 22 :=
  (liftExpr1_bounds _ e 22 25 (by decide) (by decide)).1

theorem fixedRoCacheE_size_le {Γ : List (Ty pqAtomicSig)}
    (fhstE : Expr pqAtomicOps Γ authFixedAtomicTy) :
    (fixedRoCacheE fhstE).size ≤ fhstE.size + 25 :=
  (liftExpr1_bounds _ fhstE 22 25 (by decide) (by decide)).2

theorem fixedRootRoCacheE_size_le {Γ : List (Ty pqAtomicSig)}
    (fhstE : Expr pqAtomicOps Γ authFixedAtomicTy) :
    (fixedRootRoCacheE fhstE).size ≤ fhstE.size + 25 :=
  (liftExpr1_bounds _ fhstE 22 25 (by decide) (by decide)).2

private theorem syncCpaSendRoC_bounds (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ authFixedAtomicTy) (roBothE : Expr pqAtomicOps Γ roBothAvlTy) :
    AtomBounds
      (syncRoBothC (I := pqAuthPrimIface) cap (fixedRoCacheE e) (fixedRootRoCacheE e) roBothE)
      (8500 * bits cap + 1894 + 2 * e.cost + roBothE.cost) 0
      (3750 + 4 * bits (avlHeightCap cap) + 2 * e.size + roBothE.size) := by
  have h1c := fixedRoCacheE_cost e
  have h2c := fixedRootRoCacheE_cost e
  have h1z := fixedRoCacheE_size_le e
  have h2z := fixedRootRoCacheE_size_le e
  have hsc := syncRoBothC_cost_le (I := pqAuthPrimIface) cap (fixedRoCacheE e) (fixedRootRoCacheE e) roBothE
  have hsq := syncRoBothC_queries_zero (I := pqAuthPrimIface)
    authPrimIfacePrimQueryWeight samplerZeroQueryWeight cap (fixedRoCacheE e) (fixedRootRoCacheE e) roBothE
  have hsz := syncRoBothC_size_le (I := pqAuthPrimIface) cap (fixedRoCacheE e) (fixedRootRoCacheE e) roBothE
  exact ⟨by omega, hsq.le, by omega⟩

theorem syncCpaSendRoC_cost_le (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ authFixedAtomicTy) (roBothE : Expr pqAtomicOps Γ roBothAvlTy) :
    (syncRoBothC (I := pqAuthPrimIface) cap (fixedRoCacheE e) (fixedRootRoCacheE e) roBothE).cost ≤
      8500 * bits cap + 1894 + 2 * e.cost + roBothE.cost :=
  (syncCpaSendRoC_bounds cap e roBothE).1

theorem bits_fuels_le_stepCostBudget (S : Setup) (b : QueryBudget) :
    let F := AuthKindFuels.ofBudget S b
    bits F.K_on ≤ bits (stepCostBudget S b) ∧ bits F.K_ro ≤ bits (stepCostBudget S b) ∧
    bits (min b.q_total S.N_send_tot) ≤ bits (stepCostBudget S b) ∧
    bits (min F.K_on S.N_dh) ≤ bits (stepCostBudget S b) ∧
    bits (4 * min F.K_on S.N_dh) ≤ bits (stepCostBudget S b) ∧
    bits (avlHeightCap F.K_cap) ≤ bits (stepCostBudget S b) := by
  obtain ⟨hOn, hRo, hSend, hDh, hAvl⟩ := ofBudget_size_bits_m5 S b
  have hOnQ := AuthKindFuels.K_on_le_q_total S b
  exact ⟨hOn, hRo, hSend, hDh, PqAstSpecs.bits_le_bits_stepCostBudget S b (by omega), hAvl⟩

private theorem cpa_bind_add {a b : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {m₁ : Comp pqAtomicOps pqAuthPrimIface Γ a}
    {m₂ : Comp pqAtomicOps pqAuthPrimIface (a :: Γ) b} {B₁ Q₁ Z₁ B₂ Q₂ Z₂ : ℕ}
    (h₁ : AtomBounds m₁ B₁ Q₁ Z₁) (h₂ : AtomBounds m₂ B₂ Q₂ Z₂) :
    AtomBounds (.bind m₁ m₂) (B₁ + B₂ + 1) (Q₁ + Q₂) (Z₁ + Z₂ + 1) := by
  simp only [AtomBounds, Comp.cost, Comp.queries, Comp.size] at h₁ h₂ ⊢
  omega

/-- Lifts `AtomBounds` across the pre-stage `.inl` wrapper `.bind m (.ret (.inl .v0))`. -/
theorem cpaWrapInl_atomBounds {a r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {m : Comp pqAtomicOps pqAuthPrimIface Γ a} {B Q Z B' Z' : ℕ}
    (hm : AtomBounds m B Q Z) (hB : B + 4 ≤ B') (hZ : Z + 4 ≤ Z') :
    AtomBounds (Comp.bind m (.ret (.inl .v0)) : Comp pqAtomicOps pqAuthPrimIface Γ (.sum a r)) B' Q Z' := by
  simp only [AtomBounds, Comp.cost, Comp.queries, Comp.size, Expr.cost, Expr.size, Expr.v0, Nat.add_zero] at hm ⊢
  omega

/-- `AtomBounds` for the post-stage reveal-DH arm `.ret (.pair aNoneAtomicE .v1)`. -/
theorem cpaRevArm_bounds {σ : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)} {B Q Z : ℕ}
    (hB : 25 ≤ B) (hZ : 25 ≤ Z := by omega) :
    AtomBounds (.ret (.pair aNoneAtomicE .v1) :
      Comp pqAtomicOps pqAuthPrimIface (.unit :: σ :: Γ) (.prod authRespAtomicTy σ)) B Q Z := by
  have hNC := aNoneAtomicE_cost_le (Γ := .unit :: σ :: Γ)
  have hNZ := aNoneAtomicE_size_le (Γ := .unit :: σ :: Γ)
  simp only [AtomBounds, Comp.cost, Comp.queries, Comp.size, Expr.cost, Expr.size, Expr.v1]
  omega

/-- Shared `AtomBounds` for lifting any CPA online (send or recv) legacy body via
`liftAuthPrim1`. -/
theorem cpaOnlineLift_bounds (S : Setup) (F : AuthKindFuels) (c0 s0 B0 sB E : ℕ) {a r : Ty pqSig}
    {Γ : List (Ty pqAtomicSig)} (c : Comp pqxdhOps pqPrimIface [a] r)
    (e : Expr pqAtomicOps Γ (embedTy a))
    (hc : LegBounds c
      (c0 + 3969 * F.K_on + 1540 * min F.K_on S.N_dh +
        s0 * min F.K_on S.N_sess_tot + 531 * F.K_ro)
      2 (cpaArmQ0 S) (12070 + 30 * bits F.K_on + 10 * bits F.K_ro) 4000)
    (hCB : 160 + 2 * E + 3 * c0 ≤ 2 * B0) (hS : 3 * s0 ≤ 2 * sB) (hE : E ≤ 8)
    (he : e.cost ≤ E ∧ e.size ≤ E := by
      simp only [Expr.cost, Expr.size, Expr.v0, Expr.v1, Expr.v2]
      omega) :
    AtomBounds (liftAuthPrim1 c e)
      (B0 + 6100 * F.K_on + 2400 * min F.K_on S.N_dh +
        sB * min F.K_on S.N_sess_tot + 797 * F.K_ro)
      (cpaArmQ0 S) (124715 + 300 * bits F.K_on + 100 * bits F.K_ro) := by
  have hC := liftAuthPrim1_cost_two_mul_le c e
  have hQm := liftAuthPrim1_queries_prim_le c e
  have hSz := liftAuthPrim1_size_le c e
  have hSM : 3 * (s0 * min F.K_on S.N_sess_tot) ≤ 2 * (sB * min F.K_on S.N_sess_tot) := by
    calc 3 * (s0 * min F.K_on S.N_sess_tot) = (3 * s0) * min F.K_on S.N_sess_tot := by ring
      _ ≤ (2 * sB) * min F.K_on S.N_sess_tot := Nat.mul_le_mul_right _ hS
      _ = 2 * (sB * min F.K_on S.N_sess_tot) := by ring
  exact ⟨by omega, hQm.trans hc.2.2.1, by omega⟩

/-- Bundled `AtomBounds` for the post-recv AVL sync and CPA state-rebuild suffix shared by plain
and hoisted `cpaRecvArmC`. -/
theorem cpaRecvPost_bounds (S : Setup) (cap : ℕ) {Γ : List (Ty pqAtomicSig)} :
    AtomBounds (syncFixedShadowRespC (I := pqAuthPrimIface) cap
        (.v0 : Expr pqAtomicOps (embedTy RSF :: authRecvQAtomicTy :: cpaSRT :: Γ) _) (.snd .v2))
      (8500 * bits cap + 2055) 0 (3905 + 4 * bits (avlHeightCap cap)) ∧
    AtomBounds (.ret (.pair (.fst .v0) (cpaRebuildE (.fst .v2) (.snd .v0))) :
        Comp pqAtomicOps pqAuthPrimIface
          (.prod authRespAtomicTy (.prod authFixedAtomicTy roBothAvlTy) :: authRecvQAtomicTy :: cpaSRT :: Γ)
          (.prod (authCodec S).R cpaSRT))
      20 0 20 := by
  have hsc := syncFixedShadowRespC_cost_le (I := pqAuthPrimIface) cap
    (.v0 : Expr pqAtomicOps (embedTy RSF :: authRecvQAtomicTy :: cpaSRT :: Γ) _) (.snd .v2)
  have hsq := syncFixedShadowRespC_queries_zero (I := pqAuthPrimIface)
    authPrimIfacePrimQueryWeight samplerZeroQueryWeight cap
    (.v0 : Expr pqAtomicOps (embedTy RSF :: authRecvQAtomicTy :: cpaSRT :: Γ) _) (.snd .v2)
  have hsz := syncFixedShadowRespC_size_le (I := pqAuthPrimIface) cap
    (.v0 : Expr pqAtomicOps (embedTy RSF :: authRecvQAtomicTy :: cpaSRT :: Γ) _) (.snd .v2)
  simp only [AtomBounds, cpaRebuildE, Comp.cost, Comp.queries, Comp.size,
    Expr.cost, Expr.size, Expr.v0, Expr.v2] at hsc hsz ⊢
  exact ⟨⟨by omega, hsq.le, by omega⟩, ⟨by omega, le_rfl, by omega⟩⟩

/-- Bundled `AtomBounds` for the post-send dual-AVL sync suffix shared by plain and hoisted
`sendPostArm`. -/
theorem cpaSendPostSync_bounds (S : Setup) (cap : ℕ) {Γ : List (Ty pqAtomicSig)} :
    AtomBounds
      (.bind (syncRoBothC cap (fixedRoCacheE (.snd (.snd (.snd .v0))))
          (fixedRootRoCacheE (.snd (.snd (.snd .v0)))) (.snd .v2))
        (.ret (.pair (.fst .v1) (.pair (.snd .v1) .v0))) :
        Comp pqAtomicOps pqAuthPrimIface (embedTy (.prod authRespTy cpaStTy) :: authSendQAtomicTy :: cpaSRT :: Γ)
          (.prod (authCodec S).R cpaSRT))
      (8500 * bits cap + 1916) 0 (3772 + 4 * bits (avlHeightCap cap)) := by
  have hs := syncCpaSendRoC_bounds cap
    (.snd (.snd (.snd (.v0 : Expr pqAtomicOps
      (embedTy (.prod authRespTy cpaStTy) :: authSendQAtomicTy :: cpaSRT :: Γ) _)))) (.snd .v2)
  simp only [AtomBounds, Comp.cost, Comp.queries, Comp.size, Expr.cost, Expr.size,
    Expr.v0, Expr.v1, Expr.v2] at hs ⊢
  omega

/-- Shared `AtomBounds` for `.bind m₁ (.caseSum scrut (.bind sync (.ret retL)) (.ret retR))`
on CPA pre-stage send arms, consuming a `cpaOnlineLift_bounds` bound on `m₁`. -/
theorem cpaCaseSumSync_bounds (S : Setup) (F : AuthKindFuels) (B0 base zOff : ℕ)
    {t a' b' out : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {m₁ : Comp pqAtomicOps pqAuthPrimIface Γ t}
    (scrut : Expr pqAtomicOps (t :: Γ) (.sum a' b'))
    (fhstE : Expr pqAtomicOps (a' :: t :: Γ) authFixedAtomicTy)
    (roBothE : Expr pqAtomicOps (a' :: t :: Γ) roBothAvlTy)
    (retL : Expr pqAtomicOps (roBothAvlTy :: a' :: t :: Γ) out)
    (retR : Expr pqAtomicOps (b' :: t :: Γ) out)
    (hm : AtomBounds m₁ (B0 + 6100 * F.K_on + 2400 * min F.K_on S.N_dh +
        0 * min F.K_on S.N_sess_tot + 797 * F.K_ro)
      (cpaArmQ0 S) (124715 + 300 * bits F.K_on + 100 * bits F.K_ro))
    (hB : B0 + 1933 ≤ base + 2055) (hZ : zOff ≤ 1400)
    (hExpr : scrut.cost ≤ 3 ∧ scrut.size ≤ 3 ∧ fhstE.cost ≤ 5 ∧ fhstE.size ≤ 5 ∧
      roBothE.cost ≤ 3 ∧ roBothE.size ≤ 3 ∧ retL.cost ≤ 18 ∧ retL.size ≤ 18 ∧
      retR.cost ≤ 22 ∧ retR.size ≤ 22 := by
      simp only [Expr.cost, Expr.size, Expr.v0, Expr.v1, Expr.v2, Expr.v3]
      omega) :
    AtomBounds
      (.bind m₁ (.caseSum scrut
        (.bind (syncRoBothC F.K_cap (fixedRoCacheE fhstE) (fixedRootRoCacheE fhstE) roBothE)
          (.ret retL))
        (.ret retR)))
      (cpaArmB S F base 2055) (cpaArmQ0 S) (cpaOnlineArmSize F - zOff) := by
  have hs := syncCpaSendRoC_bounds F.K_cap fhstE roBothE
  simp only [AtomBounds, Comp.cost, Comp.queries, Comp.size, cpaArmB, cpaOnlineArmSize] at hm hs ⊢
  omega

/-- Shared `TwoStageCostedReduction.size` closer for both `aeadCpa1KeyKindProg` and
`aeadCpa1KeyKindProgH`. -/
theorem cpaTwoStage_size_le (S : Setup) (b : QueryBudget)
    {κ : Type} {α β γ δ ε ζ : Ty pqAtomicSig} {spec : _root_.OracleSpec κ} {codec}
    (R : TwoStageCostedReduction pqAtomicOps pqAuthPrimIface spec codec α β γ δ ε ζ)
    (hInit : R.init.size ≤ 3700 + 20 * bits (min b.q_total S.N_send_tot))
    (hPre : R.handlePre.size ≤ cpaHandleSize (AuthKindFuels.ofBudget S b))
    (hCh : R.chDone.size ≤ 604) (hRes : R.resume.size ≤ 21000)
    (hPost : R.handlePost.size ≤ cpaHandleSize (AuthKindFuels.ofBudget S b))
    (hFin : R.finish.size ≤
      5104 + 80 * bits (AuthKindFuels.ofBudget S b).K_on +
        50 * bits (min (AuthKindFuels.ofBudget S b).K_on S.N_dh) +
        60 * bits (4 * min (AuthKindFuels.ofBudget S b).K_on S.N_dh)) :
    R.size ≤ reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) := by
  obtain ⟨hbOn, hbRo, hbSend, hbDh, hbDh4, hbAvl⟩ := bits_fuels_le_stepCostBudget S b
  dsimp only [TwoStageCostedReduction.size, reductionSizeBudget, cpaHandleSize] at hPre hPost ⊢
  omega

/-! ## Section 2: Shared Base, RO, and 12-Arm Dispatch Bounds -/

private theorem cpaRoArms_bounds (S : Setup) (cap : ℕ) {Γ : List (Ty pqAtomicSig)} :
    AtomBounds (.bind
        (roFixedShadowArmC aiAuthPrim cap (.pair (.snd (.snd (.fst .v1))) (.snd .v1)) .v0)
        (.ret (.pair (.fst .v0) (cpaRebuildE (.fst .v2) (.snd .v0)))) :
        Comp pqAtomicOps pqAuthPrimIface (PB 192 :: cpaSRT :: Γ) (.prod (authCodec S).R cpaSRT))
      (4420 * bits cap + 1560) 0 (2400 + 2 * bits (avlHeightCap cap)) ∧
    AtomBounds (.bind
        (roRootFixedShadowArmC aiAuthPrim cap (.pair (.snd (.snd (.fst .v1))) (.snd .v1)) .v0)
        (.ret (.pair (.fst .v0) (cpaRebuildE (.fst .v2) (.snd .v0)))) :
        Comp pqAtomicOps pqAuthPrimIface (.prod (PB 32) (PB 32) :: cpaSRT :: Γ)
          (.prod (authCodec S).R cpaSRT))
      (4420 * bits cap + 1560) 0 (2450 + 2 * bits (avlHeightCap cap)) := by
  constructor
  · have hc := roFixedShadowArmC_cost_le aiAuthPrim cap
      (.pair (.snd (.snd (.fst .v1))) (.snd .v1) : Expr pqAtomicOps (PB 192 :: cpaSRT :: Γ) _) .v0
    have hq := roFixedShadowArmC_queries_zero aiAuthPrim authPrimIfacePrimQueryWeight cap
      (.pair (.snd (.snd (.fst .v1))) (.snd .v1) : Expr pqAtomicOps (PB 192 :: cpaSRT :: Γ) _) .v0
    have hz := roFixedShadowArmC_size_le aiAuthPrim cap
      (.pair (.snd (.snd (.fst .v1))) (.snd .v1) : Expr pqAtomicOps (PB 192 :: cpaSRT :: Γ) _) .v0
    simp only [AtomBounds, cpaRebuildE, Comp.cost, Comp.queries, Comp.size, Expr.cost, Expr.size,
      Expr.v0, Expr.v1, Expr.v2, samplerZeroQueryWeight_eq, Nat.add_zero] at hc hz ⊢
    exact ⟨by omega, hq.le, by omega⟩
  · have hc := roRootFixedShadowArmC_cost_le aiAuthPrim cap
      (.pair (.snd (.snd (.fst .v1))) (.snd .v1) :
        Expr pqAtomicOps (.prod (PB 32) (PB 32) :: cpaSRT :: Γ) _) .v0
    have hq := roRootFixedShadowArmC_queries_zero aiAuthPrim authPrimIfacePrimQueryWeight cap
      (.pair (.snd (.snd (.fst .v1))) (.snd .v1) :
        Expr pqAtomicOps (.prod (PB 32) (PB 32) :: cpaSRT :: Γ) _) .v0
    have hz := roRootFixedShadowArmC_size_le aiAuthPrim cap
      (.pair (.snd (.snd (.fst .v1))) (.snd .v1) :
        Expr pqAtomicOps (.prod (PB 32) (PB 32) :: cpaSRT :: Γ) _) .v0
    simp only [AtomBounds, cpaRebuildE, Comp.cost, Comp.queries, Comp.size, Expr.cost, Expr.size,
      Expr.v0, Expr.v1, Expr.v2, samplerZeroQueryWeight_eq, Nat.add_zero] at hc hz ⊢
    exact ⟨by omega, hq.le, by omega⟩

private abbrev baseStep {arg : Ty pqSig}
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authHybridStateFixedTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSF) :
    Comp pqxdhOps pqPrimIface [arg, authHybridStateFixedTy, .prod authHybridStateFixedTy arg] RSF :=
  step (Γ₁ := [authHybridStateFixedTy, .prod authHybridStateFixedTy arg])
    (Γ₂ := [arg, authHybridStateFixedTy, .prod authHybridStateFixedTy arg]) .zero .zero

private theorem cpaBaseArmC_bounds (S : Setup) (F : AuthKindFuels) {arg : Ty pqSig}
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authHybridStateFixedTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSF)
    {Γ : List (Ty pqAtomicSig)} {C R Q : ℕ} (Z L : ℕ)
    (hC : (baseStep step).cost ≤ C) (hR : (baseStep step).queries (fun _ => 0) (sampR64W rfl) ≤ R)
    (hQ : (baseStep step).queries (fun _ => 1) (fun _ => 0) ≤ Q)
    (hB : 100 + 3 * C + 78 * R ≤ 2 * cpaArmB0 S F) (hQ4 : Q ≤ 4)
    (hZ : astCompM (dslSizeSpec pqPrimIface) (baseStep step) ≤ Z := by auto_ast)
    (hL : astCompM (litSpec pqPrimIface) (baseStep step) ≤ L := by auto_ast) :
    AtomBounds (cpaBaseArmC S step (Γ := Γ)) (cpaArmB0 S F) 4 (150 + 10 * Z + L) := by
  rw [← comp_size_eq_astM] at hZ
  have hLit := (comp_lit_le_astM _).trans hL
  dsimp only [baseStep] at hC hR hQ hZ hLit
  have hLc := liftAuthPrim1_cost_two_mul_le
    (letV (.fst (.var .zero)) fun fhst => letV (.snd (.var (.succ .zero))) fun x => step fhst x)
    (.pair (.snd (.snd (.fst .v1))) .v0 : Expr pqAtomicOps (embedTy arg :: cpaSRT :: Γ) _)
  have hLq := liftAuthPrim1_queries_prim_le
    (letV (.fst (.var .zero)) fun fhst => letV (.snd (.var (.succ .zero))) fun x => step fhst x)
    (.pair (.snd (.snd (.fst .v1))) .v0 : Expr pqAtomicOps (embedTy arg :: cpaSRT :: Γ) _)
  have hLz := liftAuthPrim1_size_le
    (letV (.fst (.var .zero)) fun fhst => letV (.snd (.var (.succ .zero))) fun x => step fhst x)
    (.pair (.snd (.snd (.fst .v1))) .v0 : Expr pqAtomicOps (embedTy arg :: cpaSRT :: Γ) _)
  unfold cpaBaseArmC
  simp only [AtomBounds, cpaRebuildE, letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    Comp.cost, Comp.queries, Comp.size, compLitSize, Expr.cost, Expr.size, exprLitSize,
    Expr.v0, Expr.v1, Expr.v2, Nat.zero_add, Nat.add_zero] at hLc hLq hLz ⊢
  omega

private theorem cpaBaseArms_bounds (S : Setup) (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)} :
    AtomBounds (cpaBaseArmC S (fun fhst u => initPrin1KeyFixedKB F fhst u) (Γ := Γ))
      (cpaArmB0 S F) 4 (150 + 10 * (400 + 2 * bits F.K_on) + 50) ∧
    AtomBounds (cpaBaseArmC S (fun fhst u => corruptFixedKB F fhst u) (Γ := Γ))
      (cpaArmB0 S F) 4 (150 + 10 * (400 + 2 * bits F.K_on) + 50) ∧
    AtomBounds (cpaBaseArmC S (fun fhst x => genSpkFixedKB F fhst x) (Γ := Γ))
      (cpaArmB0 S F) 4 (150 + 10 * (700 + 4 * bits F.K_on) + 100) ∧
    AtomBounds (cpaBaseArmC S (fun fhst x => genOpkFixedKB F fhst x) (Γ := Γ))
      (cpaArmB0 S F) 4 (150 + 10 * (500 + 2 * bits F.K_on) + 50) ∧
    AtomBounds (cpaBaseArmC S (fun fhst sk => registerFixedKB fhst sk) (Γ := Γ))
      (cpaArmB0 S F) 4 (150 + 10 * 400 + 50) := by
  have hB : 29000 + 150 * F.K_on ≤ 2 * cpaArmB0 S F := by
    unfold cpaArmB0
    omega
  exact ⟨cpaBaseArmC_bounds S F _ (400 + 2 * bits F.K_on) 50
      (initPrin1KeyFixedKB_cost_le F _ _) (initPrin1KeyFixedKB_r64_le F _ _).le
      (initPrin1KeyFixedKB_queries_prim_le F _ _) (by omega) (by omega),
    cpaBaseArmC_bounds S F _ (400 + 2 * bits F.K_on) 50
      (corruptFixedKB_cost_le F _ _) (corruptFixedKB_r64_le F _ _).le
      (corruptFixedKB_queries_prim_le F _ _).le (by omega) (by omega),
    cpaBaseArmC_bounds S F _ (700 + 4 * bits F.K_on) 100
      (genSpkFixedKB_cost_le F _ _) (genSpkFixedKB_r64_le F _ _)
      (genSpkFixedKB_queries_prim_le F _ _) (by omega) (by omega),
    cpaBaseArmC_bounds S F _ (500 + 2 * bits F.K_on) 50
      (genOpkFixedKB_cost_le F _ _) (genOpkFixedKB_r64_le F _ _).le
      (genOpkFixedKB_queries_prim_le F _ _) (by omega) (by omega),
    cpaBaseArmC_bounds S F _ 400 50
      (registerFixedKB_cost_le _ _) (registerFixedKB_r64_le _ _).le
      (registerFixedKB_queries_prim_le _ _) (by omega) (by omega)⟩

theorem cpaInitPrinArm_cost_le (S : Setup) (F : AuthKindFuels)
    {Γ : List (Ty pqAtomicSig)} :
    (cpaBaseArmC S (fun fhst u => initPrin1KeyFixedKB F fhst u) (Γ := Γ)).cost ≤ cpaArmB0 S F :=
  (cpaBaseArms_bounds S F).1.1

theorem cpaCorruptArm_cost_le (S : Setup) (F : AuthKindFuels)
    {Γ : List (Ty pqAtomicSig)} :
    (cpaBaseArmC S (fun fhst u => corruptFixedKB F fhst u) (Γ := Γ)).cost ≤ cpaArmB0 S F :=
  (cpaBaseArms_bounds S F).2.1.1

theorem cpaGenSpkArm_cost_le (S : Setup) (F : AuthKindFuels)
    {Γ : List (Ty pqAtomicSig)} :
    (cpaBaseArmC S (fun fhst x => genSpkFixedKB F fhst x) (Γ := Γ)).cost ≤ cpaArmB0 S F :=
  (cpaBaseArms_bounds S F).2.2.1.1

theorem cpaGenOpkArm_cost_le (S : Setup) (F : AuthKindFuels)
    {Γ : List (Ty pqAtomicSig)} :
    (cpaBaseArmC S (fun fhst x => genOpkFixedKB F fhst x) (Γ := Γ)).cost ≤ cpaArmB0 S F :=
  (cpaBaseArms_bounds S F).2.2.2.1.1

theorem cpaRegisterArm_cost_le (S : Setup) (F : AuthKindFuels)
    {Γ : List (Ty pqAtomicSig)} :
    (cpaBaseArmC S (fun fhst sk => registerFixedKB fhst sk) (Γ := Γ)).cost ≤ cpaArmB0 S F :=
  (cpaBaseArms_bounds S F).2.2.2.2.1

theorem cpaBaseArmC_queries_prim_le (S : Setup) {arg : Ty pqSig}
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authHybridStateFixedTy → Var Γ₂ arg →
      Comp pqxdhOps pqPrimIface Δ RSF)
    {Γ : List (Ty pqAtomicSig)} {Q : ℕ}
    (hq : (step (Γ₁ := [authHybridStateFixedTy, .prod authHybridStateFixedTy arg])
      (Γ₂ := [arg, authHybridStateFixedTy, .prod authHybridStateFixedTy arg])
      (Δ := [arg, authHybridStateFixedTy, .prod authHybridStateFixedTy arg]) .zero .zero).queries
      (fun _ => 1) (fun _ => 0) ≤ Q)
    (hQ : Q ≤ cpaArmQ0 S) :
    (cpaBaseArmC S step (Γ := Γ)).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      cpaArmQ0 S := by
  have hl := liftAuthPrim1_queries_prim_le
    (letV (.fst (.var .zero)) fun fhst => letV (.snd (.var (.succ .zero))) fun x => step fhst x)
    (.pair (.snd (.snd (.fst .v1))) .v0 : Expr pqAtomicOps (embedTy arg :: cpaSRT :: Γ) _)
  unfold cpaBaseArmC
  simp only [letV, queries_letC, Comp.queries, Nat.add_zero] at hl ⊢
  exact le_trans hl (le_trans hq hQ)

private theorem cpaRo_le_cpaArmB0 (S : Setup) (F : AuthKindFuels) :
    4420 * bits F.K_cap + 1560 ≤ cpaArmB0 S F := by
  unfold cpaArmB0
  omega

/-- Monotonicity for `cpaArmB` with additive constant offset `d`. -/
theorem cpaArmB_add_le (S : Setup) (F : AuthKindFuels) {a r1 d b r2 : ℕ}
    (h : a + r1 + d ≤ b + r2) : cpaArmB S F a r1 + d ≤ cpaArmB S F b r2 := by
  unfold cpaArmB
  omega

theorem cpaRoArm_cost_tight (S : Setup) (F : AuthKindFuels) :
    (Comp.bind
      (roFixedShadowArmC aiAuthPrim F.K_cap (.pair (.snd (.snd (.fst .v1))) (.snd .v1)) .v0)
      (.ret (.pair (.fst .v0) (cpaRebuildE (.fst .v2) (.snd .v0)))) :
      Comp pqAtomicOps pqAuthPrimIface
        [PB 192, .prod (embedTy cpaStTy) roBothAvlTy, (authCodec S).Q]
        (.prod (authCodec S).R (.prod (embedTy cpaStTy) roBothAvlTy))).cost ≤
      4420 * bits F.K_cap + 1630 :=
  (cpaRoArms_bounds S F.K_cap).1.1.trans (by omega)

theorem cpaRoRootArm_cost_tight (S : Setup) (F : AuthKindFuels) :
    (Comp.bind
      (roRootFixedShadowArmC aiAuthPrim F.K_cap (.pair (.snd (.snd (.fst .v1))) (.snd .v1)) .v0)
      (.ret (.pair (.fst .v0) (cpaRebuildE (.fst .v2) (.snd .v0)))) :
      Comp pqAtomicOps pqAuthPrimIface
        [.prod (PB 32) (PB 32), .prod (embedTy cpaStTy) roBothAvlTy, (authCodec S).Q]
        (.prod (authCodec S).R (.prod (embedTy cpaStTy) roBothAvlTy))).cost ≤
      4420 * bits F.K_cap + 1630 :=
  (cpaRoArms_bounds S F.K_cap).2.1.trans (by omega)

theorem cpaRoArm_cost_le (S : Setup) (F : AuthKindFuels) :
    (Comp.bind
      (roFixedShadowArmC aiAuthPrim F.K_cap (.pair (.snd (.snd (.fst .v1))) (.snd .v1)) .v0)
      (.ret (.pair (.fst .v0) (cpaRebuildE (.fst .v2) (.snd .v0)))) :
      Comp pqAtomicOps pqAuthPrimIface
        [PB 192, .prod (embedTy cpaStTy) roBothAvlTy, (authCodec S).Q]
        (.prod (authCodec S).R (.prod (embedTy cpaStTy) roBothAvlTy))).cost ≤
      cpaArmB0 S F :=
  (cpaRoArms_bounds S F.K_cap).1.1.trans (cpaRo_le_cpaArmB0 S F)

theorem cpaRoRootArm_cost_le (S : Setup) (F : AuthKindFuels) :
    (Comp.bind
      (roRootFixedShadowArmC aiAuthPrim F.K_cap (.pair (.snd (.snd (.fst .v1))) (.snd .v1)) .v0)
      (.ret (.pair (.fst .v0) (cpaRebuildE (.fst .v2) (.snd .v0)))) :
      Comp pqAtomicOps pqAuthPrimIface
        [.prod (PB 32) (PB 32), .prod (embedTy cpaStTy) roBothAvlTy, (authCodec S).Q]
        (.prod (authCodec S).R (.prod (embedTy cpaStTy) roBothAvlTy))).cost ≤
      cpaArmB0 S F :=
  (cpaRoArms_bounds S F.K_cap).2.1.trans (cpaRo_le_cpaArmB0 S F)

theorem cpaRoArm_queries_prim_le (S : Setup) (F : AuthKindFuels) :
    (Comp.bind
      (roFixedShadowArmC aiAuthPrim F.K_cap (.pair (.snd (.snd (.fst .v1))) (.snd .v1)) .v0)
      (.ret (.pair (.fst .v0) (cpaRebuildE (.fst .v2) (.snd .v0)))) :
      Comp pqAtomicOps pqAuthPrimIface
        [PB 192, .prod (embedTy cpaStTy) roBothAvlTy, (authCodec S).Q]
        (.prod (authCodec S).R (.prod (embedTy cpaStTy) roBothAvlTy))).queries
      authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ cpaArmQ0 S :=
  (cpaRoArms_bounds S F.K_cap).1.2.1.trans (Nat.zero_le _)

theorem cpaRoRootArm_queries_prim_le (S : Setup) (F : AuthKindFuels) :
    (Comp.bind
      (roRootFixedShadowArmC aiAuthPrim F.K_cap (.pair (.snd (.snd (.fst .v1))) (.snd .v1)) .v0)
      (.ret (.pair (.fst .v0) (cpaRebuildE (.fst .v2) (.snd .v0)))) :
      Comp pqAtomicOps pqAuthPrimIface
        [.prod (PB 32) (PB 32), .prod (embedTy cpaStTy) roBothAvlTy, (authCodec S).Q]
        (.prod (authCodec S).R (.prod (embedTy cpaStTy) roBothAvlTy))).queries
      authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ cpaArmQ0 S :=
  (cpaRoArms_bounds S F.K_cap).2.2.1.trans (Nat.zero_le _)

private theorem add12_le {x y a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 : ℕ}
    (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) (h4 : a4 ≤ b4)
    (h5 : a5 ≤ b5) (h6 : a6 ≤ b6) (h7 : a7 ≤ b7) (h8 : a8 ≤ b8)
    (h9 : a9 ≤ b9) (h10 : a10 ≤ b10) (h11 : a11 ≤ b11) (h12 : a12 ≤ b12) :
    x + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + y ≤
      x + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9 + b10 + b11 + b12 + y := by
  omega

/-- Combined `dispatchAuthQ` `AtomBounds` and kind-1 `costAt` bound covering all 7 shared base/RO
arms, reused across plain and hoisted pre/post CPA handlers. -/
theorem cpaDispatch_bounds (S : Setup) {σ out : Ty pqAtomicSig} (F : AuthKindFuels)
    (wrap : ∀ {a : Ty pqAtomicSig},
      Comp pqAtomicOps pqAuthPrimIface [a, cpaSRT, (authCodec S).Q] (.prod (authCodec S).R cpaSRT) →
      Comp pqAtomicOps pqAuthPrimIface [a, σ, (authCodec S).Q] out)
    (W base base' roC K1 : ℕ)
    (hwrap : ∀ {a : Ty pqAtomicSig} {Bm Qm Zm : ℕ}
      {m : Comp pqAtomicOps pqAuthPrimIface [a, cpaSRT, (authCodec S).Q] (.prod (authCodec S).R cpaSRT)},
      AtomBounds m Bm Qm Zm → AtomBounds (wrap m) (Bm + W) Qm (Zm + W))
    {armSO armSN : Comp pqAtomicOps pqAuthPrimIface [authSendQAtomicTy, σ, (authCodec S).Q] out}
    {armRO armRN : Comp pqAtomicOps pqAuthPrimIface [authRecvQAtomicTy, σ, (authCodec S).Q] out}
    {armRev : Comp pqAtomicOps pqAuthPrimIface [.unit, σ, (authCodec S).Q] out}
    (hSO : AtomBounds armSO (cpaArmB S F base 2055) (cpaArmQ0 S) (cpaOnlineArmSize F))
    (hSN : AtomBounds armSN (cpaArmB S F base 2055) (cpaArmQ0 S) (cpaOnlineArmSize F))
    (hRO : AtomBounds armRO (cpaArmB S F base 2055) (cpaArmQ0 S) (cpaOnlineArmSize F + 4))
    (hRN : AtomBounds armRN (cpaArmB S F base 2055) (cpaArmQ0 S) (cpaOnlineArmSize F + 4))
    (hRev : AtomBounds armRev (cpaArmB S F base 2055) (cpaArmQ0 S) 50)
    (hW : W ≤ 18) (hBase : 128970 + W ≤ base) (hBB' : base + 2077 ≤ base' + roC)
    (hK1 : 1580 + W ≤ K1) :
    let d := dispatchAuthQ (.var (.succ .zero))
      (wrap (cpaBaseArmC S (fun fhst u => initPrin1KeyFixedKB F fhst u)))
      (wrap (cpaBaseArmC S (fun fhst u => corruptFixedKB F fhst u)))
      (wrap (cpaBaseArmC S (fun fhst x => genSpkFixedKB F fhst x)))
      (wrap (cpaBaseArmC S (fun fhst x => genOpkFixedKB F fhst x)))
      armSO armSN armRO armRN
      (wrap (.bind
        (roFixedShadowArmC aiAuthPrim F.K_cap (.pair (.snd (.snd (.fst .v1))) (.snd .v1)) .v0)
        (.ret (.pair (.fst .v0) (cpaRebuildE (.fst .v2) (.snd .v0))))))
      (wrap (.bind
        (roRootFixedShadowArmC aiAuthPrim F.K_cap (.pair (.snd (.snd (.fst .v1))) (.snd .v1)) .v0)
        (.ret (.pair (.fst .v0) (cpaRebuildE (.fst .v2) (.snd .v0))))))
      armRev (wrap (cpaBaseArmC S (fun fhst sk => registerFixedKB fhst sk)))
    AtomBounds d (cpaArmB S F base' roC) (cpaArmQ0 S) (cpaHandleSize F) ∧
    (∀ (s : σ.denote) (q : AuthQuery S), authQueryKind q = 1 →
      d.costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤ 4420 * bits F.K_cap + K1) := by
  have hBaseB : cpaArmB0 S F + W ≤ cpaArmB S F base 2055 :=
    cpaArmB_add_le S F (by omega)
  have hRoLe : 4420 * bits F.K_cap + 1560 + W ≤ cpaArmB S F base 2055 :=
    (Nat.add_le_add_right (cpaRo_le_cpaArmB0 S F) W).trans hBaseB
  have hQ4 : 4 ≤ cpaArmQ0 S := by
    clear * -
    dsimp only [cpaArmQ0]
    omega
  obtain ⟨h1, h2, h3, h4, h12⟩ := cpaBaseArms_bounds S F (Γ := [(authCodec S).Q])
  obtain ⟨hRo, hRoR⟩ := cpaRoArms_bounds S F.K_cap (Γ := [(authCodec S).Q])
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · refine (dispatchAuthQ_cost_le _ _ _ _ _ _ _ _ _ _ _ _ _ (B := cpaArmB S F base 2055)
      ((hwrap h1).1.trans hBaseB) ((hwrap h2).1.trans hBaseB)
      ((hwrap h3).1.trans hBaseB) ((hwrap h4).1.trans hBaseB)
      hSO.1 hSN.1 hRO.1 hRN.1
      ((hwrap hRo).1.trans hRoLe) ((hwrap hRoR).1.trans hRoLe)
      hRev.1 ((hwrap h12).1.trans hBaseB)).trans ?_
    simp only [Expr.cost]
    exact (Nat.add_assoc _ 1 21).symm ▸ cpaArmB_add_le S F (by
      clear * - hBB'
      omega)
  · exact dispatchAuthQ_queries_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      ((hwrap h1).2.1.trans hQ4) ((hwrap h2).2.1.trans hQ4)
      ((hwrap h3).2.1.trans hQ4) ((hwrap h4).2.1.trans hQ4)
      hSO.2.1 hSN.2.1 hRO.2.1 hRN.2.1
      ((hwrap hRo).2.1.trans (Nat.zero_le _)) ((hwrap hRoR).2.1.trans (Nat.zero_le _))
      hRev.2.1 ((hwrap h12).2.1.trans hQ4)
  · refine (dispatchAuthQ_size_le _ _ _ _ _ _ _ _ _ _ _ _ _).trans ?_
    refine (add12_le (hwrap h1).2.2 (hwrap h2).2.2 (hwrap h3).2.2 (hwrap h4).2.2
      hSO.2.2 hSN.2.2 hRO.2.2 hRN.2.2 (hwrap hRo).2.2 (hwrap hRoR).2.2
      hRev.2.2 (hwrap h12).2.2).trans ?_
    clear * - hW
    simp only [Expr.size, cpaOnlineArmSize, cpaHandleSize]
    omega
  · intro s q hk
    refine (dispatchAuthQ_v1_costAt_kind1_le _ _ _ _ _ _ _ _ _ _ _ _ s q .nil
      (B₁ := 4420 * bits F.K_cap + 1560 + W) hk (hwrap hRo).1 (hwrap hRoR).1).trans ?_
    clear * - hK1
    omega

/-! ## Section 3: Plain Online Arms, Stage Bounds, and Top-Level Exports -/

private theorem cpaSendSlot_leg (S : Setup) (F : AuthKindFuels) (opk pre : Bool) {r : Ty pqSig}
    (k : Comp pqxdhOps pqPrimIface _ r) (hk : LegBounds k 25 0 0 35 0) :
    LegBounds (Γ := [.prod cpaStTy sendQTy])
      (letV (.fst (.var .zero)) fun s =>
       letV (.snd (.var (.succ .zero))) fun x =>
       letV (.fst (v s)) fun idx =>
       letV (.fst (.snd (v s))) fun ns =>
       letV (.snd (.snd (v s))) fun fhst =>
       Comp.bind (AuthCoreKArms.cpaSendSlotKB S F.K_on F.K_ro opk pre idx ns fhst x) k)
      (85950 + 3969 * F.K_on + 1540 * min F.K_on S.N_dh +
        0 * min F.K_on S.N_sess_tot + 531 * F.K_ro) 2 (cpaArmQ0 S)
      (12070 + 30 * bits F.K_on + 10 * bits F.K_ro) 4000 := by
  have hdh : min F.K_on S.N_dh ≤ S.N_dh := Nat.min_le_right _ _
  simp only [LegBounds, letV, v, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    Comp.cost, Comp.queries, Comp.size, compLitSize, Expr.cost, Expr.size, exprLitSize, Nat.zero_add]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · grw [cpaSendSlotKB_cost_le]
    omega
  · grw [cpaSendSlotKB_r64_le]
    omega
  · refine (Nat.add_le_add (cpaSendSlotKB_queries_prim_le ..) hk.2.2.1).trans ?_
    dsimp only [cpaArmQ0]
    omega
  · grw [cpaSendSlotKB_size_le]
    omega
  · grw [cpaSendSlotKB_litSize_le]
    omega

private theorem cpaRevInl_bounds {σ r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)} {B Q Z : ℕ}
    (hB : 26 ≤ B) (hZ : 26 ≤ Z := by omega) :
    AtomBounds (.ret (.inl (.pair aNoneAtomicE .v1)) :
      Comp pqAtomicOps pqAuthPrimIface (.unit :: σ :: Γ) (.sum (.prod authRespAtomicTy σ) r)) B Q Z := by
  have hNC := aNoneAtomicE_cost_le (Γ := .unit :: σ :: Γ)
  have hNZ := aNoneAtomicE_size_le (Γ := .unit :: σ :: Γ)
  simp only [AtomBounds, Comp.cost, Comp.queries, Comp.size, Expr.cost, Expr.size, Expr.v1]
  omega

private theorem cpaKindHandlesC_bounds (S : Setup) (F : AuthKindFuels) :
    (AtomBounds (cpaKindHandlePreC S F) (cpaArmB S F 129000 2080) (cpaArmQ0 S) (cpaHandleSize F) ∧
      ∀ (s : cpaSRT.denote) (q : AuthQuery S), authQueryKind q = 1 →
        (cpaKindHandlePreC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
          4420 * bits F.K_cap + 1650) ∧
    (AtomBounds (cpaKindHandlePostC S F) (cpaArmB S F 129000 2080) (cpaArmQ0 S) (cpaHandleSize F) ∧
      ∀ (s : cpaSRT.denote) (q : AuthQuery S), authQueryKind q = 1 →
        (cpaKindHandlePostC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
          4420 * bits F.K_cap + 1650) := by
  have hdh : min F.K_on S.N_dh ≤ S.N_dh := Nat.min_le_right _ _
  have hsess : min F.K_on S.N_sess_tot ≤ S.N_sess_tot := Nat.min_le_right _ _
  have hRcv : ∀ opk : Bool,
      AtomBounds (cpaRecvArmC S F opk (Γ := [(authCodec S).Q]))
        (cpaArmB S F 128970 2055) (cpaArmQ0 S) (cpaOnlineArmSize F) := by
    intro opk
    obtain ⟨hS1, hS2⟩ := cpaRecvPost_bounds S F.K_cap (Γ := [(authCodec S).Q])
    unfold cpaRecvArmC
    refine (cpa_bind_add (cpa_bind_add
      (cpaOnlineLift_bounds S F 83830 7450 125840 11300 8 _ _ ?_ (by decide) (by decide) (by decide))
      hS1) hS2).mono ?_
    · simp only [LegBounds, letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
        Comp.cost, Comp.queries, Comp.size, compLitSize, Expr.cost, Expr.size, exprLitSize,
        Nat.zero_add]
      refine ⟨?_, cpaRecvKC_r64_le .., ?_, ?_, cpaRecvKC_litSize_le ..⟩
      · grw [cpaRecvKC_cost_le]
        omega
      · refine (cpaRecvKC_queries_prim_le ..).trans ?_
        dsimp only [cpaArmQ0]
        omega
      · grw [cpaRecvKC_size_le]
        omega
    · clear * -
      dsimp only [cpaArmB, cpaOnlineArmSize]
      omega
  refine ⟨?_, ?_⟩
  · unfold cpaKindHandlePreC
    refine cpaDispatch_bounds S F (fun m => Comp.bind m (.ret (.inl .v0)))
      4 128974 129000 2080 1650 (fun hm => cpaWrapInl_atomBounds hm le_rfl le_rfl)
      ?_ ?_
      (cpaWrapInl_atomBounds (hRcv true) (cpaArmB_add_le S F (by decide)) le_rfl)
      (cpaWrapInl_atomBounds (hRcv false) (cpaArmB_add_le S F (by decide)) le_rfl)
      (cpaRevInl_bounds (by
        clear * -
        dsimp only [cpaArmB]
        omega))
      (by decide) (by decide) (by decide) (by decide)
    all_goals
      dsimp only
      refine cpaCaseSumSync_bounds S F 129011 128974 0 _ _ _ _ _
        (cpaOnlineLift_bounds S F 85950 0 129011 0 6 _ _ (cpaSendSlot_leg S F _ true _ ?_)
          (by decide) (by decide) (by decide))
        (by decide) (by decide)
      simp only [LegBounds, caseSumV, v, Comp.cost, Comp.queries, Comp.size, compLitSize,
        Expr.cost, Expr.size, exprLitSize]
      omega
  · unfold cpaKindHandlePostC
    refine cpaDispatch_bounds S F (fun m => m) 0 128970 129000 2080 1650 (fun hm => hm)
      ?_ ?_
      ((hRcv true).mono ⟨le_rfl, le_rfl, Nat.le_add_right _ _⟩)
      ((hRcv false).mono ⟨le_rfl, le_rfl, Nat.le_add_right _ _⟩)
      (cpaRevArm_bounds (by
        clear * -
        dsimp only [cpaArmB]
        omega))
      (by decide) (by decide) (by decide) (by decide)
    all_goals
      dsimp only
      refine (cpa_bind_add
        (cpaOnlineLift_bounds S F 85950 0 129011 0 6 _ _ (cpaSendSlot_leg S F _ false _ ?_)
          (by decide) (by decide) (by decide))
        (cpaSendPostSync_bounds S F.K_cap (Γ := [(authCodec S).Q]))).mono ?_
      · simp only [LegBounds, caseSumV, v, aNone, Comp.cost, Comp.queries, Comp.size, compLitSize,
          Expr.cost, Expr.size, exprLitSize]
        omega
      · clear * -
        dsimp only [cpaArmB, cpaOnlineArmSize]
        omega

private theorem cpa_dropShadow1_bounds {s r : Ty pqSig} {Γ : List (Ty pqSig)}
    (c : Comp pqxdhOps pqPrimIface (s :: Γ) r) {C Q B Q' : ℕ} (Z L Z' : ℕ)
    (hC : c.cost ≤ C) (hQ : c.queries primW primWS ≤ Q)
    (hB : 8 + 3 * C ≤ 2 * B) (hQQ' : Q ≤ Q') (hZZ' : 4 + 10 * Z + L ≤ Z')
    (hR : astCompW (sqWeightSpec pqPrimIface (sampR64W rfl) (fun _ => 0)) c ≤ 0 := by auto_ast)
    (hZ : astCompM (dslSizeSpec pqPrimIface) c ≤ Z := by auto_ast)
    (hL : astCompM (litSpec pqPrimIface) c ≤ L := by auto_ast) :
    AtomBounds
      (.bind (.ret (.fst .v0)) (compRename dropShadow1 (mapComp tlAuthPrim c)) :
        Comp pqAtomicOps pqAuthPrimIface (.prod (embedTy s) roBothAvlTy :: embedCtx Γ) (embedTy r))
      B Q' Z' := by
  have hM := cpa_mapComp_auto c (B := (3 * C + 1) / 2) (Q' := Q')
    Z L (10 * Z + L) hC hQ (by omega) hQQ' le_rfl hR hZ hL
  simp only [AtomBounds, Comp.cost, Comp.queries, Comp.size, Expr.cost, Expr.size, Expr.v0,
    compRename_cost, compRename_queries, compRename_size, Nat.zero_add] at hM ⊢
  omega

private theorem cpaKindInitC_bounds (S : Setup) (b : QueryBudget) :
    AtomBounds (cpaKindInitC S b) (1000 + 2 * Nat.log 2 S.N_sess_tot) 0
      (3600 + 20 * bits (min b.q_total S.N_send_tot)) := by
  have hLog := bits_min_send_le_log_sess S b
  have hM := cpa_mapComp_auto (cpaInitC S b.q_total)
    (B := 150 + 2 * Nat.log 2 S.N_sess_tot) (Q' := 0)
    (300 + 2 * bits (min b.q_total S.N_send_tot)) 50 (3050 + 20 * bits (min b.q_total S.N_send_tot))
    (cpa_init_cost S b.q_total).le (cpa_init_queries S b.q_total).le (by omega) le_rfl (by omega)
  have hEC := PqAstSpecs.emptyRoBothAvlE_cost_le (Γ := [.prod .unit (embedTy cpaStTy), .unit])
  have hEZ := emptyRoBothAvlE_size_le (Γ := [.prod .unit (embedTy cpaStTy), .unit])
  unfold cpaKindInitC
  simp only [AtomBounds, Comp.cost, Comp.queries, Comp.size, Expr.cost, Expr.size, Expr.v0,
    Nat.add_zero] at hM ⊢
  omega

private theorem cpaKindChDoneC_bounds : AtomBounds cpaKindChDoneC 25000 0 600 :=
  cpa_dropShadow1_bounds cpaDefaultChC 50 50 600
    (cpa_chDone_cost ⟨0, 0, 0, 0, 0, 0⟩ 0).le (cpa_chDone_queries ⟨0, 0, 0, 0, 0, 0⟩ 0).le
    (by omega) le_rfl (by omega)

private theorem cpaKindResumeC_bounds (S : Setup) : AtomBounds (cpaKindResumeC S) 32000 0 21000 := by
  have hD := cpa_dropShadow1_bounds cpaResumeC (B := 31900) (Q' := 0) 2000 200 20300
    (cpa_resume_cost S 0).le (cpa_resume_queries S 0).le (by omega) le_rfl (by omega)
  unfold cpaKindResumeC
  simp only [AtomBounds, Comp.cost, Comp.queries, Comp.size, Expr.cost, Expr.size,
    Expr.v0, Expr.v1, Nat.add_zero] at hD ⊢
  omega

private theorem cpaKindFinishC_bounds (S : Setup) (F : AuthKindFuels) :
    AtomBounds (cpaKindFinishC S F)
      (200 + 620 * min F.K_on S.N_dh + 1632 * (min F.K_on S.N_dh) ^ 2 +
        150 * F.K_on + 14267 * F.K_on ^ 2)
      (20 + 20 * S.N_dh)
      (5100 + 80 * bits F.K_on + 50 * bits (min F.K_on S.N_dh) + 60 * bits (4 * min F.K_on S.N_dh)) := by
  have hMin : min F.K_on S.N_dh ≤ S.N_dh := Nat.min_le_right _ _
  exact cpa_dropShadow1_bounds (cpaFinishC S F.K_on)
    (500 + 8 * bits F.K_on + 5 * bits (min F.K_on S.N_dh) + 6 * bits (4 * min F.K_on S.N_dh)) 50
    (5100 + 80 * bits F.K_on + 50 * bits (min F.K_on S.N_dh) + 60 * bits (4 * min F.K_on S.N_dh))
    (cpa_finish_cost S F.K_on).le (cpa_finish_queries S F.K_on).le
    (by omega) (by omega) (by omega)

theorem cpaKindInitC_cost_le (S : Setup) (b : QueryBudget) :
    (cpaKindInitC S b).cost ≤ 1000 + 2 * Nat.log 2 S.N_sess_tot :=
  (cpaKindInitC_bounds S b).1

theorem cpaKindInitC_queries_prim_le (S : Setup) (b : QueryBudget) :
    (cpaKindInitC S b).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight = 0 :=
  Nat.eq_zero_of_le_zero (cpaKindInitC_bounds S b).2.1

theorem cpaKindChDoneC_cost_le :
    cpaKindChDoneC.cost ≤ 25000 :=
  cpaKindChDoneC_bounds.1

theorem cpaKindChDoneC_queries_prim_le :
    cpaKindChDoneC.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight = 0 :=
  Nat.eq_zero_of_le_zero cpaKindChDoneC_bounds.2.1

theorem cpaKindResumeC_cost_le (S : Setup) :
    (cpaKindResumeC S).cost ≤ 32000 :=
  (cpaKindResumeC_bounds S).1

theorem cpaKindResumeC_queries_prim_le (S : Setup) :
    (cpaKindResumeC S).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight = 0 :=
  Nat.eq_zero_of_le_zero (cpaKindResumeC_bounds S).2.1

theorem cpaKindFinishC_cost_le (S : Setup) (F : AuthKindFuels) :
    (cpaKindFinishC S F).cost ≤
      200 + 620 * min F.K_on S.N_dh + 1632 * (min F.K_on S.N_dh) ^ 2 +
        150 * F.K_on + 14267 * F.K_on ^ 2 :=
  (cpaKindFinishC_bounds S F).1

theorem cpaKindFinishC_queries_prim_le (S : Setup) (F : AuthKindFuels) :
    (cpaKindFinishC S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      20 + 20 * S.N_dh :=
  (cpaKindFinishC_bounds S F).2.1

theorem cpaKindHandlePreC_costAt_kind1_le (S : Setup) (F : AuthKindFuels)
    (s : (Ty.prod (embedTy cpaStTy) roBothAvlTy).denote) (q : AuthQuery S)
    (hk : authQueryKind q = 1) :
    (cpaKindHandlePreC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      4420 * bits F.K_cap + 1650 :=
  (cpaKindHandlesC_bounds S F).1.2 s q hk

theorem cpaKindHandlePreC_cost_le (S : Setup) (F : AuthKindFuels) :
    (cpaKindHandlePreC S F).cost ≤
      129000 + 6100 * F.K_on + 2400 * min F.K_on S.N_dh + 11300 * min F.K_on S.N_sess_tot +
        797 * F.K_ro + (8500 * bits F.K_cap + 2080) :=
  (cpaKindHandlesC_bounds S F).1.1.1

theorem cpaKindHandlePreC_costAt_kind0_le (S : Setup) (F : AuthKindFuels)
    (s : (Ty.prod (embedTy cpaStTy) roBothAvlTy).denote) (q : AuthQuery S)
    (hk : authQueryKind q = 0) :
    (cpaKindHandlePreC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      129000 + 6100 * F.K_on + 2400 * min F.K_on S.N_dh + 11300 * min F.K_on S.N_sess_tot +
        797 * F.K_ro + (8500 * bits F.K_cap + 2080) := by
  let _ := hk
  exact (Comp.costAt_le_cost _ _).trans (cpaKindHandlePreC_cost_le S F)

theorem cpaKindHandlePreC_queries_prim_le (S : Setup) (F : AuthKindFuels) :
    (cpaKindHandlePreC S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      40 + 30 * S.N_dh + 12 * S.N_sess_tot :=
  (cpaKindHandlesC_bounds S F).1.1.2.1

theorem cpaKindHandlePostC_costAt_kind1_le (S : Setup) (F : AuthKindFuels)
    (s : (Ty.prod (embedTy cpaStTy) roBothAvlTy).denote) (q : AuthQuery S)
    (hk : authQueryKind q = 1) :
    (cpaKindHandlePostC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      4420 * bits F.K_cap + 1650 :=
  (cpaKindHandlesC_bounds S F).2.2 s q hk

theorem cpaKindHandlePostC_cost_le (S : Setup) (F : AuthKindFuels) :
    (cpaKindHandlePostC S F).cost ≤
      129000 + 6100 * F.K_on + 2400 * min F.K_on S.N_dh + 11300 * min F.K_on S.N_sess_tot +
        797 * F.K_ro + (8500 * bits F.K_cap + 2080) :=
  (cpaKindHandlesC_bounds S F).2.1.1

theorem cpaKindHandlePostC_costAt_kind0_le (S : Setup) (F : AuthKindFuels)
    (s : (Ty.prod (embedTy cpaStTy) roBothAvlTy).denote) (q : AuthQuery S)
    (hk : authQueryKind q = 0) :
    (cpaKindHandlePostC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      129000 + 6100 * F.K_on + 2400 * min F.K_on S.N_dh + 11300 * min F.K_on S.N_sess_tot +
        797 * F.K_ro + (8500 * bits F.K_cap + 2080) := by
  let _ := hk
  exact (Comp.costAt_le_cost _ _).trans (cpaKindHandlePostC_cost_le S F)

theorem cpaKindHandlePostC_queries_prim_le (S : Setup) (F : AuthKindFuels) :
    (cpaKindHandlePostC S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      40 + 30 * S.N_dh + 12 * S.N_sess_tot :=
  (cpaKindHandlesC_bounds S F).2.1.2.1

theorem cpaSharedArms_size_le (S : Setup) (b : QueryBudget) (F : AuthKindFuels) :
    (cpaKindInitC S b).size ≤ 3600 + 20 * bits (min b.q_total S.N_send_tot) ∧
    cpaKindChDoneC.size ≤ 600 ∧
    (cpaKindFinishC S F).size ≤
      5100 + 80 * bits F.K_on + 50 * bits (min F.K_on S.N_dh) + 60 * bits (4 * min F.K_on S.N_dh) ∧
    (Comp.bind
      (roFixedShadowArmC aiAuthPrim F.K_cap (.pair (.snd (.snd (.fst .v1))) (.snd .v1)) .v0)
      (.ret (.pair (.fst .v0) (cpaRebuildE (.fst .v2) (.snd .v0)))) :
      Comp pqAtomicOps pqAuthPrimIface [PB 192, .prod (embedTy cpaStTy) roBothAvlTy, (authCodec S).Q]
        (.prod (authCodec S).R (.prod (embedTy cpaStTy) roBothAvlTy))).size ≤
      2400 + 2 * bits (avlHeightCap F.K_cap) ∧
    (Comp.bind
      (roRootFixedShadowArmC aiAuthPrim F.K_cap (.pair (.snd (.snd (.fst .v1))) (.snd .v1)) .v0)
      (.ret (.pair (.fst .v0) (cpaRebuildE (.fst .v2) (.snd .v0)))) :
      Comp pqAtomicOps pqAuthPrimIface [.prod (PB 32) (PB 32), .prod (embedTy cpaStTy) roBothAvlTy, (authCodec S).Q]
        (.prod (authCodec S).R (.prod (embedTy cpaStTy) roBothAvlTy))).size ≤
      2450 + 2 * bits (avlHeightCap F.K_cap) ∧
    (cpaBaseArmC S (fun fhst u => initPrin1KeyFixedKB F fhst u) (Γ := [(authCodec S).Q])).size ≤
      150 + 10 * (400 + 2 * bits F.K_on) + 50 ∧
    (cpaBaseArmC S (fun fhst u => corruptFixedKB F fhst u) (Γ := [(authCodec S).Q])).size ≤
      150 + 10 * (400 + 2 * bits F.K_on) + 50 ∧
    (cpaBaseArmC S (fun fhst x => genSpkFixedKB F fhst x) (Γ := [(authCodec S).Q])).size ≤
      150 + 10 * (700 + 4 * bits F.K_on) + 100 ∧
    (cpaBaseArmC S (fun fhst x => genOpkFixedKB F fhst x) (Γ := [(authCodec S).Q])).size ≤
      150 + 10 * (500 + 2 * bits F.K_on) + 50 ∧
    (cpaBaseArmC S (fun fhst sk => registerFixedKB fhst sk) (Γ := [(authCodec S).Q])).size ≤
      150 + 10 * 400 + 50 := by
  obtain ⟨hB1, hB2, hB3, hB4, hB12⟩ := cpaBaseArms_bounds S F (Γ := [(authCodec S).Q])
  obtain ⟨hRo, hRoR⟩ := cpaRoArms_bounds S F.K_cap (Γ := [(authCodec S).Q])
  exact ⟨(cpaKindInitC_bounds S b).2.2, cpaKindChDoneC_bounds.2.2, (cpaKindFinishC_bounds S F).2.2,
    hRo.2.2, hRoR.2.2, hB1.2.2, hB2.2.2, hB3.2.2, hB4.2.2, hB12.2.2⟩

theorem aeadCpa1KeyKindProg_size_le (S : Setup) (b : QueryBudget) :
    (aeadCpa1KeyKindProg S b).size ≤
      reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) := by
  obtain ⟨hPre, hPost⟩ := cpaKindHandlesC_bounds S (AuthKindFuels.ofBudget S b)
  exact cpaTwoStage_size_le S b (aeadCpa1KeyKindProg S b)
    ((cpaKindInitC_bounds S b).2.2.trans (by omega)) hPre.1.2.2
    (cpaKindChDoneC_bounds.2.2.trans (by omega)) (cpaKindResumeC_bounds S).2.2
    hPost.1.2.2 ((cpaKindFinishC_bounds S (AuthKindFuels.ofBudget S b)).2.2.trans (by omega))

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostCpa
