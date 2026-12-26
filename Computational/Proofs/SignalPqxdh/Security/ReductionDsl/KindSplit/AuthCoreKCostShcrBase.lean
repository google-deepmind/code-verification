/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LegacySpec.Pqxdh.Security.Auth.Headline  -- proof-setup: allow-public-import
public import Computational.Proofs.LegacySpec.Pqxdh.Security.CostedBudgets  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.AtomicLift  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKBranchCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.PqAstSpecs
import Computational.Proofs.ReductionDsl.KindedCost
import Computational.Proofs.ReductionDsl.Size
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeShCrProofs
meta import Computational.Proofs.WordRAM.Compile.Auto.AstTactic

/-!
# Parameterized ShCr Cost, Query, and Size Bounds

Shared parameterized proof core for both the plain (`AuthCoreKCostShcr`, `AuthCoreKCostShcrPost`)
and hoisted (`AuthCoreKCostShcrH`, `AuthCoreKCostShcrPostH`) two-stage ShCr kind-split reductions.
Both variants share every arm except `sendKC`; instantiating `ShcrSendHooks` recovers both plain
and hoisted cost, query, and size theorems without proof duplication.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostShcrBase

open _root_.ReductionDsl (
  Ty Var Comp Expr pqAtomicSig pqAtomicOps PB bits bits_mono reductionSizeBudget
  TwoStageCostedReduction)
open _root_.SignalPqxdh (Setup QueryBudget AuthQuery)
open _root_.SignalPqxdh.LegacyCosted (
  pqSig pqxdhOps pqPrimIface B primIfacePrimQueryWeight)
open _root_.SignalPqxdh.Costed (authCodec pqAuthPrimIface)
open _root_.SignalPqxdh.Security (
  stepCostBudget authQueryKind authPrimIfacePrimQueryWeight samplerZeroQueryWeight)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  aiAuthPrim embedTy mapComp tlAuthPrim tlAuthPrim_primW tlAuthPrim_sizeLe
  mapComp_cost_two_mul_le mapComp_queries_le mapComp_size_le
  compRename_cost compRename_queries compRename_size compLitSize exprLitSize sampR64W)
open _root_.SignalPqxdh.Security.ReductionDsl (authStateTy)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (
  Ext RS SCS shcrStTy pauseTy sendQTy recvQTy
  v letV bindV eCaseOpt buPqspkB pdBu
  shcrReductionAuthProg shcrInit1KeyC shcrInit1KeyC_cost_le_tight
  shcrGenSpkB tryPauseC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (
  avlHeightCap)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels roBothAvlTy emptyRoBothAvlE authQueryAtomicTy authRespAtomicTy
  authSendQAtomicTy authRecvQAtomicTy
  baseRoCacheE baseRootRoCacheE dispatchAuthQ aNoneAtomicE
  initPrin1KeyKB corruptKB genOpkKB registerKB
  roBaseShadowArmC roRootBaseShadowArmC syncRoBothC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms (
  liftAuthPrim1 syncShcrShadowRespC shcrBaseArmC
  shcrKindInitC shcrKindChDoneC shcrKindResumeC shcrKindFinishC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase (
  dispatchAuthQ_v1_costAt_kind1_le dispatchAuthQ_cost_le dispatchAuthQ_queries_le
  dispatchAuthQ_size_le
  roBaseShadowArmC_cost_le roBaseShadowArmC_queries_zero roBaseShadowArmC_size_le
  roRootBaseShadowArmC_cost_le roRootBaseShadowArmC_queries_zero roRootBaseShadowArmC_size_le
  syncRoBothC_cost_le syncRoBothC_queries_zero syncRoBothC_size_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKBranchCost (
  HsBranchBounds hsBranchBounds_of_ast
  shcrAcceptKB_cost_le shcrAcceptKB_r64_le shcrAcceptKB_queries_prim_le
  shcrAcceptKB_size_le shcrAcceptKB_litSize_le
  shcrResumeKC_cost_le shcrResumeKC_r64_le shcrResumeKC_queries_prim_le
  shcrResumeKC_size_le shcrResumeKC_litSize_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.PqAstSpecs (
  sampR64W_tlAuthPrim emptyRoBothAvlE_cost_le emptyRoBothAvlE_size_le
  aNoneAtomicE_cost_le aNoneAtomicE_size_le
  ofBudget_size_bits_m5 ofBudget_K_on1_le bits_le_bits_stepCostBudget)

/-- Parameterized `shcrSendKC` function signature shared by plain and hoisted ShCr reductions. -/
abbrev ShcrSendFn :=
  Bool → ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
    Var Γ₁ shcrStTy → Var Γ₂ sendQTy → Comp pqxdhOps pqPrimIface Δ SCS

/-- Bounds on a `ShcrSendFn` needed to prove all pre-stage, post-stage, and total size bounds. -/
structure ShcrSendHooks (S : Setup) (F : AuthKindFuels) (sendFn : ShcrSendFn) where
  costBase : ℕ
  queryBase : ℕ
  hQueryBase : queryBase ≤ 25
  cost_le : ∀ (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
      (s : Var Γ₁ shcrStTy) (x : Var Γ₂ sendQTy),
      (sendFn opk (Δ := Δ) s x).cost ≤ costBase + 3570 * F.K_on + 1030 * min F.K_on S.N_dh + 531 * F.K_ro
  r64_le : ∀ (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
      (s : Var Γ₁ shcrStTy) (x : Var Γ₂ sendQTy),
      (sendFn opk (Δ := Δ) s x).queries (fun _ => 0) (sampR64W rfl) ≤ 2
  queries_prim_le : ∀ (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
      (s : Var Γ₁ shcrStTy) (x : Var Γ₂ sendQTy),
      (sendFn opk (Δ := Δ) s x).queries primIfacePrimQueryWeight
          _root_.SignalPqxdh.LegacyCosted.samplerZeroQueryWeight ≤
        queryBase + 10 * min F.K_on S.N_dh
  size_le : ∀ (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
      (s : Var Γ₁ shcrStTy) (x : Var Γ₂ sendQTy),
      (sendFn opk (Δ := Δ) s x).size ≤ 9000 + 20 * bits F.K_on + 10 * bits F.K_ro
  litSize_le : ∀ (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
      (s : Var Γ₁ shcrStTy) (x : Var Γ₂ sendQTy),
      compLitSize (sendFn opk (Δ := Δ) s x) ≤ 3000

/-- Atomic ShCr shadow state type `(embedTy shcrStTy, roBothAvlTy)`. -/
abbrev shcrShadowStTy : Ty pqAtomicSig :=
  .prod (embedTy shcrStTy) roBothAvlTy

/-- Unpacks a pair `(s, x)` via two `letV` bindings and applies a two-variable `pqxdhOps` step. -/
abbrev shcrStep2 {a b r : Ty pqSig}
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ a → Var Γ₂ b → Comp pqxdhOps pqPrimIface Δ r) :
    Comp pqxdhOps pqPrimIface [.prod a b] r :=
  letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x => step s x

/-- Lifts a two-variable ShCr step and synchronizes the dual-AVL RO shadow state. -/
abbrev shcrSyncArmC (cap : ℕ) {a : Ty pqSig}
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ shcrStTy → Var Γ₂ a → Comp pqxdhOps pqPrimIface Δ SCS)
    {Γ : List (Ty pqAtomicSig)}
    (argE : Expr pqAtomicOps Γ (.prod (embedTy shcrStTy) (embedTy a)))
    (roBothE : Expr pqAtomicOps (.prod authRespAtomicTy (embedTy shcrStTy) :: Γ) roBothAvlTy) :
    Comp pqAtomicOps pqAuthPrimIface Γ (.prod authRespAtomicTy shcrShadowStTy) :=
  .bind (liftAuthPrim1 (shcrStep2 step) argE) (syncShcrShadowRespC cap .v0 roBothE)

/-- Shared 12-arm `dispatchAuthQ` skeleton parameterized by base-arm wrapper and send/reveal arms,
    definitionally equal to both `shcrKindHandlePostC_gen` and `shcrKindHandlePreC_gen`. -/
abbrev shcrDispatchC {out : Ty pqAtomicSig} (S : Setup) (F : AuthKindFuels)
    (wrap : ∀ {a : Ty pqAtomicSig},
      Comp pqAtomicOps pqAuthPrimIface [a, shcrShadowStTy, (authCodec S).Q]
        (.prod (authCodec S).R shcrShadowStTy) →
      Comp pqAtomicOps pqAuthPrimIface [a, shcrShadowStTy, (authCodec S).Q] out)
    (armSO armSN : Comp pqAtomicOps pqAuthPrimIface
      [authSendQAtomicTy, shcrShadowStTy, (authCodec S).Q] out)
    (armRev : Comp pqAtomicOps pqAuthPrimIface
      [.unit, shcrShadowStTy, (authCodec S).Q] out) :
    Comp pqAtomicOps pqAuthPrimIface [shcrShadowStTy, (authCodec S).Q] out :=
  dispatchAuthQ (.var (.succ .zero))
    (wrap (shcrBaseArmC (S := S) (fun st u => initPrin1KeyKB F st u)))
    (wrap (shcrBaseArmC (S := S) (fun st u => corruptKB F st u)))
    (wrap (.bind (liftAuthPrim1 (shcrStep2 (fun s x => shcrGenSpkB S F.K_on s x)) (.pair (.fst .v1) .v0))
      (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v2))))))
    (wrap (shcrBaseArmC (S := S) (fun st x => genOpkKB F st x)))
    armSO armSN
    (wrap (shcrSyncArmC F.K_cap (fun s x => AuthCoreKArms.shcrAcceptKB S F.K_on F.K_ro true s x)
      (.pair (.fst .v1) .v0) (.snd .v2)))
    (wrap (shcrSyncArmC F.K_cap (fun s x => AuthCoreKArms.shcrAcceptKB S F.K_on F.K_ro false s x)
      (.pair (.fst .v1) .v0) (.snd .v2)))
    (wrap (.bind (roBaseShadowArmC aiAuthPrim F.K_cap (.pair (.fst (.fst .v1)) (.snd .v1)) .v0)
      (.ret (.pair (.fst .v0)
        (.pair (.pair (.fst (.snd .v0)) (.snd (.fst .v2))) (.snd (.snd .v0)))))))
    (wrap (.bind (roRootBaseShadowArmC aiAuthPrim F.K_cap (.pair (.fst (.fst .v1)) (.snd .v1)) .v0)
      (.ret (.pair (.fst .v0)
        (.pair (.pair (.fst (.snd .v0)) (.snd (.fst .v2))) (.snd (.snd .v0)))))))
    armRev
    (wrap (shcrBaseArmC (S := S) (fun st sk => registerKB st sk)))

/-- Legacy pause-check step used in the pre-stage ShCr send arm. -/
abbrev shcrPauseStep (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp pqxdhOps pqPrimIface [.prod shcrStTy sendQTy] (.opt (.prod (B 1568) pauseTy)) :=
  shcrStep2 fun s x =>
    bindV (tryPauseC S F.K_on opk s x) fun p =>
    .ret (eCaseOpt (v p) .noneE fun d => .someE (.pair (buPqspkB (pdBu (v d))) (v d)))

/-- Parameterized post-stage handle computation, definitionally equal to both
`AuthCoreKArms.shcrKindHandlePostC` and `AuthCoreKArmsH.shcrKindHandlePostC`. -/
@[expose] def shcrKindHandlePostC_gen (S : Setup) (F : AuthKindFuels) (sendFn : ShcrSendFn) :
    Comp pqAtomicOps pqAuthPrimIface
      [.prod (embedTy shcrStTy) roBothAvlTy, (authCodec S).Q]
      (.prod (authCodec S).R (.prod (embedTy shcrStTy) roBothAvlTy)) :=
  shcrDispatchC S F (fun m => m)
    (shcrSyncArmC F.K_cap (fun s x => sendFn true s x) (.pair (.fst .v1) .v0) (.snd .v2))
    (shcrSyncArmC F.K_cap (fun s x => sendFn false s x) (.pair (.fst .v1) .v0) (.snd .v2))
    (.ret (.pair aNoneAtomicE .v1))

/-- Parameterized pre-stage handle computation, definitionally equal to both
`AuthCoreKArms.shcrKindHandlePreC` and `AuthCoreKArmsH.shcrKindHandlePreC`. -/
@[expose] def shcrKindHandlePreC_gen (S : Setup) (F : AuthKindFuels) (sendFn : ShcrSendFn) :
    Comp pqAtomicOps pqAuthPrimIface
      [.prod (embedTy shcrStTy) roBothAvlTy, (authCodec S).Q]
      (.sum (.prod (authCodec S).R (.prod (embedTy shcrStTy) roBothAvlTy))
        (.prod (PB 1568) (.prod (embedTy pauseTy) (.prod (embedTy shcrStTy) roBothAvlTy)))) :=
  let sendPreArm (opk : Bool) :
      Comp pqAtomicOps pqAuthPrimIface
        [authSendQAtomicTy, shcrShadowStTy, (authCodec S).Q]
        (.sum (.prod (authCodec S).R shcrShadowStTy)
          (.prod (PB 1568) (.prod (embedTy pauseTy) shcrShadowStTy))) :=
    .bind (liftAuthPrim1 (shcrPauseStep S F opk) (.pair (.fst .v1) .v0))
      (.caseOpt .v0
        (.bind (shcrSyncArmC F.K_cap (fun s x => sendFn opk s x) (.pair (.fst .v2) .v1) (.snd .v3))
          (.ret (.inl .v0)))
        (.ret (.inr (.pair (.fst .v0) (.pair (.snd .v0) .v3)))))
  shcrDispatchC S F (fun m => Comp.bind m (.ret (.inl .v0)))
    (sendPreArm true) (sendPreArm false) (.ret (.inl (.pair aNoneAtomicE .v1)))

/-- Parameterized two-stage ShCr reduction program. -/
@[expose] def shcrAuth1KeyKindProg_gen (S : Setup) (b : QueryBudget)
    (sendFn : ShcrSendFn) :
    TwoStageCostedReduction pqAtomicOps pqAuthPrimIface (SignalPqxdh.authSpec S) (authCodec S)
      (.prod (PB 1568) (PB 3168)) .unit .bool (PB 1568)
      (.prod (PB 32) (PB 1568)) (PB 1568) :=
  let F := AuthKindFuels.ofBudget S b
  { σ := .prod (embedTy shcrStTy) roBothAvlTy
    π := embedTy pauseTy
    init := shcrKindInitC S b
    handlePre := shcrKindHandlePreC_gen S F sendFn
    chDone := shcrKindChDoneC S F
    resume := shcrKindResumeC S F
    handlePost := shcrKindHandlePostC_gen S F sendFn
    finish := shcrKindFinishC S F }

/-! ## Section 1: Bundled Atomic Lift, Sync, and Wrapper Helpers -/

private abbrev ShcrAtomBounds {Γ : List (Ty pqAtomicSig)} {r : Ty pqAtomicSig}
    (m : Comp pqAtomicOps pqAuthPrimIface Γ r) (B Q Z : ℕ) : Prop :=
  m.cost ≤ B ∧
    m.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q ∧
    m.size ≤ Z

private theorem mapComp_tlAuthPrim_bounds {Γ : List (Ty pqSig)} {r : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ r) {C R Q Z L : ℕ} (hc : HsBranchBounds c C R Q Z L) :
    2 * (mapComp tlAuthPrim c).cost ≤ 3 * C + 78 * R ∧
      (mapComp tlAuthPrim c).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q ∧
      (mapComp tlAuthPrim c).size ≤ 10 * Z + L := by
  have hmC := mapComp_cost_two_mul_le tlAuthPrim c
  have hSmp : sampR64W tlAuthPrim.hsmp = sampR64W rfl := funext sampR64W_tlAuthPrim
  rw [hSmp] at hmC
  have hmQ := mapComp_queries_le tlAuthPrim (fun _ => 1) (fun _ => 0)
    authPrimIfacePrimQueryWeight tlAuthPrim_primW c
  have hmZ := mapComp_size_le tlAuthPrim tlAuthPrim_sizeLe c
  exact ⟨by omega, hmQ.trans hc.2.2.1, by omega⟩

private theorem liftAuthPrim1_bounds {a r : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface [a] r) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (embedTy a)) {C R Q Z L E B Q' Z' : ℕ}
    (hc : HsBranchBounds c C R Q Z L) (he : e.cost ≤ E ∧ e.size ≤ E)
    (hB : 4 + 2 * E + 3 * C + 78 * R ≤ 2 * B) (hQ : Q ≤ Q') (hZ : 2 + E + 10 * Z + L ≤ Z') :
    ShcrAtomBounds (liftAuthPrim1 c e) B Q' Z' := by
  rcases mapComp_tlAuthPrim_bounds c hc with ⟨hmC, hmQ, hmZ⟩
  simp only [ShcrAtomBounds, liftAuthPrim1, Comp.cost, Comp.queries, Comp.size,
    Nat.zero_add, compRename_cost, compRename_queries, compRename_size]
  exact ⟨by omega, hmQ.trans hQ, by omega⟩

private theorem shcrStep2_bounds {a b r : Ty pqSig}
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ a → Var Γ₂ b → Comp pqxdhOps pqPrimIface Δ r)
    {C R Q Z L : ℕ}
    (h : HsBranchBounds (step (Γ₁ := [a, .prod a b]) (Γ₂ := [b, a, .prod a b])
      (Δ := [b, a, .prod a b]) .vz .vz) C R Q Z L) :
    HsBranchBounds (shcrStep2 step) (C + 8) R Q (Z + 8) L := by
  simp only [HsBranchBounds, shcrStep2, letV, _root_.ReductionDsl.Comp.letC,
    Comp.cost, Comp.queries, Comp.size, compLitSize, Expr.cost, Expr.size, exprLitSize,
    Nat.zero_add] at h ⊢
  exact ⟨by omega, h.2.1, h.2.2.1, by omega, h.2.2.2.2⟩

private theorem syncShcrShadowRespC_bounds (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (scsE : Expr pqAtomicOps Γ (.prod authRespAtomicTy (embedTy shcrStTy)))
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy) {E1 E2 : ℕ}
    (h1 : scsE.cost ≤ E1 ∧ scsE.size ≤ E1) (h2 : roBothE.cost ≤ E2 ∧ roBothE.size ≤ E2) :
    ShcrAtomBounds (syncShcrShadowRespC cap scsE roBothE)
      (8500 * bits cap + 1965 + E1 + E2) 0 (3900 + 4 * bits (avlHeightCap cap) + E1 + E2) := by
  let ty0 := Ty.prod (.prod authRespAtomicTy (embedTy shcrStTy)) roBothAvlTy
  have hrC : (baseRoCacheE (.fst (.snd (.fst (.v0 : Expr pqAtomicOps (ty0 :: Γ) _))))).cost ≤ 48 :=
    show (baseRoCacheE (.fst (.snd (.fst (.v0 : Expr pqAtomicOps [ty0] _))))).cost ≤ 48 by decide
  have hrtC : (baseRootRoCacheE (.fst (.snd (.fst (.v0 : Expr pqAtomicOps (ty0 :: Γ) _))))).cost ≤ 48 :=
    show (baseRootRoCacheE (.fst (.snd (.fst (.v0 : Expr pqAtomicOps [ty0] _))))).cost ≤ 48 by decide
  have hrZ : (baseRoCacheE (.fst (.snd (.fst (.v0 : Expr pqAtomicOps (ty0 :: Γ) _))))).size ≤ 60 :=
    show (baseRoCacheE (.fst (.snd (.fst (.v0 : Expr pqAtomicOps [ty0] _))))).size ≤ 60 by decide
  have hrtZ : (baseRootRoCacheE (.fst (.snd (.fst (.v0 : Expr pqAtomicOps (ty0 :: Γ) _))))).size ≤ 60 :=
    show (baseRootRoCacheE (.fst (.snd (.fst (.v0 : Expr pqAtomicOps [ty0] _))))).size ≤ 60 by decide
  have hsC := syncRoBothC_cost_le (I := pqAuthPrimIface) cap
    (baseRoCacheE (.fst (.snd (.fst (.v0 : Expr pqAtomicOps (ty0 :: Γ) _)))))
    (baseRootRoCacheE (.fst (.snd (.fst (.v0 : Expr pqAtomicOps (ty0 :: Γ) _))))) (.snd .v0)
  have hsZ := syncRoBothC_size_le (I := pqAuthPrimIface) cap
    (baseRoCacheE (.fst (.snd (.fst (.v0 : Expr pqAtomicOps (ty0 :: Γ) _)))))
    (baseRootRoCacheE (.fst (.snd (.fst (.v0 : Expr pqAtomicOps (ty0 :: Γ) _))))) (.snd .v0)
  unfold syncShcrShadowRespC
  simp only [Expr.v0] at hrC hrtC hrZ hrtZ
  simp only [ShcrAtomBounds, Comp.cost, Comp.queries, Comp.size, Expr.cost, Expr.size,
    Expr.v0, Expr.v1, syncRoBothC_queries_zero, Nat.add_zero] at hsC hsZ ⊢
  exact ⟨by omega, le_rfl, by omega⟩

private theorem shcrSyncArmC_bounds (cap : ℕ) {a : Ty pqSig}
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ shcrStTy → Var Γ₂ a → Comp pqxdhOps pqPrimIface Δ SCS)
    {Γ : List (Ty pqAtomicSig)}
    (argE : Expr pqAtomicOps Γ (.prod (embedTy shcrStTy) (embedTy a)))
    (roBothE : Expr pqAtomicOps (.prod authRespAtomicTy (embedTy shcrStTy) :: Γ) roBothAvlTy)
    {C R Q Z L E1 E2 B Q' Z' : ℕ}
    (h : HsBranchBounds (step (Γ₁ := [shcrStTy, .prod shcrStTy a])
      (Γ₂ := [a, shcrStTy, .prod shcrStTy a]) (Δ := [a, shcrStTy, .prod shcrStTy a]) .vz .vz)
      C R Q Z L)
    (hArg : argE.cost ≤ E1 ∧ argE.size ≤ E1) (hRo : roBothE.cost ≤ E2 ∧ roBothE.size ≤ E2)
    (hB : 28 + 2 * E1 + 3 * C + 78 * R + 2 * (8500 * bits cap + 1967 + E2) ≤ 2 * B)
    (hQ : Q ≤ Q')
    (hZ : 3984 + E1 + E2 + 10 * Z + L + 4 * bits (avlHeightCap cap) ≤ Z') :
    ShcrAtomBounds (shcrSyncArmC cap step argE roBothE) B Q' Z' := by
  have hL := liftAuthPrim1_bounds _ argE (shcrStep2_bounds step h) hArg
    (B := (29 + 2 * E1 + 3 * C + 78 * R) / 2) (Q' := Q) (Z' := 82 + E1 + 10 * Z + L)
    (by omega) le_rfl (by omega)
  have hS := syncShcrShadowRespC_bounds cap
    (.v0 : Expr pqAtomicOps (.prod authRespAtomicTy (embedTy shcrStTy) :: Γ) _) roBothE
    (E1 := 1) (by simp [Expr.cost, Expr.size, Expr.v0]) hRo
  simp only [ShcrAtomBounds, Comp.cost, Comp.queries, Comp.size] at hL hS ⊢
  exact ⟨by omega, by omega, by omega⟩

private theorem shcrBaseArmC_bounds (S : Setup) {arg : Ty pqSig}
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authStateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RS)
    {Γ : List (Ty pqAtomicSig)} {C R Q Z L B Z' : ℕ}
    (h : HsBranchBounds (step (Γ₁ := [authStateTy, .prod authStateTy arg])
      (Γ₂ := [arg, authStateTy, .prod authStateTy arg])
      (Δ := [arg, authStateTy, .prod authStateTy arg]) .vz .vz) C R Q Z L)
    (hB : 72 + 3 * C + 78 * R ≤ 2 * B) (hZ : 120 + 10 * Z + L ≤ Z') :
    ShcrAtomBounds (shcrBaseArmC S step (Γ := Γ)) B Q Z' := by
  have hL := liftAuthPrim1_bounds _
    (.pair (.fst (.fst .v1)) .v0 : Expr pqAtomicOps (embedTy arg :: shcrShadowStTy :: Γ) _)
    (shcrStep2_bounds step h) (E := 5) (by simp [Expr.cost, Expr.size, Expr.v0, Expr.v1])
    (B := (39 + 3 * C + 78 * R) / 2) (Q' := Q) (Z' := 87 + 10 * Z + L)
    (by omega) le_rfl (by omega)
  dsimp only [shcrStep2] at hL
  unfold shcrBaseArmC
  simp only [ShcrAtomBounds, Comp.cost, Comp.queries, Comp.size, Expr.cost, Expr.size,
    Expr.v0, Expr.v1, Expr.v2] at hL ⊢
  exact ⟨by omega, by omega, by omega⟩

private theorem shcrRoArms_bounds (S : Setup) (F : AuthKindFuels) :
    ShcrAtomBounds
      (Comp.bind (roBaseShadowArmC aiAuthPrim F.K_cap (.pair (.fst (.fst .v1)) (.snd .v1)) .v0)
        (.ret (.pair (.fst .v0)
          (.pair (.pair (.fst (.snd .v0)) (.snd (.fst .v2))) (.snd (.snd .v0))))) :
        Comp pqAtomicOps pqAuthPrimIface [PB 192, shcrShadowStTy, (authCodec S).Q]
          (.prod (authCodec S).R shcrShadowStTy))
      (4420 * bits F.K_cap + 1540) 0 (2230 + 2 * bits (avlHeightCap F.K_cap)) ∧
    ShcrAtomBounds
      (Comp.bind (roRootBaseShadowArmC aiAuthPrim F.K_cap (.pair (.fst (.fst .v1)) (.snd .v1)) .v0)
        (.ret (.pair (.fst .v0)
          (.pair (.pair (.fst (.snd .v0)) (.snd (.fst .v2))) (.snd (.snd .v0))))) :
        Comp pqAtomicOps pqAuthPrimIface [.prod (PB 32) (PB 32), shcrShadowStTy, (authCodec S).Q]
          (.prod (authCodec S).R shcrShadowStTy))
      (4420 * bits F.K_cap + 1540) 0 (2280 + 2 * bits (avlHeightCap F.K_cap)) := by
  constructor
  · have hC := roBaseShadowArmC_cost_le aiAuthPrim F.K_cap
      (.pair (.fst (.fst .v1)) (.snd .v1) : Expr pqAtomicOps [PB 192, shcrShadowStTy, (authCodec S).Q] _) .v0
    have hQ := roBaseShadowArmC_queries_zero aiAuthPrim authPrimIfacePrimQueryWeight F.K_cap
      (.pair (.fst (.fst .v1)) (.snd .v1) : Expr pqAtomicOps [PB 192, shcrShadowStTy, (authCodec S).Q] _) .v0
    have hZ := roBaseShadowArmC_size_le aiAuthPrim F.K_cap
      (.pair (.fst (.fst .v1)) (.snd .v1) : Expr pqAtomicOps [PB 192, shcrShadowStTy, (authCodec S).Q] _) .v0
    simp only [ShcrAtomBounds, Comp.cost, Comp.queries, Comp.size, Expr.cost, Expr.size,
      Expr.v0, Expr.v1, Expr.v2, Nat.add_zero] at hC hZ ⊢
    exact ⟨by omega, hQ.le, by omega⟩
  · have hC := roRootBaseShadowArmC_cost_le aiAuthPrim F.K_cap
      (.pair (.fst (.fst .v1)) (.snd .v1) :
        Expr pqAtomicOps [.prod (PB 32) (PB 32), shcrShadowStTy, (authCodec S).Q] _) .v0
    have hQ := roRootBaseShadowArmC_queries_zero aiAuthPrim authPrimIfacePrimQueryWeight F.K_cap
      (.pair (.fst (.fst .v1)) (.snd .v1) :
        Expr pqAtomicOps [.prod (PB 32) (PB 32), shcrShadowStTy, (authCodec S).Q] _) .v0
    have hZ := roRootBaseShadowArmC_size_le aiAuthPrim F.K_cap
      (.pair (.fst (.fst .v1)) (.snd .v1) :
        Expr pqAtomicOps [.prod (PB 32) (PB 32), shcrShadowStTy, (authCodec S).Q] _) .v0
    simp only [ShcrAtomBounds, Comp.cost, Comp.queries, Comp.size, Expr.cost, Expr.size,
      Expr.v0, Expr.v1, Expr.v2, Nat.add_zero] at hC hZ ⊢
    exact ⟨by omega, hQ.le, by omega⟩

/-! ## Section 2: Stage-Level Bounds (`init`, `chDone`, `resume`, `finish`) -/

private theorem dropShadow1_bounds {a : Ty pqSig} {Γ : List (Ty pqSig)} {r : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface (a :: Γ) r) {C R Q Z L B Q' Z' : ℕ}
    (hc : HsBranchBounds c C R Q Z L)
    (hB : 8 + 3 * C + 78 * R ≤ 2 * B) (hQ : Q ≤ Q') (hZ : 4 + 10 * Z + L ≤ Z') :
    ShcrAtomBounds
      (.bind (.ret (.fst .v0))
        (AtomicLift.compRename AuthCoreKArms.dropShadow1 (mapComp tlAuthPrim c)) :
        Comp pqAtomicOps pqAuthPrimIface
          (.prod (embedTy a) roBothAvlTy :: AtomicLift.embedCtx Γ) (embedTy r))
      B Q' Z' := by
  rcases mapComp_tlAuthPrim_bounds c hc with ⟨hmC, hmQ, hmZ⟩
  simp only [ShcrAtomBounds, Comp.cost, Comp.queries, Comp.size, Expr.cost, Expr.size,
    Expr.v0, Nat.zero_add, compRename_cost, compRename_queries, compRename_size]
  exact ⟨by omega, hmQ.trans hQ, by omega⟩

private theorem shcrKindInitC_bounds (S : Setup) (b : QueryBudget) :
    ShcrAtomBounds (shcrKindInitC S b)
      (1200 + 8 * Nat.log 2 S.N_dh + 8 * Nat.log 2 S.N_sess_tot) 0 3000 := by
  have hLeaf : HsBranchBounds (shcrInit1KeyC S b.q_total)
      (200 + 4 * Nat.log 2 S.N_dh + 4 * Nat.log 2 S.N_sess_tot) 0 0 200 20 :=
    ⟨shcrInit1KeyC_cost_le_tight S b.q_total,
     (PqAstSpecs.comp_queries_eq_astW (fun _ => 0) (sampR64W rfl) (shcrInit1KeyC S b.q_total)).le.trans
       (by auto_ast),
     (PqAstSpecs.comp_queries_eq_astW primIfacePrimQueryWeight
       _root_.SignalPqxdh.LegacyCosted.samplerZeroQueryWeight (shcrInit1KeyC S b.q_total)).le.trans
       (by auto_ast),
     (PqAstSpecs.comp_size_eq_astM (shcrInit1KeyC S b.q_total)).le.trans (by auto_ast),
     (PqAstSpecs.comp_lit_le_astM (shcrInit1KeyC S b.q_total)).trans (by auto_ast)⟩
  rcases mapComp_tlAuthPrim_bounds (shcrInit1KeyC S b.q_total) hLeaf with ⟨hmC, hmQ, hmZ⟩
  have heC := emptyRoBothAvlE_cost_le
    (Γ := [.prod .unit (embedTy shcrStTy), .prod (PB 1568) (PB 3168)])
  have heZ := emptyRoBothAvlE_size_le
    (Γ := [.prod .unit (embedTy shcrStTy), .prod (PB 1568) (PB 3168)])
  simp only [ShcrAtomBounds, shcrKindInitC,
    Comp.cost, Comp.queries, Comp.size, Expr.cost, Expr.size, Expr.v0, Nat.add_zero]
  exact ⟨by omega, hmQ, by omega⟩

private theorem shcrKindChDoneC_bounds (S : Setup) (F : AuthKindFuels) :
    ShcrAtomBounds (shcrKindChDoneC S F) 100 0 500 :=
  dropShadow1_bounds (a := shcrStTy) (Γ := [.bool]) (r := B 1568)
    (shcrReductionAuthProg S F.K_on F.K_on).chDone
    (hsBranchBounds_of_ast _ (C := 20) (R := 0) (Q := 0) (Z := 20) (L := 20)
      (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast))
    (by omega) le_rfl (by omega)

private theorem shcrKindFinishC_bounds (S : Setup) (F : AuthKindFuels) :
    ShcrAtomBounds (shcrKindFinishC S F) (200 + 18000 * F.K_on) F.K_on (4500 + 20 * bits F.K_on) :=
  dropShadow1_bounds (a := shcrStTy) (Γ := [.bool, .prod (B 32) (B 1568)]) (r := B 1568)
    (shcrReductionAuthProg S F.K_on F.K_on).finish
    (hsBranchBounds_of_ast _
      (C := 100 + 12000 * F.K_on) (R := 0) (Q := F.K_on) (Z := 400 + 2 * bits F.K_on) (L := 20)
      (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast))
    (by omega) le_rfl (by omega)

private theorem shcrKindResumeC_bounds (S : Setup) (F : AuthKindFuels) :
    ShcrAtomBounds (shcrKindResumeC S F)
      (112500 + 6000 * F.K_on1 + 797 * F.K_ro + (8500 * bits F.K_cap + 2100)) 20
      (68000 + 200 * bits F.K_on1 + 100 * bits F.K_ro + 4 * bits (avlHeightCap F.K_cap)) := by
  let Δres := [.prod (B 32) (B 1568), pauseTy, shcrStTy,
    .prod shcrStTy (.prod pauseTy (.prod (B 32) (B 1568)))]
  have hR : HsBranchBounds
      (AuthCoreKArms.shcrResumeKC F.K_on1 F.K_ro (.vz : Var Δres _)
        (.vz : Var [pauseTy, shcrStTy, .prod shcrStTy (.prod pauseTy (.prod (B 32) (B 1568)))] _)
        (.vz : Var [shcrStTy, .prod shcrStTy (.prod pauseTy (.prod (B 32) (B 1568)))] _) (Δ := Δres))
      (75000 + 3970 * F.K_on1 + 531 * F.K_ro) 2 14
      (6000 + 20 * bits F.K_on1 + 10 * bits F.K_ro) 3000 :=
    ⟨shcrResumeKC_cost_le F.K_on1 F.K_ro _ _ _, shcrResumeKC_r64_le F.K_on1 F.K_ro _ _ _,
     shcrResumeKC_queries_prim_le F.K_on1 F.K_ro _ _ _, shcrResumeKC_size_le F.K_on1 F.K_ro _ _ _,
     shcrResumeKC_litSize_le F.K_on1 F.K_ro _ _ _⟩
  have hStep : HsBranchBounds
      (letV (Γ := [.prod shcrStTy (.prod pauseTy (.prod (B 32) (B 1568)))]) (.fst (.var .zero)) fun s =>
       letV (.fst (.snd (.var (.succ .zero)))) fun d =>
       letV (.snd (.snd (.var (.succ (.succ .zero))))) fun sc =>
       AuthCoreKArms.shcrResumeKC F.K_on1 F.K_ro sc d s)
      (75014 + 3970 * F.K_on1 + 531 * F.K_ro) 2 14
      (6014 + 20 * bits F.K_on1 + 10 * bits F.K_ro) 3000 := by
    simp only [HsBranchBounds, letV, _root_.ReductionDsl.Comp.letC, Comp.cost, Comp.queries,
      Comp.size, compLitSize, Expr.cost, Expr.size, exprLitSize, Nat.zero_add] at hR ⊢
    exact ⟨by omega, hR.2.1, hR.2.2.1, by omega, hR.2.2.2.2⟩
  rcases liftAuthPrim1_bounds _
      (.pair (.fst .v0) (.pair .v1 .v2) :
        Expr pqAtomicOps [shcrShadowStTy, embedTy pauseTy, .prod (PB 32) (PB 1568)] _)
      hStep (E := 6) (by simp [Expr.cost, Expr.size, Expr.v0, Expr.v1, Expr.v2])
      (B := 112610 + 5955 * F.K_on1 + 797 * F.K_ro) (Q' := 20)
      (Z' := 63200 + 200 * bits F.K_on1 + 100 * bits F.K_ro)
      (by omega) (by omega) (by omega) with ⟨hLC, hLQ, hLZ⟩
  rcases syncShcrShadowRespC_bounds F.K_cap
      (.v0 : Expr pqAtomicOps [.prod authRespAtomicTy (embedTy shcrStTy),
        shcrShadowStTy, embedTy pauseTy, .prod (PB 32) (PB 1568)] _)
      (.snd .v1) (E1 := 1) (E2 := 2)
      (by simp [Expr.cost, Expr.size, Expr.v0]) (by simp [Expr.cost, Expr.size, Expr.v1])
    with ⟨hSC, hSQ, hSZ⟩
  unfold shcrKindResumeC
  simp only [ShcrAtomBounds, Comp.cost, Comp.queries, Comp.size]
  exact ⟨(Nat.add_le_add_right (Nat.add_le_add hLC hSC) 1).trans (by omega),
    (Nat.add_le_add hLQ hSQ).trans (by omega),
    (Nat.add_le_add_right (Nat.add_le_add hLZ hSZ) 1).trans (by omega)⟩

theorem shcrKindInitC_cost_le (S : Setup) (b : QueryBudget) :
    (shcrKindInitC S b).cost ≤
      1200 + 8 * Nat.log 2 S.N_dh + 8 * Nat.log 2 S.N_sess_tot :=
  (shcrKindInitC_bounds S b).1

theorem shcrKindChDoneC_cost_le (S : Setup) (F : AuthKindFuels) :
    (shcrKindChDoneC S F).cost ≤ 100 :=
  (shcrKindChDoneC_bounds S F).1

theorem shcrKindResumeC_cost_le (S : Setup) (F : AuthKindFuels) :
    (shcrKindResumeC S F).cost ≤
      112500 + 6000 * F.K_on1 + 797 * F.K_ro + (8500 * bits F.K_cap + 2100) :=
  (shcrKindResumeC_bounds S F).1

theorem shcrKindFinishC_cost_le (S : Setup) (F : AuthKindFuels) :
    (shcrKindFinishC S F).cost ≤ 200 + 18000 * F.K_on :=
  (shcrKindFinishC_bounds S F).1

theorem shcrKindInitC_queries_prim_le (S : Setup) (b : QueryBudget) :
    (shcrKindInitC S b).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight = 0 :=
  Nat.eq_zero_of_le_zero (shcrKindInitC_bounds S b).2.1

theorem shcrKindResumeC_queries_prim_le (S : Setup) (F : AuthKindFuels) :
    (shcrKindResumeC S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ 20 :=
  (shcrKindResumeC_bounds S F).2.1

theorem shcrKindChDoneC_queries_prim_le (S : Setup) (F : AuthKindFuels) :
    (shcrKindChDoneC S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight = 0 :=
  Nat.eq_zero_of_le_zero (shcrKindChDoneC_bounds S F).2.1

theorem shcrKindFinishC_queries_prim_le (S : Setup) (F : AuthKindFuels) :
    (shcrKindFinishC S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      F.K_on :=
  (shcrKindFinishC_bounds S F).2.1

/-! ## Section 3: Unified Pre/Post 12-Arm Dispatch & Send Arm Bounds -/

private theorem shcrDispatch_kind1_le {out : Ty pqAtomicSig} (S : Setup) (F : AuthKindFuels)
    (wrap : ∀ {a : Ty pqAtomicSig},
      Comp pqAtomicOps pqAuthPrimIface [a, shcrShadowStTy, (authCodec S).Q]
        (.prod (authCodec S).R shcrShadowStTy) →
      Comp pqAtomicOps pqAuthPrimIface [a, shcrShadowStTy, (authCodec S).Q] out)
    (hwrap : ∀ {a : Ty pqAtomicSig}
      (m : Comp pqAtomicOps pqAuthPrimIface [a, shcrShadowStTy, (authCodec S).Q]
        (.prod (authCodec S).R shcrShadowStTy)),
      (wrap m).cost ≤ m.cost + 4)
    (armSO armSN : Comp pqAtomicOps pqAuthPrimIface
      [authSendQAtomicTy, shcrShadowStTy, (authCodec S).Q] out)
    (armRev : Comp pqAtomicOps pqAuthPrimIface [.unit, shcrShadowStTy, (authCodec S).Q] out)
    (s : shcrShadowStTy.denote) (q : AuthQuery S) (hk : authQueryKind q = 1) :
    (shcrDispatchC S F wrap armSO armSN armRev).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      4420 * bits F.K_cap + 1650 := by
  have hRo := shcrRoArms_bounds S F
  exact (dispatchAuthQ_v1_costAt_kind1_le _ _ _ _ _ _ _ _ _ _ _ _ s q .nil
    (B₁ := 4420 * bits F.K_cap + 1630) hk
    ((hwrap _).trans (by omega)) ((hwrap _).trans (by omega))).trans (by omega)

theorem shcrKindHandlePreC_gen_costAt_kind1_le (S : Setup) (F : AuthKindFuels) (sendFn : ShcrSendFn)
    (s : (Ty.prod (embedTy shcrStTy) roBothAvlTy).denote) (q : AuthQuery S) (hk : authQueryKind q = 1) :
    (shcrKindHandlePreC_gen S F sendFn).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      4420 * bits F.K_cap + 1650 :=
  shcrDispatch_kind1_le S F (fun m => Comp.bind m (.ret (.inl .v0)))
    (fun m => by
      simp only [Comp.cost, Expr.cost, Expr.v0]
      omega)
    _ _ _ s q hk

theorem shcrKindHandlePostC_gen_costAt_kind1_le (S : Setup) (F : AuthKindFuels) (sendFn : ShcrSendFn)
    (s : (Ty.prod (embedTy shcrStTy) roBothAvlTy).denote) (q : AuthQuery S) (hk : authQueryKind q = 1) :
    (shcrKindHandlePostC_gen S F sendFn).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      4420 * bits F.K_cap + 1650 :=
  shcrDispatch_kind1_le S F (fun m => m) (fun m => Nat.le_add_right m.cost 4) _ _ _ s q hk

private theorem shcrDispatch_bounds {out : Ty pqAtomicSig} (S : Setup) (F : AuthKindFuels)
    (wrap : ∀ {a : Ty pqAtomicSig},
      Comp pqAtomicOps pqAuthPrimIface [a, shcrShadowStTy, (authCodec S).Q]
        (.prod (authCodec S).R shcrShadowStTy) →
      Comp pqAtomicOps pqAuthPrimIface [a, shcrShadowStTy, (authCodec S).Q] out)
    {W : ℕ} (hW : W ≤ 4)
    (hwrap : ∀ {a : Ty pqAtomicSig}
      {m : Comp pqAtomicOps pqAuthPrimIface [a, shcrShadowStTy, (authCodec S).Q]
        (.prod (authCodec S).R shcrShadowStTy)}
      {B Q Z : ℕ},
      ShcrAtomBounds m B Q Z → ShcrAtomBounds (wrap m) (B + W) Q (Z + W))
    {armSO armSN : Comp pqAtomicOps pqAuthPrimIface
      [authSendQAtomicTy, shcrShadowStTy, (authCodec S).Q] out}
    {armRev : Comp pqAtomicOps pqAuthPrimIface [.unit, shcrShadowStTy, (authCodec S).Q] out}
    {B0 B ZSO ZSN ZRev Z' : ℕ}
    (hB0 : 121200 + W ≤ B0) (hB : B0 + 22 ≤ B)
    (hSO : ShcrAtomBounds armSO
      (B0 + 6000 * F.K_on + 3200 * min F.K_on S.N_dh + 797 * F.K_ro + (8500 * bits F.K_cap + 2080))
      (40 + 30 * S.N_dh) ZSO)
    (hSN : ShcrAtomBounds armSN
      (B0 + 6000 * F.K_on + 3200 * min F.K_on S.N_dh + 797 * F.K_ro + (8500 * bits F.K_cap + 2080))
      (40 + 30 * S.N_dh) ZSN)
    (hRev : ShcrAtomBounds armRev 30 0 ZRev)
    (hZ : ZSO + ZSN + ZRev + 237150 + 610 * bits F.K_on + 200 * bits F.K_ro +
      12 * bits (avlHeightCap F.K_cap) ≤ Z') :
    ShcrAtomBounds (shcrDispatchC S F wrap armSO armSN armRev)
      (B + 6000 * F.K_on + 3200 * min F.K_on S.N_dh + 797 * F.K_ro + (8500 * bits F.K_cap + 2080))
      (40 + 30 * S.N_dh) Z' := by
  have h1 := hwrap (shcrBaseArmC_bounds S (fun st u => initPrin1KeyKB F st u) (Γ := [(authCodec S).Q])
    (hsBranchBounds_of_ast _ (C := 419 + 5 * F.K_on) (R := 0) (Q := 2) (Z := 400 + 2 * bits F.K_on)
      (L := 20) (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast))
    (B := 665 + 8 * F.K_on) (Z' := 4140 + 20 * bits F.K_on) (by omega) (by omega))
  have h2 := hwrap (shcrBaseArmC_bounds S (fun st u => corruptKB F st u) (Γ := [(authCodec S).Q])
    (hsBranchBounds_of_ast _ (C := 212 + 38 * F.K_on) (R := 0) (Q := 0) (Z := 400 + 2 * bits F.K_on)
      (L := 20) (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast))
    (B := 354 + 57 * F.K_on) (Z' := 4140 + 20 * bits F.K_on) (by omega) (by omega))
  have h3 : ShcrAtomBounds
      (wrap (.bind (liftAuthPrim1 (shcrStep2 (fun s x => shcrGenSpkB S F.K_on s x)) (.pair (.fst .v1) .v0))
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v2))))))
      (38000 + 150 * F.K_on + W) 4 (22000 + 110 * bits F.K_on + W) := by
    have hL := liftAuthPrim1_bounds _
      (.pair (.fst .v1) .v0 : Expr pqAtomicOps [.prod .nat .nat, shcrShadowStTy, (authCodec S).Q] _)
      (shcrStep2_bounds (fun s x => shcrGenSpkB S F.K_on s x)
        (hsBranchBounds_of_ast _ (C := 25000 + 100 * F.K_on) (R := 3) (Q := 4)
          (Z := 2000 + 10 * bits F.K_on) (L := 400 + 10 * bits F.K_on)
          (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast)))
      (E := 4) (by simp [Expr.cost, Expr.size, Expr.v0, Expr.v1])
      (B := 37980 + 150 * F.K_on) (Q' := 4) (Z' := 21980 + 110 * bits F.K_on)
      (by omega) le_rfl (by omega)
    refine hwrap ?_
    simp only [ShcrAtomBounds, Comp.cost, Comp.queries, Comp.size, Expr.cost, Expr.size,
      Expr.v0, Expr.v2, Nat.add_zero] at hL ⊢
    exact ⟨by omega, hL.2.1, by omega⟩
  have h4 := hwrap (shcrBaseArmC_bounds S (fun st x => genOpkKB F st x) (Γ := [(authCodec S).Q])
    (hsBranchBounds_of_ast _ (C := 314 + 25 * F.K_on) (R := 0) (Q := 1) (Z := 400 + 2 * bits F.K_on)
      (L := 20) (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast))
    (B := 507 + 38 * F.K_on) (Z' := 4140 + 20 * bits F.K_on) (by omega) (by omega))
  have h12 := hwrap (shcrBaseArmC_bounds S (fun st sk => registerKB st sk) (Γ := [(authCodec S).Q])
    (hsBranchBounds_of_ast _ (C := 352) (R := 0) (Q := 2) (Z := 400) (L := 20)
      (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast))
    (B := 564) (Z' := 4140) (by omega) (by omega))
  have hRecv : ∀ opk : Bool, ShcrAtomBounds
      (wrap (shcrSyncArmC F.K_cap (fun s x => AuthCoreKArms.shcrAcceptKB S F.K_on F.K_ro opk s x)
        (.pair (.fst .v1) .v0) (.snd .v2)))
      (121200 + 555 * F.K_on + 618 * min F.K_on S.N_dh + 797 * F.K_ro +
        (8500 * bits F.K_cap + 1975) + W)
      (40 + 30 * S.N_dh)
      (97000 + 200 * bits F.K_on + 100 * bits F.K_ro + 4 * bits (avlHeightCap F.K_cap) + W) := by
    intro opk
    have hMin := Nat.min_le_right F.K_on S.N_dh
    exact hwrap (shcrSyncArmC_bounds F.K_cap
      (fun s x => AuthCoreKArms.shcrAcceptKB S F.K_on F.K_ro opk s x)
      (.pair (.fst .v1) .v0) (.snd .v2)
      ⟨shcrAcceptKB_cost_le S F.K_on F.K_ro opk _ _, shcrAcceptKB_r64_le S F.K_on F.K_ro opk _ _,
       shcrAcceptKB_queries_prim_le S F.K_on F.K_ro opk _ _, shcrAcceptKB_size_le S F.K_on F.K_ro opk _ _,
       shcrAcceptKB_litSize_le S F.K_on F.K_ro opk _ _⟩
      (E1 := 4) (E2 := 2) (by simp [Expr.cost, Expr.size, Expr.v0, Expr.v1])
      (by simp [Expr.cost, Expr.size, Expr.v2])
      (by omega) (by omega) (by omega))
  have hR7 := hRecv true
  have hR8 := hRecv false
  have hRo := shcrRoArms_bounds S F
  have h9 := hwrap hRo.1
  have h10 := hwrap hRo.2
  refine ⟨?_, ?_, ?_⟩
  · refine (dispatchAuthQ_cost_le (Γ := [shcrShadowStTy, (authCodec S).Q])
      _ _ _ _ _ _ _ _ _ _ _ _ _
      (B := B0 + 6000 * F.K_on + 3200 * min F.K_on S.N_dh + 797 * F.K_ro + (8500 * bits F.K_cap + 2080))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).trans ?_
    · exact h1.1.trans (by omega)
    · exact h2.1.trans (by omega)
    · exact h3.1.trans (by omega)
    · exact h4.1.trans (by omega)
    · exact hSO.1
    · exact hSN.1
    · exact hR7.1.trans (by linarith [Nat.zero_le F.K_on, Nat.zero_le (min F.K_on S.N_dh)])
    · exact hR8.1.trans (by linarith [Nat.zero_le F.K_on, Nat.zero_le (min F.K_on S.N_dh)])
    · exact h9.1.trans (by omega)
    · exact h10.1.trans (by omega)
    · exact hRev.1.trans (by omega)
    · exact h12.1.trans (by omega)
    · simp only [Expr.cost]
      clear * - hB
      generalize min F.K_on S.N_dh = m
      omega
  · refine dispatchAuthQ_queries_le (I := pqAuthPrimIface) (Γ := [shcrShadowStTy, (authCodec S).Q])
      _ _ _ _ _ _ _ _ _ _ _ _ _ authPrimIfacePrimQueryWeight samplerZeroQueryWeight
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact h1.2.1.trans (by omega)
    · exact h2.2.1.trans (by omega)
    · exact h3.2.1.trans (by omega)
    · exact h4.2.1.trans (by omega)
    · exact hSO.2.1
    · exact hSN.2.1
    · exact hR7.2.1
    · exact hR8.2.1
    · exact h9.2.1.trans (by omega)
    · exact h10.2.1.trans (by omega)
    · exact hRev.2.1.trans (by omega)
    · exact h12.2.1.trans (by omega)
  · refine (dispatchAuthQ_size_le (Γ := [shcrShadowStTy, (authCodec S).Q])
      _ _ _ _ _ _ _ _ _ _ _ _ _).trans ?_
    have hq : (Expr.var (.succ .zero) : Expr pqAtomicOps [shcrShadowStTy, (authCodec S).Q] _).size = 1 := rfl
    exact (Nat.add_le_add_right
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
          (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
            hq.le h1.2.2) h2.2.2) h3.2.2) h4.2.2)
          hSO.2.2) hSN.2.2) hR7.2.2) hR8.2.2)
        h9.2.2) h10.2.2) hRev.2.2) h12.2.2) 21).trans (by omega)

private theorem shcrSendArm_bounds (S : Setup) (F : AuthKindFuels) {sendFn : ShcrSendFn}
    (H : ShcrSendHooks S F sendFn) (opk : Bool) {Γ : List (Ty pqAtomicSig)}
    (argE : Expr pqAtomicOps Γ (.prod (embedTy shcrStTy) authSendQAtomicTy))
    (roBothE : Expr pqAtomicOps (.prod authRespAtomicTy (embedTy shcrStTy) :: Γ) roBothAvlTy)
    (hArg : argE.cost ≤ 5 ∧ argE.size ≤ 5) (hRo : roBothE.cost ≤ 5 ∧ roBothE.size ≤ 5)
    {Bsnd : ℕ} (hBsnd : 3 * H.costBase + 202 ≤ 2 * Bsnd) :
    ShcrAtomBounds (shcrSyncArmC F.K_cap (fun s x => sendFn opk s x) argE roBothE)
      (Bsnd + 5355 * F.K_on + 1545 * min F.K_on S.N_dh + 797 * F.K_ro +
        (8500 * bits F.K_cap + 1975))
      (H.queryBase + 10 * min F.K_on S.N_dh)
      (97000 + 200 * bits F.K_on + 100 * bits F.K_ro + 4 * bits (avlHeightCap F.K_cap)) :=
  shcrSyncArmC_bounds F.K_cap (fun s x => sendFn opk s x) argE roBothE
    ⟨H.cost_le opk _ _, H.r64_le opk _ _, H.queries_prim_le opk _ _,
     H.size_le opk _ _, H.litSize_le opk _ _⟩
    (E1 := 5) (E2 := 5) hArg hRo (by omega) le_rfl (by omega)

private theorem shcrKindHandlePostC_gen_bounds (S : Setup) (F : AuthKindFuels) {sendFn : ShcrSendFn}
    (H : ShcrSendHooks S F sendFn) {B Bsnd : ℕ}
    (hBsnd : 3 * H.costBase + 202 ≤ 2 * Bsnd) (hB : Bsnd + 22 ≤ B) (hB12 : 121222 ≤ B) :
    ShcrAtomBounds (shcrKindHandlePostC_gen S F sendFn)
      (B + 6000 * F.K_on + 3200 * min F.K_on S.N_dh + 797 * F.K_ro + (8500 * bits F.K_cap + 2080))
      (40 + 30 * S.N_dh)
      (450000 + 1020 * bits F.K_on + 400 * bits F.K_ro + 20 * bits (avlHeightCap F.K_cap)) := by
  have hMin := Nat.min_le_right F.K_on S.N_dh
  have hQb := H.hQueryBase
  have hSnd : ∀ opk : Bool, ShcrAtomBounds
      (shcrSyncArmC F.K_cap (fun s x => sendFn opk s x) (.pair (.fst .v1) .v0) (.snd .v2) :
        Comp pqAtomicOps pqAuthPrimIface [authSendQAtomicTy, shcrShadowStTy, (authCodec S).Q]
          (.prod (authCodec S).R shcrShadowStTy))
      ((B - 22) + 6000 * F.K_on + 3200 * min F.K_on S.N_dh + 797 * F.K_ro + (8500 * bits F.K_cap + 2080))
      (40 + 30 * S.N_dh)
      (97000 + 200 * bits F.K_on + 100 * bits F.K_ro + 4 * bits (avlHeightCap F.K_cap)) := by
    intro opk
    have h := shcrSendArm_bounds S F H opk
      (.pair (.fst .v1) .v0 : Expr pqAtomicOps [authSendQAtomicTy, shcrShadowStTy, (authCodec S).Q] _)
      (.snd .v2) (by simp [Expr.cost, Expr.size, Expr.v0, Expr.v1])
      (by simp [Expr.cost, Expr.size, Expr.v2]) hBsnd
    refine ⟨h.1.trans ?_, h.2.1.trans (by omega), h.2.2⟩
    have hBs : Bsnd ≤ B - 22 := by omega
    linarith [Nat.zero_le F.K_on, Nat.zero_le (min F.K_on S.N_dh)]
  have hRev : ShcrAtomBounds
      (.ret (.pair aNoneAtomicE .v1) : Comp pqAtomicOps pqAuthPrimIface
        [.unit, shcrShadowStTy, (authCodec S).Q] (.prod (authCodec S).R shcrShadowStTy)) 30 0 35 := by
    have hC := aNoneAtomicE_cost_le (Γ := [])
    have hZ := aNoneAtomicE_size_le (Γ := [])
    refine ⟨?_, by simp [Comp.queries], ?_⟩
    · simp only [Comp.cost, Expr.cost, Expr.v1]
      change (aNoneAtomicE (Γ := [])).cost + 1 + 1 + 1 ≤ 30
      omega
    · simp only [Comp.size, Expr.size, Expr.v1]
      change (aNoneAtomicE (Γ := [])).size + 1 + 1 + 1 ≤ 35
      omega
  dsimp only [shcrKindHandlePostC_gen]
  exact shcrDispatch_bounds S F (fun m => m) (W := 0) (by omega) (fun h => h) (B0 := B - 22)
    (by omega) (by omega) (hSnd true) (hSnd false) hRev (by omega)

private theorem shcrKindHandlePreC_gen_bounds (S : Setup) (F : AuthKindFuels) {sendFn : ShcrSendFn}
    (H : ShcrSendHooks S F sendFn) {Btot Bsnd : ℕ}
    (hBsnd : 3 * H.costBase + 202 ≤ 2 * Bsnd) (hBsndMin : 95000 ≤ Bsnd) (hB : Bsnd + 26300 ≤ Btot) :
    ShcrAtomBounds (shcrKindHandlePreC_gen S F sendFn)
      (Btot + 6000 * F.K_on + 3200 * min F.K_on S.N_dh + 797 * F.K_ro + (8500 * bits F.K_cap + 2080))
      (40 + 30 * S.N_dh)
      (500000 + 1270 * bits F.K_on + 300 * bits (min F.K_on S.N_dh) +
        400 * bits F.K_ro + 20 * bits (avlHeightCap F.K_cap)) := by
  have hMin := Nat.min_le_right F.K_on S.N_dh
  have hQb := H.hQueryBase
  have hSndPre : ∀ opk : Bool, ShcrAtomBounds
      (.bind (liftAuthPrim1 (shcrPauseStep S F opk) (.pair (.fst .v1) .v0))
        (.caseOpt .v0
          (.bind (shcrSyncArmC F.K_cap (fun s x => sendFn opk s x) (.pair (.fst .v2) .v1) (.snd .v3))
            (.ret (.inl .v0)))
          (.ret (.inr (.pair (.fst .v0) (.pair (.snd .v0) .v3))))) :
        Comp pqAtomicOps pqAuthPrimIface [authSendQAtomicTy, shcrShadowStTy, (authCodec S).Q]
          (.sum (.prod (authCodec S).R shcrShadowStTy)
            (.prod (PB 1568) (.prod (embedTy pauseTy) shcrShadowStTy))))
      ((Bsnd + 26278) + 6000 * F.K_on + 3200 * min F.K_on S.N_dh + 797 * F.K_ro +
        (8500 * bits F.K_cap + 2080))
      (40 + 30 * S.N_dh)
      (120000 + 320 * bits F.K_on + 120 * bits (min F.K_on S.N_dh) + 100 * bits F.K_ro +
        4 * bits (avlHeightCap F.K_cap)) := by
    intro opk
    have hPauseStep : HsBranchBounds (shcrPauseStep S F opk)
        (12500 + 330 * F.K_on + 1030 * min F.K_on S.N_dh) 0 (5 + 10 * min F.K_on S.N_dh)
        (2050 + 10 * bits F.K_on + 10 * bits (min F.K_on S.N_dh))
        (200 + 10 * bits F.K_on + 10 * bits (min F.K_on S.N_dh)) :=
      hsBranchBounds_of_ast (shcrPauseStep S F opk)
        (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast)
    have hPause : ShcrAtomBounds
        (liftAuthPrim1 (shcrPauseStep S F opk) (.pair (.fst .v1) .v0) :
          Comp pqAtomicOps pqAuthPrimIface [authSendQAtomicTy, shcrShadowStTy, (authCodec S).Q] _)
        (19000 + 500 * F.K_on + 1600 * min F.K_on S.N_dh)
        (5 + 10 * min F.K_on S.N_dh)
        (22000 + 115 * bits F.K_on + 115 * bits (min F.K_on S.N_dh)) :=
      liftAuthPrim1_bounds (shcrPauseStep S F opk) (.pair (.fst .v1) .v0) hPauseStep
        (E := 4) (by simp [Expr.cost, Expr.size, Expr.v0, Expr.v1])
        (by
          generalize min F.K_on S.N_dh = m
          omega)
        le_rfl (by omega)
    have hSnd := shcrSendArm_bounds S F H opk
      (.pair (.fst .v2) .v1 : Expr pqAtomicOps
        [embedTy (.opt (.prod (B 1568) pauseTy)), authSendQAtomicTy, shcrShadowStTy, (authCodec S).Q] _)
      (.snd .v3) (by simp [Expr.cost, Expr.size, Expr.v1, Expr.v2])
      (by simp [Expr.cost, Expr.size, Expr.v3]) hBsnd
    simp only [ShcrAtomBounds, Comp.cost, Comp.queries, Comp.size, Expr.cost, Expr.size,
      Expr.v0, Expr.v3, Nat.add_zero] at hPause hSnd ⊢
    refine ⟨?_, by omega, by omega⟩
    generalize min F.K_on S.N_dh = m at hPause hSnd ⊢
    omega
  have hRev : ShcrAtomBounds
      (.ret (.inl (.pair aNoneAtomicE .v1)) : Comp pqAtomicOps pqAuthPrimIface
        [.unit, shcrShadowStTy, (authCodec S).Q]
        (.sum (.prod (authCodec S).R shcrShadowStTy)
          (.prod (PB 1568) (.prod (embedTy pauseTy) shcrShadowStTy)))) 30 0 36 := by
    have hC := aNoneAtomicE_cost_le (Γ := [])
    have hZ := aNoneAtomicE_size_le (Γ := [])
    refine ⟨?_, by simp [Comp.queries], ?_⟩
    · simp only [Comp.cost, Expr.cost, Expr.v1]
      change (aNoneAtomicE (Γ := [])).cost + 1 + 1 + 1 + 1 ≤ 30
      omega
    · simp only [Comp.size, Expr.size, Expr.v1]
      change (aNoneAtomicE (Γ := [])).size + 1 + 1 + 1 + 1 ≤ 36
      omega
  dsimp only [shcrKindHandlePreC_gen]
  exact shcrDispatch_bounds S F (fun m => Comp.bind m (.ret (.inl .v0))) (W := 4) (by omega)
    (fun hm => by
      simp only [ShcrAtomBounds, Comp.cost, Comp.queries, Comp.size, Expr.cost, Expr.size,
        Expr.v0, Nat.add_zero] at hm ⊢
      exact ⟨by omega, hm.2.1, by omega⟩)
    (B0 := Bsnd + 26278) (by omega) (by omega) (hSndPre true) (hSndPre false) hRev (by omega)

theorem shcrKindHandlePreC_gen_cost_le (S : Setup) (F : AuthKindFuels) {sendFn : ShcrSendFn}
    (H : ShcrSendHooks S F sendFn) {B Bsnd : ℕ}
    (hBsnd : 3 * H.costBase + 202 ≤ 2 * Bsnd) (hBsndMin : 95000 ≤ Bsnd) (hB : Bsnd + 26300 ≤ B) :
    (shcrKindHandlePreC_gen S F sendFn).cost ≤
      B + 6000 * F.K_on + 3200 * min F.K_on S.N_dh + 797 * F.K_ro + (8500 * bits F.K_cap + 2080) :=
  (shcrKindHandlePreC_gen_bounds S F H hBsnd hBsndMin hB).1

theorem shcrKindHandlePostC_gen_cost_le (S : Setup) (F : AuthKindFuels) {sendFn : ShcrSendFn}
    (H : ShcrSendHooks S F sendFn) {B Bsnd : ℕ}
    (hBsnd : 3 * H.costBase + 202 ≤ 2 * Bsnd) (hB : Bsnd + 22 ≤ B) (hB12 : 121222 ≤ B) :
    (shcrKindHandlePostC_gen S F sendFn).cost ≤
      B + 6000 * F.K_on + 3200 * min F.K_on S.N_dh + 797 * F.K_ro + (8500 * bits F.K_cap + 2080) :=
  (shcrKindHandlePostC_gen_bounds S F H hBsnd hB hB12).1

theorem shcrKindHandlePreC_gen_queries_prim_le (S : Setup) (F : AuthKindFuels) {sendFn : ShcrSendFn}
    (H : ShcrSendHooks S F sendFn) :
    (shcrKindHandlePreC_gen S F sendFn).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      40 + 30 * S.N_dh :=
  (shcrKindHandlePreC_gen_bounds S F H (Bsnd := max 95000 ((3 * H.costBase + 203) / 2))
    (Btot := max 95000 ((3 * H.costBase + 203) / 2) + 26300) (by omega) (by omega) (by omega)).2.1

theorem shcrKindHandlePostC_gen_queries_prim_le (S : Setup) (F : AuthKindFuels) {sendFn : ShcrSendFn}
    (H : ShcrSendHooks S F sendFn) :
    (shcrKindHandlePostC_gen S F sendFn).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      40 + 30 * S.N_dh :=
  (shcrKindHandlePostC_gen_bounds S F H (Bsnd := max 121200 ((3 * H.costBase + 203) / 2))
    (B := max 121200 ((3 * H.costBase + 203) / 2) + 22) (by omega) (by omega) (by omega)).2.1

/-! ## Section 4: Top-Level Program Size Bound -/

theorem shcrAuth1KeyKindProg_gen_size_le (S : Setup) (b : QueryBudget)
    {sendFn : ShcrSendFn}
    (H : ShcrSendHooks S (AuthKindFuels.ofBudget S b) sendFn) :
    (shcrAuth1KeyKindProg_gen S b sendFn).size ≤
      reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) := by
  let F := AuthKindFuels.ofBudget S b
  rcases ofBudget_size_bits_m5 S b with ⟨hbOn, hbRo, _, hbDh, hbAvl⟩
  have hbOn1 : bits F.K_on1 ≤ bits (stepCostBudget S b) :=
    (bits_mono (ofBudget_K_on1_le S b)).trans (bits_le_bits_stepCostBudget S b (by omega))
  have hInit := (shcrKindInitC_bounds S b).2.2
  have hCh := (shcrKindChDoneC_bounds S F).2.2
  have hFin := (shcrKindFinishC_bounds S F).2.2
  have hRes := (shcrKindResumeC_bounds S F).2.2
  have hPost := (shcrKindHandlePostC_gen_bounds S F H
    (Bsnd := max 121200 ((3 * H.costBase + 203) / 2))
    (B := max 121200 ((3 * H.costBase + 203) / 2) + 22) (by omega) (by omega) (by omega)).2.2
  have hPre := (shcrKindHandlePreC_gen_bounds S F H
    (Bsnd := max 95000 ((3 * H.costBase + 203) / 2))
    (Btot := max 95000 ((3 * H.costBase + 203) / 2) + 26300) (by omega) (by omega) (by omega)).2.2
  have hB : reductionSizeBudget = 2 ^ 24 := rfl
  unfold shcrAuth1KeyKindProg_gen TwoStageCostedReduction.size
  dsimp only [F] at *
  rw [hB]
  omega

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostShcrBase
