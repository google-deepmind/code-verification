/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.ReductionDsl.StepSim
public import Computational.Proofs.ReductionDsl.StepSimTwoStage -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.AtomicLift
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsHs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimArms
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimRo
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoCacheRefine

/-!
# Two-Stage Forgetful Simulation for `AuthHandshakeShCr`

Proves `TwoStageForgetSim` between the kind-split shadow-indexed reduction
`shcrAuth1KeyKindProg` and the reference atomic reduction `shcrOldAtomicProg`.
-/

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimShcr

open Computational.Proofs.ReductionDsl.StepSim (bind_congr_support bumpPred)
open Computational.Proofs.ReductionDsl.StepSimTwoStage (TwoStageForgetSim forgetPreOut)
open Computational.Proofs.SignalPqxdh.AtomicLift (
  compRename compRename_eval comp_queries_zero_of_zero embedCtx embedEnv embedTy embedVal embedVal_projVal
  exprRename liftAuth2Stage liftAuthHandle_eval liftRen mapComp mapComp_eval projVal projVal_embedVal
  tlAuthPrim
)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels authBaseShadowStTy authRecvQAtomicTy authRespAtomicTy authSendQAtomicTy baseRoCacheE
  baseRootRoCacheE corruptKB dispatchAuthQ emptyRoBothAvlE forgetAuthBaseShadow genOpkKB initPrin1KeyKB
  registerKB roBaseShadowArmC roBothAvlTy roRootBaseShadowArmC syncRoBothC
)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms (
  dropShadow1 liftAuthPrim1 shcrAuth1KeyKindProg shcrBaseArmC shcrKindChDoneC shcrKindFinishC
  shcrKindHandlePostC shcrKindHandlePreC shcrKindInitC shcrKindResumeC syncShcrShadowRespC
)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsHs (
  recvKB recvTailKC shcrAcceptKB shcrFinishSendKC shcrResumeKC shcrSendKC
)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimArms (
  checkSigsC_fuel_eq corruptB_preserves_online_ro corruptKB_fuel_eq findHonestC_fuel_eq
  genOpkB_preserves_online_ro genOpkKB_fuel_eq initPrin1KeyB_preserves_online_ro initPrin1KeyKB_fuel_eq
  preCheckC_fuel_eq registerKB_preserves_online_ro shcrExtractC_fuel_eq
)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase (
  AuthBaseAtomOnlineBounded AuthBaseShadowAt AuthBaseValOnlineBounded AuthCounterInv AuthShcrInv
  AuthShcrPauseInv AuthShcrShadowAt CacheStepAtMostOne RoBothShadowRel atomRoCache atomRootRoCache
  authShcrShadowStTy authSimBounds authSimPred dispatchAuthQ_eval_qenc forgetShcr shcrOldAtomicProg
  shcrShadowBase valRoCache valRootRoCache
)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimRo (
  emptyRoBothAvlE_roBothShadowRel roBaseShadowArmC_sim roRootBaseShadowArmC_sim syncRoBothC_sim
)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoCacheRefine (pair32_find?_beq_eq)
open _root_.ReductionDsl (Comp Env Expr PB Ty Var pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery Bytes PreKeyBundleInput PrimBaseSpec QueryBudget Setup)
open _root_.SignalPqxdh.Costed (authCodec pqAuthPrimIface)
open _root_.SignalPqxdh.LegacyCosted (B bundleV pqPrimIface pqSig pqxdhOps preKeyMsgV)
open _root_.SignalPqxdh.Security.ReductionDsl (
  authQueryTy authRespTy authStateTy principalEntryTy sessionIdTy spkBundleEntryTy
)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (
  Ext RS SCS bindV buPqspkB caseOptV caseSumV checkSigsC corruptB eAny eCaseOpt eFind eLet eLet2 eMap
  emptyAuthStE findHonestC finishC genOpkB genSpkB hkdfOrRoC initPrin1KeyB isAdvRegC isGameOpkC
  isGameSpkC koskBundleOkC koskSenderOkC kyberCheckE letV onBase pauseCheckC pauseTy pdBu preCheckC
  recvB recvQTy recvTailC registerB resolveSigPkC roB roRootB rootRoC rs sendQTy shcrAcceptB
  shcrAuth1KeyDslProg shcrFinC shcrGenSpkB shcrInit1KeyC shcrPost1KeyC shcrPre1KeyC shcrReductionAuthProg
  shcrReductionAuthProg1Key shcrResumeC shcrSendC shcrStTy stMk stOpks stRo stRoot stUpd stUsedN stUsedO
  tryPauseC v
)

private abbrev PT := Ty pqSig
private abbrev AT := Ty pqAtomicSig
private abbrev E (Γ : List PT) (t : PT) := Expr pqxdhOps Γ t
private abbrev CP (Γ : List PT) (t : PT) := Comp pqxdhOps pqPrimIface Γ t
private abbrev CA (Γ : List AT) (t : AT) := Comp pqAtomicOps pqAuthPrimIface Γ t
private abbrev scTy : PT := .prod (B 32) (B 1568)
private abbrev ksTy : PT := .prod (B 32) (.prod (B 32) (B 32))
private abbrev arm3Ctx (sT arg : PT) : List PT := [arg, sT, .prod sT arg]
private abbrev postCtx : List PT := [shcrStTy, authQueryTy]
private abbrev shcrEnv {P : PT} (x : P.denote) (s0 : shcrStTy.denote) : Env [P, shcrStTy] :=
  Env.cons (t := P) x (Env.cons (t := shcrStTy) s0 .nil)

private abbrev kOn (S : Setup) (b : QueryBudget) : ℕ := (AuthKindFuels.ofBudget S b).K_on
private abbrev kRo (S : Setup) (b : QueryBudget) : ℕ := (AuthKindFuels.ofBudget S b).K_ro
private abbrev kCap (S : Setup) (b : QueryBudget) : ℕ := (AuthKindFuels.ofBudget S b).K_cap

private abbrev HasRoom (S : Setup) (b : QueryBudget) (c : Fin 4 → ℕ) (t : AuthQuery S) : Prop :=
  ∀ j, authSimPred S j t → c j + 1 ≤ authSimBounds b j

private abbrev IsOnlineOnly (S : Setup) (t : AuthQuery S) : Prop :=
  authSimPred S 0 t ∧ ¬ authSimPred S 1 t ∧ ¬ authSimPred S 2 t

private structure FuelBnd (K_on K_ro Q n : ℕ) (st : authStateTy.denote) : Prop where
  hb : AuthBaseValOnlineBounded n st
  hOnK : n ≤ K_on
  hOnQ : n ≤ Q
  hRoK : (valRoCache st).length ≤ K_ro
  hRoQ : (valRoCache st).length ≤ Q
  hRtK : (valRootRoCache st).length ≤ K_ro
  hRtQ : (valRootRoCache st).length ≤ Q

private structure ShcrFullCtx (K_on K_ro Q n : ℕ) (s : shcrStTy.denote) : Prop where
  base : FuelBnd K_on K_ro Q n s.1
  hIR : s.2.2.2.2.2.1.length ≤ n
  hRR : s.2.2.2.2.2.2.1.length ≤ n

private abbrev BaseStepOk (n : ℕ) (st0 st1 : authStateTy.denote) : Prop :=
  AuthBaseValOnlineBounded (n + 1) st1 ∧
  CacheStepAtMostOne (valRoCache st0) (valRoCache st1) ∧
  CacheStepAtMostOne (valRootRoCache st0) (valRootRoCache st1)

private abbrev ShcrStepOk (n : ℕ) (s0 s1 : shcrStTy.denote) : Prop :=
  BaseStepOk n s0.1 s1.1 ∧ s1.2.2.2.2.2.1.length ≤ n + 1 ∧ s1.2.2.2.2.2.2.1.length ≤ n + 1

private abbrev shcrPostOld (S : Setup) (Q : ℕ) (s0 : shcrStTy.denote) (t : AuthQuery S) :
    OracleComp PrimBaseSpec SCS.denote :=
  (shcrPost1KeyC S Q (Γ₁ := postCtx) (Γ₂ := [authQueryTy]) (Δ := postCtx) .vz .vz).eval
    (.cons s0 (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc t) .nil))

private abbrev armEnv {S : Setup} {arg : PT} (xL : arg.denote) (s' : authShcrShadowStTy.denote)
    (t : AuthQuery S) : Env [embedTy arg, authShcrShadowStTy, (authCodec S).Q] :=
  Env.cons (t := embedTy arg) (embedVal arg xL) (.cons s' (.cons ((authCodec S).qenc t) .nil))

private abbrev arm3Env {sT arg : PT} (s0 : sT.denote) (xL : arg.denote) : Env (arm3Ctx sT arg) :=
  .cons xL (.cons s0 (Env.cons (t := .prod sT arg) (s0, xL) .nil))

private abbrev arm3Step {sT arg r : PT}
    (f : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ], Var Γ₁ sT → Var Γ₂ arg → CP Δ r) :
    CP (arm3Ctx sT arg) r :=
  f (Γ₁ := [sT, .prod sT arg]) (Γ₂ := arm3Ctx sT arg) (Δ := arm3Ctx sT arg) .zero .zero

private abbrev shcrStep {arg r : PT}
    (f : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ], Var Γ₁ shcrStTy → Var Γ₂ arg → CP Δ r) :
    CP [arg, shcrStTy] r :=
  f (Γ₁ := [shcrStTy]) (Γ₂ := [arg, shcrStTy]) (Δ := [arg, shcrStTy]) .vz .vz

private abbrev baseArgStep {arg : PT}
    (f : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ], Var Γ₁ authStateTy → Var Γ₂ arg → CP Δ RS) :
    CP [authStateTy, arg] RS :=
  f (Γ₁ := [authStateTy, arg]) (Γ₂ := [arg]) (Δ := [authStateTy, arg]) .zero .zero

private abbrev onBaseStep {arg : PT}
    (f : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ], Var Γ₁ authStateTy → Var Γ₂ arg → CP Δ RS) :
    CP [arg, shcrStTy] SCS :=
  onBase (Γ₁ := [shcrStTy]) .vz fun g => f g (Var.zero : Var [arg, shcrStTy] arg)

private abbrev ShcrPostSim (S : Setup) (b : QueryBudget) (c : Fin 4 → ℕ)
    (s' : authShcrShadowStTy.denote) (t : AuthQuery S)
    (m : OracleComp PrimBaseSpec ((authCodec S).R.denote × authShcrShadowStTy.denote)) : Prop :=
  Prod.map id forgetShcr <$> m = embedVal SCS <$> shcrPostOld S b.q_total (projVal shcrStTy s'.1) t ∧
  ∀ p ∈ support m, AuthShcrInv S b (bumpPred (authSimPred S) c t) p.2

private abbrev ShcrPreSim (S : Setup) (b : QueryBudget) (c : Fin 4 → ℕ)
    (s' : authShcrShadowStTy.denote) (t : AuthQuery S) : Prop :=
  let m := (shcrAuth1KeyKindProg S b).handlePre.eval (.cons s' (.cons ((authCodec S).qenc t) .nil))
  forgetPreOut id forgetShcr <$> m =
    (shcrOldAtomicProg S b).handlePre.eval (.cons (forgetShcr s') (.cons ((authCodec S).qenc t) .nil)) ∧
  (∀ vOut s'₁, .inl (vOut, s'₁) ∈ support m → AuthShcrInv S b (bumpPred (authSimPred S) c t) s'₁) ∧
  (∀ cOut p' s'₁, .inr (cOut, p', s'₁) ∈ support m →
    AuthShcrPauseInv S b (bumpPred (authSimPred S) c t) p' s'₁)

private abbrev HsSim {Γ : List PT} {τ : PT} (c₁ c₂ : CP Γ τ) (ρ : Env Γ)
    (P : τ.denote → Prop) : Prop :=
  c₁.eval ρ = c₂.eval ρ ∧ ∀ y ∈ support (c₂.eval ρ), P y

/-! ## 1. Counter, shadow, projection, and single-pass `HsSim` combinators -/

private theorem BaseStepOk.refl {n : ℕ} {st : authStateTy.denote}
    (hb : AuthBaseValOnlineBounded n st) : BaseStepOk n st st :=
  ⟨hb.mono (Nat.le_succ n), CacheStepAtMostOne.refl _, CacheStepAtMostOne.refl _⟩

private theorem ShcrStepOk.refl {n : ℕ} {s0 : shcrStTy.denote}
    (hb : AuthBaseValOnlineBounded n s0.1)
    (hIR : s0.2.2.2.2.2.1.length ≤ n) (hRR : s0.2.2.2.2.2.2.1.length ≤ n) :
    ShcrStepOk n s0 s0 :=
  ⟨BaseStepOk.refl hb, Nat.le_trans hIR (Nat.le_succ n), Nat.le_trans hRR (Nat.le_succ n)⟩

private theorem bumpPred_slots {S : Setup} (c : Fin 4 → ℕ) (t : AuthQuery S) :
    (IsOnlineOnly S t → bumpPred (authSimPred S) c t 0 = c 0 + 1 ∧
      bumpPred (authSimPred S) c t 1 = c 1 ∧ bumpPred (authSimPred S) c t 2 = c 2) ∧
    (¬ authSimPred S 0 t → authSimPred S 1 t → ¬ authSimPred S 2 t →
      bumpPred (authSimPred S) c t 0 = c 0 ∧ bumpPred (authSimPred S) c t 1 = c 1 + 1 ∧
        bumpPred (authSimPred S) c t 2 = c 2) ∧
    (¬ authSimPred S 0 t → ¬ authSimPred S 1 t → authSimPred S 2 t →
      bumpPred (authSimPred S) c t 0 = c 0 ∧ bumpPred (authSimPred S) c t 1 = c 1 ∧
        bumpPred (authSimPred S) c t 2 = c 2 + 1) := by
  refine ⟨fun ⟨h0, h1, h2⟩ => ?_, fun h0 h1 h2 => ?_, fun h0 h1 h2 => ?_⟩
  all_goals simp [bumpPred, h0, h1, h2]

private def projEnv : {Γ : List PT} → Env (embedCtx Γ) → Env Γ
  | [], .nil => .nil
  | t :: _, .cons y ρ => .cons (projVal t y) (projEnv ρ)

private theorem embedEnv_projEnv : ∀ {Γ : List PT} (ρ : Env (embedCtx Γ)), embedEnv (projEnv ρ) = ρ
  | [], .nil => rfl
  | t :: _, .cons y ρ => by simp [projEnv, embedEnv, embedEnv_projEnv ρ]

private theorem tlAuthPrim_unsupported_zero : ∀ g, tlAuthPrim.unsupportedW g = 0 := fun _ => rfl

private theorem mapComp_tlAuthPrim_eval_embed {Γ : List PT} {t : PT} (c : CP Γ t) (ρ : Env Γ) :
    (mapComp tlAuthPrim c).eval (embedEnv ρ) = embedVal t <$> c.eval ρ :=
  mapComp_eval tlAuthPrim c (comp_queries_zero_of_zero tlAuthPrim_unsupported_zero c) ρ

private theorem mapComp_tlAuthPrim_eval {Γ : List PT} {t : PT} (c : CP Γ t) (ρ : Env (embedCtx Γ)) :
    (mapComp tlAuthPrim c).eval ρ = embedVal t <$> c.eval (projEnv ρ) := by
  conv_lhs => rw [← embedEnv_projEnv ρ]
  exact mapComp_tlAuthPrim_eval_embed c (projEnv ρ)

private theorem atomRoCache_embedVal (st : authStateTy.denote) :
    atomRoCache (embedVal authStateTy st) = valRoCache st :=
  (List.map_congr_left fun ⟨_, _, _, _⟩ _ => rfl).trans (List.map_id _)

private theorem atomRootRoCache_embedVal (st : authStateTy.denote) :
    atomRootRoCache (embedVal authStateTy st) = valRootRoCache st :=
  (List.map_congr_left fun ⟨⟨_, _⟩, _, _⟩ _ => rfl).trans (List.map_id _)

private theorem shcrShadow_proj_bounds {S : Setup} {b : QueryBudget} {nOn nRo nRt : ℕ}
    {s' : authShcrShadowStTy.denote} (h : AuthShcrShadowAt S b nOn nRo nRt s') :
    let s0 := projVal shcrStTy s'.1
    AuthBaseValOnlineBounded nOn s0.1 ∧ (valRoCache s0.1).length ≤ nRo ∧
    (valRootRoCache s0.1).length ≤ nRt ∧ s0.2.2.2.2.2.1.length ≤ nOn ∧
    s0.2.2.2.2.2.2.1.length ≤ nOn := by
  intro s0
  have hs1 : s'.1 = embedVal shcrStTy s0 := (embedVal_projVal shcrStTy s'.1).symm
  have hs1_1 : s'.1.1 = embedVal authStateTy s0.1 := congrArg Prod.fst hs1
  exact ⟨(AuthBaseAtomOnlineBounded.iff_embedVal s0.1).mp (hs1_1 ▸ h.base_ok.online_le),
    by simpa [shcrShadowBase, hs1_1, atomRoCache_embedVal] using h.base_ok.ro_len_le,
    by simpa [shcrShadowBase, hs1_1, atomRootRoCache_embedVal] using h.base_ok.root_len_le,
    ((List.length_map _).symm.trans (congrArg (·.2.2.2.2.2.1.length) hs1.symm)).symm ▸ h.ir_le,
    ((List.length_map _).symm.trans (congrArg (·.2.2.2.2.2.2.1.length) hs1.symm)).symm ▸ h.rr_le⟩

private theorem mk_shcrShadowAt {S : Setup} {b : QueryBudget} {nOn nRo nRt : ℕ}
    (sL : shcrStTy.denote) (avls : roBothAvlTy.denote)
    (hOn : AuthBaseValOnlineBounded nOn sL.1) (hRo : (valRoCache sL.1).length ≤ nRo)
    (hRt : (valRootRoCache sL.1).length ≤ nRt)
    (hRel : RoBothShadowRel (kCap S b) (embedVal authStateTy sL.1) avls)
    (hIR : sL.2.2.2.2.2.1.length ≤ nOn) (hRR : sL.2.2.2.2.2.2.1.length ≤ nOn) :
    AuthShcrShadowAt S b nOn nRo nRt (embedVal shcrStTy sL, avls) :=
  ⟨⟨(AuthBaseAtomOnlineBounded.iff_embedVal sL.1).mpr hOn,
      (atomRoCache_embedVal sL.1).symm ▸ hRo, (atomRootRoCache_embedVal sL.1).symm ▸ hRt, hRel⟩,
    (List.length_map _).symm ▸ hIR, (List.length_map _).symm ▸ hRR⟩

private theorem mk_shcrInv_of_base_step {S : Setup} {b : QueryBudget} {c : Fin 4 → ℕ}
    {s' : authShcrShadowStTy.denote} {t : AuthQuery S} {st1 : authStateTy.denote}
    (hroom : HasRoom S b c t) (hInv : AuthShcrInv S b c s') (hOn : IsOnlineOnly S t)
    (hb1 : AuthBaseValOnlineBounded (c 0 + 1) st1)
    (hRoEq : valRoCache st1 = valRoCache (projVal shcrStTy s'.1).1)
    (hRtEq : valRootRoCache st1 = valRootRoCache (projVal shcrStTy s'.1).1) :
    AuthShcrInv S b (bumpPred (authSimPred S) c t) ((embedVal authStateTy st1, s'.1.2), s'.2) := by
  have hs1 : s'.1.1 = embedVal authStateTy (projVal shcrStTy s'.1).1 :=
    congrArg Prod.fst (embedVal_projVal shcrStTy s'.1).symm
  have hRoA : atomRoCache (embedVal authStateTy st1) = atomRoCache s'.1.1 := by
    rw [hs1, atomRoCache_embedVal, atomRoCache_embedVal, hRoEq]
  have hRtA : atomRootRoCache (embedVal authStateTy st1) = atomRootRoCache s'.1.1 := by
    rw [hs1, atomRootRoCache_embedVal, atomRootRoCache_embedVal, hRtEq]
  obtain ⟨hc0, hc1, hc2⟩ := (bumpPred_slots c t).1 hOn
  obtain ⟨hV, hN1, hN2⟩ := hInv.shadow_ok.base_ok.ro_shadow
  refine ⟨hInv.counter_inv.bump t hroom, ?_⟩
  rw [hc0, hc1, hc2]
  exact ⟨⟨(AuthBaseAtomOnlineBounded.iff_embedVal st1).mpr hb1,
      hRoA.symm ▸ Nat.le_trans hInv.shadow_ok.base_ok.ro_len_le (by omega),
      hRtA.symm ▸ Nat.le_trans hInv.shadow_ok.base_ok.root_len_le (by omega),
      ⟨by simpa [shcrShadowBase, hRoA, hRtA] using hV,
        by simpa [shcrShadowBase, hRoA] using hN1, by simpa [shcrShadowBase, hRtA] using hN2⟩⟩,
    Nat.le_succ_of_le hInv.shadow_ok.ir_le, Nat.le_succ_of_le hInv.shadow_ok.rr_le⟩

private theorem mk_shcrFullCtx {S : Setup} {b : QueryBudget} {nOn nRo nRt K_on' : ℕ}
    {s' : authShcrShadowStTy.denote} (h : AuthShcrShadowAt S b nOn nRo nRt s')
    (hOnK : nOn ≤ K_on') (hOnQ : nOn ≤ b.q_total) (hRoK : nRo ≤ kRo S b) (hRtK : nRt ≤ kRo S b) :
    ShcrFullCtx K_on' (kRo S b) b.q_total nOn (projVal shcrStTy s'.1) := by
  obtain ⟨hb, hRo, hRt, hIR, hRR⟩ := shcrShadow_proj_bounds h
  exact ⟨⟨hb, hOnK, hOnQ, Nat.le_trans hRo hRoK,
      Nat.le_trans (Nat.le_trans hRo hRoK) (AuthKindFuels.K_ro_le_q_total S b),
      Nat.le_trans hRt hRtK,
      Nat.le_trans (Nat.le_trans hRt hRtK) (AuthKindFuels.K_ro_le_q_total S b)⟩, hIR, hRR⟩

private theorem take_eq_of_length_le {α : Type} {l : List α} {K Q : ℕ}
    (hK : l.length ≤ K) (hQ : l.length ≤ Q) : l.take K = l.take Q := by
  rw [List.take_of_length_le hK, List.take_of_length_le hQ]

@[local simp] private theorem ext_step_wk {Γ Δ : List PT} {σ τ : PT} [h : Ext Γ Δ] (x : Var Γ τ) :
    (Ext.step (σ := σ) (Γ := Γ) (Δ := Δ)).wk x = .succ (h.wk x) := rfl

@[local simp] private theorem ext_refl_wk {Γ : List PT} {τ : PT} (x : Var Γ τ) :
    (Ext.refl (Γ := Γ)).wk x = x := rfl

@[local simp] private theorem env_cons_get_succ {Δ : List PT} {σ τ : PT}
    (val : σ.denote) (ρ : Env Δ) (x : Var Δ τ) : (Env.cons val ρ).get (.succ x) = ρ.get x := rfl

@[local simp] private theorem env_cons_get_zero {Δ : List PT} {τ : PT}
    (val : τ.denote) (ρ : Env Δ) : (Env.cons val ρ).get .zero = val := rfl

section DslHelpers

variable {Γ : List PT} {τ τ₁ τ₂ A β R : PT}

private theorem hs_letV_eval (e : E Γ τ₁) (k : Var (τ₁ :: Γ) τ₁ → CP (τ₁ :: Γ) τ₂) (ρ : Env Γ) :
    (letV e k).eval ρ = (k .zero).eval (.cons (e.eval ρ) ρ) := by simp [letV, Comp.letC, Comp.eval]

private theorem hs_bindV_eval (m : CP Γ τ₁) (k : Var (τ₁ :: Γ) τ₁ → CP (τ₁ :: Γ) τ₂) (ρ : Env Γ) :
    (bindV m k).eval ρ = (m.eval ρ >>= fun x => (k .zero).eval (.cons x ρ)) := rfl

private theorem hs_caseOptV_eval (o : E Γ (.opt τ₁)) (kn : CP Γ τ₂)
    (ks : Var (τ₁ :: Γ) τ₁ → CP (τ₁ :: Γ) τ₂) (ρ : Env Γ) :
    (caseOptV o kn ks).eval ρ =
      match o.eval ρ with
      | none => kn.eval ρ
      | some x => (ks .zero).eval (.cons x ρ) := by
  simp only [caseOptV, Comp.eval]
  cases o.eval ρ
  all_goals rfl

private theorem hs_caseSumV_inl_eval (e : E Γ (.sum A β))
    (kl : Var (A :: Γ) A → CP (A :: Γ) R) (kr : Var (β :: Γ) β → CP (β :: Γ) R)
    {ρ : Env Γ} {a : A.denote} (he : e.eval ρ = .inl a) :
    (caseSumV e kl kr).eval ρ = (kl .zero).eval (.cons a ρ) := by simp only [caseSumV, Comp.eval, he]

private theorem hs_caseSumV_inr_eval (e : E Γ (.sum A β))
    (kl : Var (A :: Γ) A → CP (A :: Γ) R) (kr : Var (β :: Γ) β → CP (β :: Γ) R)
    {ρ : Env Γ} {b : β.denote} (he : e.eval ρ = .inr b) :
    (caseSumV e kl kr).eval ρ = (kr .zero).eval (.cons b ρ) := by simp only [caseSumV, Comp.eval, he]

private theorem hs_eFind_eq (K Q : ℕ) (xs : E Γ (.list τ)) (p : Var (τ :: Γ) τ → E (τ :: Γ) .bool)
    (ρ : Env Γ) (hK : (xs.eval ρ).length ≤ K) (hQ : (xs.eval ρ).length ≤ Q) :
    (eFind K xs p).eval ρ = (eFind Q xs p).eval ρ := by
  simp only [eFind, Expr.findBounded, Expr.eval, take_eq_of_length_le hK hQ]

private theorem hs_eAny_eq (K Q : ℕ) (xs : E Γ (.list τ)) (p : Var (τ :: Γ) τ → E (τ :: Γ) .bool)
    (ρ : Env Γ) (hK : (xs.eval ρ).length ≤ K) (hQ : (xs.eval ρ).length ≤ Q) :
    (eAny K xs p).eval ρ = (eAny Q xs p).eval ρ := by
  simp only [eAny, Expr.anyBounded, Expr.eval, take_eq_of_length_le hK hQ]

private theorem hs_eFind_on (S : Setup) (b : QueryBudget) (xs : E Γ (.list τ))
    (p : Var (τ :: Γ) τ → E (τ :: Γ) .bool) (ρ : Env Γ) (hK : (xs.eval ρ).length ≤ kOn S b) :
    (eFind (kOn S b) xs p).eval ρ = (eFind b.q_total xs p).eval ρ :=
  hs_eFind_eq _ _ xs p ρ hK (Nat.le_trans hK (AuthKindFuels.K_on_le_q_total S b))

private theorem hs_eAny_on (S : Setup) (b : QueryBudget) (xs : E Γ (.list τ))
    (p : Var (τ :: Γ) τ → E (τ :: Γ) .bool) (ρ : Env Γ) (hK : (xs.eval ρ).length ≤ kOn S b) :
    (eAny (kOn S b) xs p).eval ρ = (eAny b.q_total xs p).eval ρ :=
  hs_eAny_eq _ _ xs p ρ hK (Nat.le_trans hK (AuthKindFuels.K_on_le_q_total S b))

section HsSimComb

variable {ρ : Env Γ} {P : τ.denote → Prop} {P₂ : τ₂.denote → Prop}

private theorem hs_sim_ret {e₁ e₂ : E Γ τ} (he : e₁.eval ρ = e₂.eval ρ) (hp : P (e₂.eval ρ)) :
    HsSim (.ret e₁) (.ret e₂) ρ P :=
  ⟨congrArg pure he, fun _ hy => by
    simp only [Comp.eval, support_pure, Set.mem_singleton_iff] at hy
    exact hy ▸ hp⟩

private theorem hs_sim_letV {e₁ e₂ : E Γ τ₁} {k₁ k₂ : Var (τ₁ :: Γ) τ₁ → CP (τ₁ :: Γ) τ₂}
    (he : e₁.eval ρ = e₂.eval ρ)
    (hk : ∀ x, x = e₂.eval ρ → HsSim (k₁ .zero) (k₂ .zero) (.cons x ρ) P₂) :
    HsSim (letV e₁ k₁) (letV e₂ k₂) ρ P₂ := by
  simpa only [HsSim, hs_letV_eval, he] using hk _ rfl

private theorem hs_sim_bindV {m₁ m₂ : CP Γ τ₁} {k₁ k₂ : Var (τ₁ :: Γ) τ₁ → CP (τ₁ :: Γ) τ₂}
    {Q : τ₁.denote → Prop} (hm : HsSim m₁ m₂ ρ Q)
    (hk : ∀ x ∈ support (m₂.eval ρ), Q x → HsSim (k₁ .zero) (k₂ .zero) (.cons x ρ) P₂) :
    HsSim (bindV m₁ k₁) (bindV m₂ k₂) ρ P₂ :=
  ⟨by
      rw [hs_bindV_eval, hs_bindV_eval, hm.1]
      exact bind_congr_support _ _ _ fun x hx => (hk x hx (hm.2 x hx)).1,
    fun y hy => by
      simp only [hs_bindV_eval, support_bind, Set.mem_iUnion, exists_prop] at hy
      rcases hy with ⟨x, hx, hy⟩
      exact (hk x hx (hm.2 x hx)).2 y hy⟩

private theorem hs_sim_bindV_eq {m₁ m₂ : CP Γ τ₁} {k₁ k₂ : Var (τ₁ :: Γ) τ₁ → CP (τ₁ :: Γ) τ₂}
    (hm : m₁.eval ρ = m₂.eval ρ)
    (hk : ∀ x ∈ support (m₂.eval ρ), HsSim (k₁ .zero) (k₂ .zero) (.cons x ρ) P₂) :
    HsSim (bindV m₁ k₁) (bindV m₂ k₂) ρ P₂ :=
  hs_sim_bindV ⟨hm, fun _ _ => trivial⟩ fun x hx _ => hk x hx

private theorem hs_sim_bindV_refl {m : CP Γ τ₁} {k₁ k₂ : Var (τ₁ :: Γ) τ₁ → CP (τ₁ :: Γ) τ₂}
    (hk : ∀ x ∈ support (m.eval ρ), HsSim (k₁ .zero) (k₂ .zero) (.cons x ρ) P₂) :
    HsSim (bindV m k₁) (bindV m k₂) ρ P₂ :=
  hs_sim_bindV_eq rfl hk

private theorem hs_sim_ite {c₁ c₂ : E Γ .bool} {t₁ t₂ f₁ f₂ : CP Γ τ} (hc : c₁.eval ρ = c₂.eval ρ)
    (ht : c₂.eval ρ = true → HsSim t₁ t₂ ρ P) (hf : c₂.eval ρ = false → HsSim f₁ f₂ ρ P) :
    HsSim (.ite c₁ t₁ f₁) (.ite c₂ t₂ f₂) ρ P := by
  rw [HsSim, Comp.eval, Comp.eval, hc]
  cases h : c₂.eval ρ
  · exact hf h
  · exact ht h

private theorem hs_sim_ite_ret {c₁ c₂ : E Γ .bool} {e : E Γ τ} {f₁ f₂ : CP Γ τ}
    (hc : c₁.eval ρ = c₂.eval ρ) (ht : P (e.eval ρ)) (hf : HsSim f₁ f₂ ρ P) :
    HsSim (.ite c₁ (.ret e) f₁) (.ite c₂ (.ret e) f₂) ρ P :=
  hs_sim_ite hc (fun _ => hs_sim_ret rfl ht) (fun _ => hf)

private theorem hs_sim_caseOptV {o₁ o₂ : E Γ (.opt τ₁)} {kn₁ kn₂ : CP Γ τ₂}
    {ks₁ ks₂ : Var (τ₁ :: Γ) τ₁ → CP (τ₁ :: Γ) τ₂} (ho : o₁.eval ρ = o₂.eval ρ)
    (hkn : HsSim kn₁ kn₂ ρ P₂) (hks : ∀ x, HsSim (ks₁ .zero) (ks₂ .zero) (.cons x ρ) P₂) :
    HsSim (caseOptV o₁ kn₁ ks₁) (caseOptV o₂ kn₂ ks₂) ρ P₂ := by
  rw [HsSim, hs_caseOptV_eval, hs_caseOptV_eval, ho]
  cases o₂.eval ρ
  · exact hkn
  · exact hks _

private theorem hs_sim_caseOptV_ret {o₁ o₂ : E Γ (.opt τ₁)} {en : E Γ τ₂}
    {ks₁ ks₂ : Var (τ₁ :: Γ) τ₁ → CP (τ₁ :: Γ) τ₂} (ho : o₁.eval ρ = o₂.eval ρ)
    (hkn : P₂ (en.eval ρ)) (hks : ∀ x, HsSim (ks₁ .zero) (ks₂ .zero) (.cons x ρ) P₂) :
    HsSim (caseOptV o₁ (.ret en) ks₁) (caseOptV o₂ (.ret en) ks₂) ρ P₂ :=
  hs_sim_caseOptV ho (hs_sim_ret rfl hkn) hks

private theorem hs_sim_onBase {Γ₁ : List PT} [h₁ : Ext Γ₁ Γ] (s : Var Γ₁ shcrStTy)
    {f₁ f₂ : Var (authStateTy :: Γ) authStateTy → CP (authStateTy :: Γ) RS} {Q : RS.denote → Prop}
    {P' : SCS.denote → Prop} (hf : HsSim (f₁ .zero) (f₂ .zero) (.cons (ρ.get (h₁.wk s)).1 ρ) Q)
    (hP : ∀ r : RS.denote, Q r → P' (r.1, (r.2, (ρ.get (h₁.wk s)).2))) :
    HsSim (onBase s f₁) (onBase s f₂) ρ P' :=
  hs_sim_bindV (hs_sim_letV rfl fun _ h => by
      rw [h]
      exact hf) fun r _ hr =>
    hs_sim_ret rfl (by simpa [v, Expr.eval] using hP r hr)

end HsSimComb

end DslHelpers

private theorem liftAuthPrim1_eval {a r : PT} (c : CP [a] r) {Γ : List AT}
    (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) :
    (liftAuthPrim1 c e).eval ρ = embedVal r <$> c.eval (.cons (projVal a (e.eval ρ)) .nil) := by
  simp only [liftAuthPrim1, Comp.eval, pure_bind]
  exact (compRename_eval (mapComp tlAuthPrim c) _ (.cons (e.eval ρ) .nil) (.cons (e.eval ρ) ρ)
    (fun
      | .zero => rfl)).trans (mapComp_tlAuthPrim_eval c (.cons (e.eval ρ) .nil))

private theorem liftAuthPrim1_pair_eval {sT arg r : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ], Var Γ₁ sT → Var Γ₂ arg → CP Δ r)
    {Γ : List AT} (e : Expr pqAtomicOps Γ (.prod (embedTy sT) (embedTy arg))) (ρ : Env Γ)
    {s0 : sT.denote} {xL : arg.denote} (he : e.eval ρ = (embedVal sT s0, embedVal arg xL)) :
    (liftAuthPrim1 (letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x =>
        step s x) e).eval ρ =
      embedVal r <$> (arm3Step step).eval (arm3Env s0 xL) := by
  rw [liftAuthPrim1_eval, he,
    show projVal (.prod sT arg) (embedVal sT s0, embedVal arg xL) = (s0, xL) from
      Prod.ext (projVal_embedVal sT s0) (projVal_embedVal arg xL),
    hs_letV_eval, hs_letV_eval]
  rfl

private theorem mem_support_map_inl {α β : Type} {m : OracleComp PrimBaseSpec α} {x : α ⊕ β}
    (h : x ∈ support (Sum.inl <$> m)) : ∃ a ∈ support m, x = .inl a := by
  rw [support_map, Set.mem_image] at h
  rcases h with ⟨a, ha, rfl⟩
  exact ⟨a, ha, rfl⟩

attribute [local irreducible] syncRoBothC in
private theorem sync_shcr_step_ok {S : Setup} {b : QueryBudget} {Γ : List AT} {c' : Fin 4 → ℕ}
    {n : ℕ} (s' : authShcrShadowStTy.denote)
    (c_leg : CA Γ (.prod authRespAtomicTy (embedTy shcrStTy)))
    (roBothE : Expr pqAtomicOps (.prod authRespAtomicTy (embedTy shcrStTy) :: Γ) roBothAvlTy)
    (ρ : Env Γ) (mL : OracleComp PrimBaseSpec SCS.denote) (hCnt' : AuthCounterInv b c')
    (hRel : RoBothShadowRel (kCap S b) s'.1.1 s'.2) (hn : n + 1 = c' 0)
    (hRo0 : (valRoCache (projVal shcrStTy s'.1).1).length + 1 ≤ c' 0 + c' 1)
    (hRt0 : (valRootRoCache (projVal shcrStTy s'.1).1).length + 1 ≤ c' 0 + c' 2)
    (hBothE : ∀ rVal, roBothE.eval (.cons rVal ρ) = s'.2) (hLeg : c_leg.eval ρ = embedVal SCS <$> mL)
    (hEach : ∀ rL ∈ support mL, ShcrStepOk n (projVal shcrStTy s'.1) rL.2) :
    Prod.map id forgetShcr <$>
        (Comp.bind c_leg (syncShcrShadowRespC (kCap S b) .v0 roBothE)).eval ρ =
      embedVal SCS <$> mL ∧
    ∀ p ∈ support ((Comp.bind c_leg (syncShcrShadowRespC (kCap S b) .v0 roBothE)).eval ρ),
      AuthShcrInv S b c' p.2 := by
  have hs1_1 : s'.1.1 = embedVal authStateTy (projVal shcrStTy s'.1).1 :=
    congrArg Prod.fst (embedVal_projVal shcrStTy s'.1).symm
  have hCap : c' 0 + c' 1 ≤ kCap S b ∧ c' 0 + c' 2 ≤ kCap S b := by
    obtain ⟨_, _, _, _, _⟩ := hCnt'
    dsimp only [kCap, AuthKindFuels.ofBudget]
    omega
  have hEachSync : ∀ rVal ∈ support (c_leg.eval ρ),
      ∃ avls', (syncShcrShadowRespC (kCap S b) .v0 roBothE).eval (.cons rVal ρ) =
          pure (rVal.1, (rVal.2, avls')) ∧ AuthShcrInv S b c' (rVal.2, avls') := fun rVal hrVal => by
    rw [hLeg, support_map, Set.mem_image] at hrVal
    rcases hrVal with ⟨rL, hrL, rfl⟩
    obtain ⟨⟨hb1, hRoS, hRtS⟩, hIR1, hRR1⟩ := hEach rL hrL
    simp only [syncShcrShadowRespC, Comp.eval, pure_bind,
      show (Expr.v0.pair roBothE).eval (.cons (embedVal SCS rL) ρ) = (embedVal SCS rL, s'.2) from
        Prod.ext rfl (hBothE _)]
    obtain ⟨avls', hSyncEval, hRel'⟩ := syncRoBothC_sim (I := pqAuthPrimIface) (kCap S b) s'.1.1
      (embedVal SCS rL).2.1 s'.2 (baseRoCacheE (.fst (.snd (.fst .v0))))
      (baseRootRoCacheE (.fst (.snd (.fst .v0)))) (.snd .v0)
      (.cons (embedVal SCS rL, s'.2) (.cons (embedVal SCS rL) ρ)) hRel
      (by rwa [hs1_1, atomRoCache_embedVal, show atomRoCache (embedVal SCS rL).2.1 = _ from
        atomRoCache_embedVal rL.2.1])
      (by rwa [hs1_1, atomRootRoCache_embedVal, show atomRootRoCache (embedVal SCS rL).2.1 = _ from
        atomRootRoCache_embedVal rL.2.1])
      ((atomRoCache_embedVal rL.2.1).symm ▸ Nat.le_trans (Nat.le_trans hRoS.length_le hRo0) hCap.1)
      ((atomRootRoCache_embedVal rL.2.1).symm ▸ Nat.le_trans (Nat.le_trans hRtS.length_le hRt0) hCap.2)
      rfl rfl rfl
    rw [hSyncEval, pure_bind]
    exact ⟨avls', rfl, ⟨hCnt', mk_shcrShadowAt rL.2 avls' (hn ▸ hb1)
      (Nat.le_trans hRoS.length_le hRo0) (Nat.le_trans hRtS.length_le hRt0) hRel'
      (hn ▸ hIR1) (hn ▸ hRR1)⟩⟩
  refine ⟨by
      dsimp only [Comp.eval]
      rw [map_bind]
      exact (OracleComp.bind_congr_of_forall_mem_support _ fun rVal hrVal =>
        (hEachSync rVal hrVal).choose_spec.1 ▸ rfl).trans ((bind_pure _).trans hLeg),
    fun p hp => by
      rw [Comp.eval, mem_support_bind_iff] at hp
      rcases hp with ⟨rVal, hrVal, hp'⟩
      obtain ⟨_, hEval, hInv'⟩ := hEachSync rVal hrVal
      rw [hEval, support_pure, Set.mem_singleton_iff] at hp'
      exact hp' ▸ hInv'⟩

/-! ## 2. `init`, `chDone`, `finish` -/

section StageHelpers

variable (S : Setup) (b : QueryBudget)

private theorem shcr_hInit (x : ((PB 1568).prod (PB 3168)).denote) :
    Prod.map id forgetShcr <$> (shcrAuth1KeyKindProg S b).init.eval (.cons x .nil) =
      (shcrOldAtomicProg S b).init.eval (.cons x .nil) ∧
    ∀ as' ∈ support ((shcrAuth1KeyKindProg S b).init.eval (.cons x .nil)),
      AuthShcrInv S b 0 as'.2 := by
  dsimp only [shcrAuth1KeyKindProg, shcrOldAtomicProg, shcrKindInitC, liftAuth2Stage,
    shcrAuth1KeyDslProg, shcrReductionAuthProg1Key, Comp.eval]
  refine ⟨(map_bind _ _ _).trans
      ((OracleComp.bind_congr_of_forall_mem_support _ fun _ _ => rfl).trans (bind_pure _)),
    fun as' has' => ?_⟩
  erw [mem_support_bind_iff] at has'
  rcases has' with ⟨us, hus, has'⟩
  simp only [Expr.eval, Env.get, Expr.v0, support_pure, Set.mem_singleton_iff] at has'
  subst has'
  rw [mapComp_tlAuthPrim_eval, support_map, Set.mem_image] at hus
  rcases hus with ⟨v0, hv, rfl⟩
  let z := Nat.le_refl 0
  have hMk (secb : Bool) (h : v0.2.1 = (emptyAuthStE (.var .zero : E [.bool] .bool)).eval (.cons secb .nil))
      (hIR : v0.2.2.2.2.2.2.1 = []) (hRR : v0.2.2.2.2.2.2.2.1 = []) :
      AuthShcrInv S b 0 (embedVal shcrStTy v0.2,
        emptyRoBothAvlE.eval (Env.cons (embedVal (.prod .unit shcrStTy) v0) (Env.cons x .nil))) :=
    ⟨AuthCounterInv.zero b, mk_shcrShadowAt v0.2 _ (h ▸ ⟨z, z, z, z, z, z, z, z, z, z, z, z, z⟩)
      (h ▸ z) (h ▸ z) (emptyRoBothAvlE_roBothShadowRel _ _ _ ((atomRoCache_embedVal _).trans (h ▸ rfl))
        ((atomRootRoCache_embedVal _).trans (h ▸ rfl))) (hIR ▸ z) (hRR ▸ z)⟩
  dsimp only [shcrInit1KeyC] at hv
  split_ifs at hv
  all_goals
    simp only [hs_bindV_eval, Comp.eval, support_bind, Set.mem_iUnion, support_pure,
      Set.mem_singleton_iff] at hv
  · rcases hv with ⟨secb, _, rfl⟩
    exact hMk secb rfl rfl rfl
  · rcases hv with ⟨_, _, _, _, _, _, secb, _, rfl⟩
    exact hMk secb rfl rfl rfl

private theorem dropShadow1_get {Γ : List AT} (s' : authShcrShadowStTy.denote) (ρ : Env Γ) :
    ∀ {τ : AT} (w : Var (embedTy shcrStTy :: Γ) τ),
      (Env.cons s'.1 (.cons s' ρ)).get (dropShadow1 w) = (Env.cons s'.1 ρ).get w
  | _, .zero | _, .succ _ => rfl

private theorem shcr_hChDone (c : Fin 4 → ℕ) (s' : authShcrShadowStTy.denote)
    (bOut : Ty.bool.denote) (_hc : ∀ j, c j ≤ authSimBounds b j) (_hInv : AuthShcrInv S b c s') :
    (shcrAuth1KeyKindProg S b).chDone.eval (.cons s' (.cons bOut .nil)) =
      (shcrOldAtomicProg S b).chDone.eval (.cons (forgetShcr s') (.cons bOut .nil)) := by
  simp only [shcrAuth1KeyKindProg, shcrOldAtomicProg, forgetShcr, shcrKindChDoneC, liftAuth2Stage,
    shcrReductionAuthProg1Key, Comp.eval, Expr.eval, Env.get, Expr.v0, pure_bind]
  exact compRename_eval _ (fun {a} => dropShadow1) _ _ (dropShadow1_get s' (.cons bOut .nil))

private theorem shcr_hFinish (c : Fin 4 → ℕ) (s' : authShcrShadowStTy.denote)
    (bOut : Ty.bool.denote) (y : ((PB 32).prod (PB 1568)).denote)
    (_hc : ∀ j, c j ≤ authSimBounds b j) (hInv : AuthShcrInv S b c s') :
    (shcrAuth1KeyKindProg S b).finish.eval (.cons s' (.cons bOut (.cons y .nil))) =
      (shcrOldAtomicProg S b).finish.eval (.cons (forgetShcr s') (.cons bOut (.cons y .nil))) := by
  simp only [shcrAuth1KeyKindProg, shcrOldAtomicProg, forgetShcr, shcrKindFinishC, liftAuth2Stage,
    shcrReductionAuthProg1Key, shcrReductionAuthProg, Comp.eval, Expr.eval, Env.get, Expr.v0,
    pure_bind]
  rw [compRename_eval _ (fun {a} => dropShadow1) _ _ (dropShadow1_get s' (.cons bOut (.cons y .nil))),
    mapComp_tlAuthPrim_eval, mapComp_tlAuthPrim_eval]
  have := hInv.counter_inv.on_le
  exact congrArg _ (shcrExtractC_fuel_eq S b .vz .vz _ (shcrShadow_proj_bounds hInv.shadow_ok).2.2.2.2
    (by
      dsimp [AuthKindFuels.ofBudget]
      omega))

end StageHelpers

/-! ## 3. Single-pass `HsSim` and compositional renaming lemmas -/

private def twoVarRen {A β : PT} {Δ : List PT} (vA : Var Δ A) (vB : Var Δ β) :
    ∀ {t}, Var [A, β] t → Var Δ t
  | _, .zero => vA
  | _, .succ .zero => vB

private def threeVarRen {A β C : PT} {Δ : List PT}
    (vA : Var Δ A) (vB : Var Δ β) (vC : Var Δ C) : ∀ {t}, Var [A, β, C] t → Var Δ t
  | _, .zero => vA
  | _, .succ .zero => vB
  | _, .succ (.succ .zero) => vC

private theorem twoVarRen_eval {A β R : PT} {Δ : List PT} (c0 : CP [A, β] R)
    (vA : Var Δ A) (vB : Var Δ β) {c : CP Δ R} (env : Env Δ)
    (hc : compRename (twoVarRen vA vB) c0 = c) :
    c.eval env = c0.eval (.cons (env.get vA) (.cons (env.get vB) .nil)) := by
  rw [← hc]
  exact compRename_eval c0 _ _ env fun
    | .zero | .succ .zero => rfl

private theorem roCache_lookup_sim {K Q : ℕ} {Γ : List PT} {keyT valT : PT} [BEq keyT.denote]
    (lE : E Γ (.list (.prod keyT valT))) (p : Var (.prod keyT valT :: Γ) (.prod keyT valT) → E _ .bool)
    (kn : CP Γ (.prod valT (.list (.prod keyT valT))))
    (eHit : Var (.prod keyT valT :: Γ) (.prod keyT valT) → E _ (.prod valT (.list (.prod keyT valT))))
    (ρ : Env Γ) (k : keyT.denote) (hK : (lE.eval ρ).length ≤ K) (hQ : (lE.eval ρ).length ≤ Q)
    (hFind : (eFind Q lE p).eval ρ = (lE.eval ρ).find? (fun e => e.1 == k))
    (hHit : ∀ e, ((eHit .zero).eval (.cons e ρ)).2 = lE.eval ρ)
    (hNone : (lE.eval ρ).find? (fun e => e.1 == k) = none →
      ∀ out ∈ support (kn.eval ρ), CacheStepAtMostOne (lE.eval ρ) out.2) :
    HsSim (caseOptV (eFind K lE p) kn fun e => .ret (eHit e))
      (caseOptV (eFind Q lE p) kn fun e => .ret (eHit e)) ρ
      (fun out => CacheStepAtMostOne (lE.eval ρ) out.2) := by
  rw [HsSim, hs_caseOptV_eval, hs_caseOptV_eval, hs_eFind_eq K Q lE p ρ hK hQ, hFind]
  cases hopt : (lE.eval ρ).find? (fun e => e.1 == k)
  · exact ⟨rfl, hNone hopt⟩
  · exact hs_sim_ret rfl ((hHit _).symm ▸ CacheStepAtMostOne.refl _)

private theorem hkdfOrRoC_sim (K Q : ℕ) (useRo : Bool) {Γ Δ : List PT}
    (st : Var Γ authStateTy) [h : Ext Γ Δ] (sec : E Δ (B 192)) (env : Env Δ)
    (hK : (valRoCache (env.get (h.wk st))).length ≤ K)
    (hQ : (valRoCache (env.get (h.wk st))).length ≤ Q) :
    HsSim (hkdfOrRoC K useRo st sec) (hkdfOrRoC Q useRo st sec) env
      (fun out => CacheStepAtMostOne (valRoCache (env.get (h.wk st))) out.2) := by
  unfold hkdfOrRoC
  refine hs_sim_letV rfl fun _ hk => ?_
  cases useRo
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact hs_sim_bindV_refl fun _ _ => hs_sim_ret rfl (CacheStepAtMostOne.refl _)
  · simp only [↓reduceIte]
    subst hk
    exact roCache_lookup_sim (stRo (v st)) _ _ _ _ (sec.eval env) hK hQ
      (by
        change List.find? _ ((valRoCache (env.get (h.wk st))).take Q) = _
        rw [List.take_of_length_le hQ]
        rfl)
      (fun _ => rfl) fun hopt _ hout => by
        simp only [hs_bindV_eval, Comp.eval, Expr.eval, support_bind, Set.mem_iUnion, support_pure,
          Set.mem_singleton_iff] at hout
        rcases hout with ⟨dk, _, rfl⟩
        exact Or.inr ⟨sec.eval env, dk, Option.isNone_iff_eq_none.mpr hopt, rfl⟩

private theorem rootRoC_hs_sim (K Q : ℕ) {Γ Δ : List PT}
    (st : Var Γ authStateTy) [h : Ext Γ Δ] (rk dh : E Δ (B 32)) (env : Env Δ)
    (hK : (valRootRoCache (env.get (h.wk st))).length ≤ K)
    (hQ : (valRootRoCache (env.get (h.wk st))).length ≤ Q) :
    HsSim (rootRoC K st rk dh) (rootRoC Q st rk dh) env
      (fun out => CacheStepAtMostOne (valRootRoCache (env.get (h.wk st))) out.2) := by
  unfold rootRoC
  refine hs_sim_letV rfl fun _ hk => ?_
  subst hk
  exact roCache_lookup_sim (stRoot (v st)) _ _ _ _ ((rk.eval env, dh.eval env) : (Ty.prod (B 32) (B 32)).denote)
    hK hQ
    (by
      change List.find? _ ((valRootRoCache (env.get (h.wk st))).take Q) = _
      rw [List.take_of_length_le hQ]
      exact pair32_find?_beq_eq _ _ _)
    (fun _ => rfl) fun hopt _ hout => by
      simp only [hs_bindV_eval, Comp.eval, Expr.eval, Expr.listCons, support_bind, Set.mem_iUnion,
        support_pure, Set.mem_singleton_iff] at hout
      rcases hout with ⟨rk1, _, ck1, _, rfl⟩
      exact Or.inr ⟨(rk.eval env, dh.eval env), (rk1, ck1), Option.isNone_iff_eq_none.mpr hopt, rfl⟩

private theorem koskSenderOkC_hs_fuel_eq (S : Setup) (b : QueryBudget) {n : ℕ} {Γ Δ : List PT}
    (st : Var Γ authStateTy) [h : Ext Γ Δ] (ik : E Δ (B 32)) (env : Env Δ)
    (hb : AuthBaseValOnlineBounded n (env.get (h.wk st))) (hn : n ≤ kOn S b) :
    (koskSenderOkC S (kOn S b) st ik).eval env = (koskSenderOkC S b.q_total st ik).eval env := by
  unfold koskSenderOkC
  exact (hs_sim_letV (P₂ := fun _ => True) rfl fun x _ =>
    hs_sim_bindV_eq (findHonestC_fuel_eq S b st _ (.cons x env) hb hn) fun _ _ =>
    hs_sim_bindV_eq (hs_sim_bindV_refl (P₂ := fun _ => True) fun p _ => hs_sim_ret
      (hs_eAny_on S b _ _ (.cons p _) (Nat.le_trans hb.advKeys_le hn)) trivial).1
      fun _ _ => hs_sim_ret rfl trivial).1

private theorem shcrFinC_sim {n : ℕ} {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (s : Var Γ₁ shcrStTy) (sid : E Δ sessionIdTy) (pqspkPk : E Δ (B 1568)) (sc : Var Γ₂ scTy)
    (out : Var Γ₃ (.prod authRespTy (.opt authStateTy)))
    [h₁ : Ext Γ₁ Δ] [Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ] (env : Env Δ)
    (hb : AuthBaseValOnlineBounded n (env.get (h₁.wk s)).1)
    (hIR : (env.get (h₁.wk s)).2.2.2.2.2.1.length ≤ n)
    (hRR : (env.get (h₁.wk s)).2.2.2.2.2.2.1.length ≤ n)
    (hFin : match (env.get (h₃.wk out)).2 with
      | none => True
      | some b' => BaseStepOk n (env.get (h₁.wk s)).1 b') :
    HsSim (shcrFinC s sid pqspkPk sc out) (shcrFinC s sid pqspkPk sc out) env
      (fun y => ShcrStepOk n (env.get (h₁.wk s)) y.2) := by
  refine ⟨rfl, fun y hy => ?_⟩
  unfold shcrFinC at hy
  rw [hs_letV_eval, hs_caseOptV_eval] at hy
  simp only [v, Comp.eval, Expr.eval, ext_step_wk, ext_refl_wk, env_cons_get_succ,
    env_cons_get_zero] at hy ⊢
  cases hopt : (env.get (h₃.wk out)).2
  all_goals rw [hopt, support_pure, Set.mem_singleton_iff] at hy
  · exact hy ▸ ShcrStepOk.refl hb hIR hRR
  · rw [hopt] at hFin
    exact hy ▸ ⟨hFin, Nat.succ_le_succ hIR, Nat.le_succ_of_le hRR⟩

section CompRenameLemmas

private theorem cr_bindV {Δ₁ Δ₂ : List PT} {σ τ : PT} (r : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    {m₁ : CP Δ₁ σ} {m₂ : CP Δ₂ σ} {k₁ : Var (σ :: Δ₁) σ → CP (σ :: Δ₁) τ}
    {k₂ : Var (σ :: Δ₂) σ → CP (σ :: Δ₂) τ}
    (hm : compRename r m₁ = m₂) (hk : compRename (liftRen r) (k₁ .zero) = k₂ .zero) :
    compRename r (bindV m₁ k₁) = bindV m₂ k₂ := congr (congrArg Comp.bind hm) hk

private theorem cr_letV {Δ₁ Δ₂ : List PT} {σ τ : PT} (r : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    {e₁ : E Δ₁ σ} {e₂ : E Δ₂ σ} {k₁ : Var (σ :: Δ₁) σ → CP (σ :: Δ₁) τ}
    {k₂ : Var (σ :: Δ₂) σ → CP (σ :: Δ₂) τ}
    (he : exprRename r e₁ = e₂) (hk : compRename (liftRen r) (k₁ .zero) = k₂ .zero) :
    compRename r (letV e₁ k₁) = letV e₂ k₂ :=
  congr (congrArg Comp.bind (congrArg Comp.ret he)) hk

private theorem cr_ret {Δ₁ Δ₂ : List PT} {τ : PT} (r : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    {e₁ : E Δ₁ τ} {e₂ : E Δ₂ τ} (he : exprRename r e₁ = e₂) :
    compRename r (Comp.ret e₁ : CP Δ₁ τ) = Comp.ret e₂ := congrArg Comp.ret he

private theorem cr_iteC {Δ₁ Δ₂ : List PT} {τ : PT} (r : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    {b₁ : E Δ₁ .bool} {b₂ : E Δ₂ .bool} {t₁ f₁ : CP Δ₁ τ} {t₂ f₂ : CP Δ₂ τ}
    (hb : exprRename r b₁ = b₂) (ht : compRename r t₁ = t₂) (hf : compRename r f₁ = f₂) :
    compRename r (.iteC b₁ t₁ f₁) = .iteC b₂ t₂ f₂ := by
  simp only [Comp.iteC, compRename, hb, ht, hf]

private theorem cr_caseOptV {Δ₁ Δ₂ : List PT} {σ τ : PT} (r : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    {o₁ : E Δ₁ (.opt σ)} {o₂ : E Δ₂ (.opt σ)} {n₁ : CP Δ₁ τ} {n₂ : CP Δ₂ τ}
    {s₁ : Var (σ :: Δ₁) σ → CP (σ :: Δ₁) τ} {s₂ : Var (σ :: Δ₂) σ → CP (σ :: Δ₂) τ}
    (ho : exprRename r o₁ = o₂) (hn : compRename r n₁ = n₂)
    (hs : compRename (liftRen r) (s₁ .zero) = s₂ .zero) :
    compRename r (caseOptV o₁ n₁ s₁) = caseOptV o₂ n₂ s₂ := by
  simp only [caseOptV, Comp.caseOptC, compRename, ho, hn, hs]

private theorem cr_onBase {Γ₁ Δ₁ Δ₂ : List PT} [h₁ : Ext Γ₁ Δ₁] (r : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    (s : Var Γ₁ shcrStTy)
    {f₁ : Var (authStateTy :: Δ₁) authStateTy → CP (authStateTy :: Δ₁) RS}
    {f₂ : Var (authStateTy :: Δ₂) authStateTy → CP (authStateTy :: Δ₂) RS}
    (hf : compRename (liftRen r) (f₁ .zero) = f₂ .zero) :
    compRename r (onBase s f₁) = onBase (Γ₁ := Δ₂) (Δ := Δ₂) (r (h₁.wk s)) f₂ :=
  cr_bindV r (cr_letV r rfl hf) rfl

private theorem er_rs {Δ₁ Δ₂ : List PT} (r : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    {a₁ : E Δ₁ authRespTy} {a₂ : E Δ₂ authRespTy} {b₁ : E Δ₁ authStateTy} {b₂ : E Δ₂ authStateTy}
    (ha : exprRename r a₁ = a₂) (hb : exprRename r b₁ = b₂) :
    exprRename r (rs a₁ b₁) = rs a₂ b₂ := congr (congrArg Expr.pair ha) hb

private theorem er_stUpd {Δ₁ Δ₂ : List PT} (r : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    (e : E Δ₁ authStateTy)
    (secb : E Δ₁ .bool) (hasWon : E Δ₁ .bool) (prin : E Δ₁ _) (spks : E Δ₁ _)
    (opks : E Δ₁ _) (sess : E Δ₁ _) (usedS : E Δ₁ _) (usedO : E Δ₁ _)
    (usedN : E Δ₁ _) (kyb : E Δ₁ _) (soe : E Δ₁ _) (sne : E Δ₁ _)
    (roe : E Δ₁ _) (rne : E Δ₁ _) (ro : E Δ₁ _) (root : E Δ₁ _) (adv : E Δ₁ _) :
    exprRename r (stUpd e secb hasWon prin spks opks sess usedS usedO usedN kyb soe sne roe rne ro root adv) =
      stUpd (exprRename r e) (exprRename r secb) (exprRename r hasWon) (exprRename r prin)
        (exprRename r spks) (exprRename r opks) (exprRename r sess) (exprRename r usedS)
        (exprRename r usedO) (exprRename r usedN) (exprRename r kyb) (exprRename r soe)
        (exprRename r sne) (exprRename r roe) (exprRename r rne) (exprRename r ro)
        (exprRename r root) (exprRename r adv) := rfl

variable (S : Setup) (K : ℕ) {Γ₁ Γ₂ Γ₃ Γ₄ Δ₁ Δ₂ : List PT}
variable [h₁ : Ext Γ₁ Δ₁] [h₂ : Ext Γ₂ Δ₁] [h₃ : Ext Γ₃ Δ₁] [h₄ : Ext Γ₄ Δ₁]
variable (r : ∀ {t}, Var Δ₁ t → Var Δ₂ t)

private theorem compRename_findHonestC (st : Var Γ₁ authStateTy) (ik : E Δ₁ (B 32)) :
    compRename r (findHonestC S K st ik) =
      findHonestC S K (Γ := Δ₂) (Δ := Δ₂) (r (h₁.wk st)) (exprRename r ik) := rfl

private theorem compRename_isAdvRegC (st : Var Γ₁ authStateTy) (pk : E Δ₁ (B 32)) :
    compRename r (isAdvRegC K st pk) =
      isAdvRegC K (Γ := Δ₂) (Δ := Δ₂) (r (h₁.wk st)) (exprRename r pk) := rfl

private theorem compRename_isGameSpkC (st : Var Γ₁ authStateTy) (pk : E Δ₁ (B 32)) :
    compRename r (isGameSpkC S K st pk) =
      isGameSpkC S K (Γ := Δ₂) (Δ := Δ₂) (r (h₁.wk st)) (exprRename r pk) := rfl

private theorem compRename_isGameOpkC (st : Var Γ₁ authStateTy) (pk : E Δ₁ (B 32)) :
    compRename r (isGameOpkC S K st pk) =
      isGameOpkC S K (Γ := Δ₂) (Δ := Δ₂) (r (h₁.wk st)) (exprRename r pk) := rfl

private theorem compRename_koskBundleOkC (st : Var Γ₁ authStateTy) (bu : Var Γ₂ _) :
    compRename r (koskBundleOkC S K st bu) =
      koskBundleOkC S K (Γ₁ := Δ₂) (Γ₂ := Δ₂) (Δ := Δ₂) (r (h₁.wk st)) (r (h₂.wk bu)) :=
  cr_bindV r (compRename_findHonestC S K r st _) <| cr_bindV _ (compRename_isAdvRegC K _ st _) <|
  cr_bindV _ (compRename_isGameSpkC S K _ st _) <| cr_bindV _ (compRename_isAdvRegC K _ st _) <|
  cr_caseOptV _ rfl rfl (cr_bindV _ (compRename_isGameOpkC S K _ st _) <|
    cr_bindV _ (compRename_isAdvRegC K _ st _) rfl)

private theorem compRename_koskSenderOkC (st : Var Γ₁ authStateTy) (ik : E Δ₁ (B 32)) :
    compRename r (koskSenderOkC S K st ik) =
      koskSenderOkC S K (Γ := Δ₂) (Δ := Δ₂) (r (h₁.wk st)) (exprRename r ik) :=
  cr_letV r rfl <| cr_bindV _ (compRename_findHonestC S K _ st _) <|
    cr_bindV _ (compRename_isAdvRegC K _ st _) rfl

private theorem compRename_resolveSigPkC (st : Var Γ₁ authStateTy) (ik : E Δ₁ (B 32)) :
    compRename r (resolveSigPkC S K st ik) =
      resolveSigPkC S K (Γ := Δ₂) (Δ := Δ₂) (r (h₁.wk st)) (exprRename r ik) :=
  cr_letV r rfl <| cr_bindV _ (compRename_findHonestC S K _ st _) rfl

private theorem compRename_checkSigsC (st : Var Γ₁ authStateTy) (bu : Var Γ₂ _) :
    compRename r (checkSigsC S K st bu) =
      checkSigsC S K (Γ₁ := Δ₂) (Γ₂ := Δ₂) (Δ := Δ₂) (r (h₁.wk st)) (r (h₂.wk bu)) :=
  cr_bindV r (compRename_resolveSigPkC S K r st _) <| cr_bindV _ rfl <| cr_bindV _ rfl rfl

private theorem compRename_hkdfOrRoC (useRo : Bool) (st : Var Γ₁ authStateTy) (sec : E Δ₁ (B 192)) :
    compRename r (hkdfOrRoC K useRo st sec) =
      hkdfOrRoC K useRo (Γ := Δ₂) (Δ := Δ₂) (r (h₁.wk st)) (exprRename r sec) := by
  cases useRo
  all_goals rfl

private theorem compRename_rootRoC (st : Var Γ₁ authStateTy) (rk dh : E Δ₁ (B 32)) :
    compRename r (rootRoC K st rk dh) =
      rootRoC K (Γ := Δ₂) (Δ := Δ₂) (r (h₁.wk st)) (exprRename r rk) (exprRename r dh) := rfl

private theorem compRename_preCheckC (opk : Bool) (st : Var Γ₁ authStateTy) (x : Var Γ₂ sendQTy) :
    compRename r (preCheckC S K opk st x) =
      preCheckC S K opk (Γ₁ := Δ₂) (Γ₂ := Δ₂) (Δ := Δ₂) (r (h₁.wk st)) (r (h₂.wk x)) := by
  unfold preCheckC
  refine cr_letV r rfl <| cr_letV _ rfl <| cr_letV _ rfl <| cr_letV _ (by cases opk <;> rfl) <|
    cr_iteC _ rfl rfl <| cr_iteC _ rfl rfl <| cr_caseOptV _ rfl rfl <|
    cr_bindV _ (compRename_findHonestC S K _ st _) <| cr_letV _ rfl <| cr_iteC _ rfl rfl <|
    cr_bindV _ (compRename_koskBundleOkC S K _ st _) <| cr_iteC _ rfl rfl rfl

private theorem compRename_finishC (st : Var Γ₁ authStateTy) (d : Var Γ₂ pauseTy)
    (ks : Var Γ₃ ksTy) (sc : Var Γ₄ scTy) :
    compRename r (finishC K st d ks sc) =
      finishC K (Γ₁ := Δ₂) (Γ₂ := Δ₂) (Γ₃ := Δ₂) (Γ₄ := Δ₂) (Δ := Δ₂)
        (r (h₁.wk st)) (r (h₂.wk d)) (r (h₃.wk ks)) (r (h₄.wk sc)) := by
  unfold finishC
  exact cr_letV r rfl <| cr_letV _ rfl <| cr_letV _ rfl <| cr_letV _ rfl <| cr_letV _ rfl <|
    cr_letV _ rfl <| cr_letV _ rfl <| cr_letV _ rfl <| cr_letV _ rfl <| cr_letV _ rfl <|
    cr_letV _ rfl <| cr_bindV _ rfl <| cr_bindV _ rfl <| cr_bindV _ rfl <| cr_bindV _ rfl <|
    cr_bindV _ rfl <| cr_bindV _ (compRename_hkdfOrRoC K _ true st _) <| cr_bindV _ rfl <|
    cr_bindV _ rfl <| cr_bindV _ (compRename_rootRoC K _ st _ _) rfl

private theorem compRename_recvTailC (opk : Bool) (st : Var Γ₁ authStateTy)
    (x : Var Γ₂ recvQTy) (kE : Var Γ₃ principalEntryTy) (bE : Var Γ₄ spkBundleEntryTy)
    (oSk? : E Δ₁ (.opt (B 32))) :
    compRename r (recvTailC S K opk st x kE bE oSk?) =
      recvTailC S K opk (Γ₁ := Δ₂) (Γ₂ := Δ₂) (Γ₃ := Δ₂) (Γ₄ := Δ₂) (Δ := Δ₂)
        (r (h₁.wk st)) (r (h₂.wk x)) (r (h₃.wk kE)) (r (h₄.wk bE)) (exprRename r oSk?) := by
  cases opk
  all_goals rfl

private theorem compRename_recvB (opk : Bool) (st : Var Γ₁ authStateTy) (x : Var Γ₂ recvQTy) :
    compRename r (recvB S K opk st x) =
      recvB S K opk (Γ₁ := Δ₂) (Γ₂ := Δ₂) (Δ := Δ₂) (r (h₁.wk st)) (r (h₂.wk x)) := by
  unfold recvB
  refine cr_letV r rfl <| cr_letV _ rfl <| cr_letV _ rfl <|
    cr_iteC _ (by cases opk <;> rfl) rfl <| cr_iteC _ (by cases opk <;> rfl) rfl <|
    cr_bindV _ (compRename_koskSenderOkC S K _ st _) <| cr_iteC _ rfl rfl <|
    cr_caseOptV _ rfl rfl <| cr_caseOptV _ rfl rfl <| cr_letV _ rfl <| cr_letV _ rfl ?_
  cases opk
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact compRename_recvTailC S K _ false st x _ _ _
  · simp only [↓reduceIte]
    exact cr_caseOptV _ rfl rfl <| cr_iteC _ rfl rfl <| compRename_recvTailC S K _ true st x _ _ _

private theorem compRename_tryPauseC (opk : Bool) (s : Var Γ₁ shcrStTy) (x : Var Γ₂ sendQTy) :
    compRename r (tryPauseC S K opk s x) =
      tryPauseC S K opk (Γ₁ := Δ₂) (Γ₂ := Δ₂) (Δ := Δ₂) (r (h₁.wk s)) (r (h₂.wk x)) := by
  unfold tryPauseC
  exact cr_iteC r (by cases opk <;> rfl) rfl <| cr_letV _ rfl <|
    cr_bindV _ (compRename_preCheckC S K _ opk _ x) <| cr_caseOptV _ rfl rfl <|
    cr_letV _ rfl <| cr_bindV _ (compRename_checkSigsC S K _ _ _) rfl

private theorem compRename_shcrSendC (opk : Bool) (s : Var Γ₁ shcrStTy) (x : Var Γ₂ sendQTy) :
    compRename r (shcrSendC S K opk s x) =
      shcrSendC S K opk (Γ₁ := Δ₂) (Γ₂ := Δ₂) (Δ := Δ₂) (r (h₁.wk s)) (r (h₂.wk x)) := by
  unfold shcrSendC
  exact cr_iteC r (by cases opk <;> rfl) rfl <| cr_letV _ rfl <|
    cr_bindV _ (compRename_preCheckC S K _ opk _ x) <| cr_caseOptV _ rfl rfl <|
    cr_bindV _ rfl <| cr_bindV _ rfl <| cr_bindV _ rfl <| cr_bindV _ rfl <| cr_letV _ rfl <|
    cr_bindV _ (compRename_checkSigsC S K _ _ _) <| cr_iteC _ rfl rfl <| cr_bindV _ rfl <|
    cr_caseOptV _ rfl rfl <| cr_letV _ rfl <| cr_bindV _ (compRename_finishC K _ _ _ _ _) rfl

private theorem compRename_shcrAcceptB (opk : Bool) (s : Var Γ₁ shcrStTy) (x : Var Γ₂ recvQTy) :
    compRename r (shcrAcceptB S K opk s x) =
      shcrAcceptB S K opk (Γ₁ := Δ₂) (Γ₂ := Δ₂) (Δ := Δ₂) (r (h₁.wk s)) (r (h₂.wk x)) := by
  unfold shcrAcceptB
  exact cr_bindV r (cr_onBase r s (compRename_recvB S K _ opk _ x)) rfl

private theorem compRename_genSpkB (st : Var Γ₁ authStateTy) (x : Var Γ₂ (.prod .nat .nat)) :
    compRename r (genSpkB K st x) =
      genSpkB K (Γ₁ := Δ₂) (Γ₂ := Δ₂) (Δ := Δ₂) (r (h₁.wk st)) (r (h₂.wk x)) := by
  unfold genSpkB
  exact cr_iteC r rfl rfl <| cr_caseOptV r rfl rfl <| cr_bindV _ rfl <| cr_bindV _ rfl <|
    cr_bindV _ rfl <| cr_bindV _ rfl <| cr_bindV _ rfl <| cr_bindV _ rfl <|
    cr_bindV _ rfl <| cr_bindV _ rfl <|
    cr_ret _ (er_rs _ rfl (er_stUpd _ (v st) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))

private theorem compRename_shcrGenSpkB (s : Var Γ₁ shcrStTy) (x : Var Γ₂ (.prod .nat .nat)) :
    compRename r (shcrGenSpkB S K s x) =
      shcrGenSpkB S K (Γ₁ := Δ₂) (Γ₂ := Δ₂) (Δ := Δ₂) (r (h₁.wk s)) (r (h₂.wk x)) := by
  unfold shcrGenSpkB
  exact cr_caseOptV r rfl (cr_onBase r s (compRename_genSpkB K _ _ x)) <|
    cr_iteC _ rfl (cr_onBase _ s (compRename_genSpkB K _ _ x)) <|
    cr_iteC _ rfl rfl <| cr_caseOptV _ rfl rfl <|
    cr_bindV _ rfl <| cr_bindV _ rfl <| cr_bindV _ rfl <| cr_bindV _ rfl <| cr_bindV _ rfl <|
    cr_bindV _ rfl rfl

private theorem compRename_shcrResumeC {Γ₁' Γ₂' Γ₃' : List PT}
    [h₁' : Ext Γ₁' Δ₂] [h₂' : Ext Γ₂' Δ₂] [h₃' : Ext Γ₃' Δ₂]
    (sc : Var Γ₁ scTy) (d : Var Γ₂ pauseTy) (s : Var Γ₃ shcrStTy)
    (sc' : Var Γ₁' scTy) (d' : Var Γ₂' pauseTy) (s' : Var Γ₃' shcrStTy)
    (hsc : r (h₁.wk sc) = h₁'.wk sc') (hd : r (h₂.wk d) = h₂'.wk d')
    (hs : r (h₃.wk s) = h₃'.wk s') :
    compRename r (shcrResumeC K sc d s) = shcrResumeC K (Δ := Δ₂) sc' d' s' := by
  have hFlat : shcrResumeC K (Γ₁ := Δ₂) (Γ₂ := Δ₂) (Γ₃ := Δ₂) (Δ := Δ₂)
      (r (h₁.wk sc)) (r (h₂.wk d)) (r (h₃.wk s)) = shcrResumeC K (Δ := Δ₂) sc' d' s' := by
    rw [hsc, hd, hs]; rfl
  rw [← hFlat]
  unfold shcrResumeC
  exact cr_letV r rfl <| cr_bindV _ rfl <| cr_bindV _ rfl <| cr_bindV _ rfl <|
    cr_letV _ rfl <| cr_bindV _ (compRename_finishC K _ _ d _ sc) rfl

private theorem compRename_initPrin1KeyB {Γ₁' Γ₂' : List PT} [h₁' : Ext Γ₁' Δ₂] [h₂' : Ext Γ₂' Δ₂]
    (st : Var Γ₁ authStateTy) (u : Var Γ₂ .nat)
    (st' : Var Γ₁' authStateTy) (u' : Var Γ₂' .nat)
    (hst : r (h₁.wk st) = h₁'.wk st') (hu : r (h₂.wk u) = h₂'.wk u') :
    compRename r (initPrin1KeyB K st u) = initPrin1KeyB K (Δ := Δ₂) st' u' := by
  have hFlat : initPrin1KeyB K (Γ₁ := Δ₂) (Γ₂ := Δ₂) (Δ := Δ₂) (r (h₁.wk st)) (r (h₂.wk u)) =
      initPrin1KeyB K (Δ := Δ₂) st' u' := by rw [hst, hu]; rfl
  rw [← hFlat]
  unfold initPrin1KeyB
  exact cr_iteC r rfl rfl <| cr_bindV r rfl <| cr_bindV _ rfl <|
    cr_ret _ (er_rs _ rfl (er_stUpd _ (v st) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))

private theorem compRename_corruptB {Γ₁' Γ₂' : List PT} [h₁' : Ext Γ₁' Δ₂] [h₂' : Ext Γ₂' Δ₂]
    (st : Var Γ₁ authStateTy) (u : Var Γ₂ .nat)
    (st' : Var Γ₁' authStateTy) (u' : Var Γ₂' .nat)
    (hst : r (h₁.wk st) = h₁'.wk st') (hu : r (h₂.wk u) = h₂'.wk u') :
    compRename r (corruptB K st u) = corruptB K (Δ := Δ₂) st' u' := by
  have hFlat : corruptB K (Γ₁ := Δ₂) (Γ₂ := Δ₂) (Δ := Δ₂) (r (h₁.wk st)) (r (h₂.wk u)) =
      corruptB K (Δ := Δ₂) st' u' := by rw [hst, hu]; rfl
  rw [← hFlat]
  unfold corruptB
  exact cr_caseOptV r rfl rfl <|
    cr_ret _ (er_rs _ rfl (er_stUpd _ (v st) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))

private theorem compRename_genOpkB {Γ₁' Γ₂' : List PT} [h₁' : Ext Γ₁' Δ₂] [h₂' : Ext Γ₂' Δ₂]
    (st : Var Γ₁ authStateTy) (x : Var Γ₂ (.prod .nat (.prod .nat .nat)))
    (st' : Var Γ₁' authStateTy) (x' : Var Γ₂' (.prod .nat (.prod .nat .nat)))
    (hst : r (h₁.wk st) = h₁'.wk st') (hx : r (h₂.wk x) = h₂'.wk x') :
    compRename r (genOpkB K st x) = genOpkB K (Δ := Δ₂) st' x' := by
  have hFlat : genOpkB K (Γ₁ := Δ₂) (Γ₂ := Δ₂) (Δ := Δ₂) (r (h₁.wk st)) (r (h₂.wk x)) =
      genOpkB K (Δ := Δ₂) st' x' := by rw [hst, hx]; rfl
  rw [← hFlat]
  unfold genOpkB
  exact cr_iteC r rfl rfl <| cr_bindV r rfl <| cr_bindV _ rfl <|
    cr_ret _ (er_rs _ rfl (er_stUpd _ (v st) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))

private theorem compRename_registerB {Γ₁' Γ₂' : List PT} [h₁' : Ext Γ₁' Δ₂] [h₂' : Ext Γ₂' Δ₂]
    (st : Var Γ₁ authStateTy) (sk : Var Γ₂ (B 32))
    (st' : Var Γ₁' authStateTy) (sk' : Var Γ₂' (B 32))
    (hst : r (h₁.wk st) = h₁'.wk st') (hsk : r (h₂.wk sk) = h₂'.wk sk') :
    compRename r (registerB st sk) = registerB (Δ := Δ₂) st' sk' := by
  have hFlat : registerB (Γ₁ := Δ₂) (Γ₂ := Δ₂) (Δ := Δ₂) (r (h₁.wk st)) (r (h₂.wk sk)) =
      registerB (Δ := Δ₂) st' sk' := by rw [hst, hsk]; rfl
  rw [← hFlat]
  unfold registerB
  exact cr_iteC r rfl rfl <| cr_bindV r rfl <| cr_bindV _ rfl <|
    cr_ret _ (er_rs _ rfl (er_stUpd _ (v st) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))

private theorem compRename_roB {Γ₁' Γ₂' : List PT} [h₁' : Ext Γ₁' Δ₂] [h₂' : Ext Γ₂' Δ₂]
    (st : Var Γ₁ authStateTy) (sec : Var Γ₂ (B 192))
    (st' : Var Γ₁' authStateTy) (sec' : Var Γ₂' (B 192))
    (hst : r (h₁.wk st) = h₁'.wk st') (hsec : r (h₂.wk sec) = h₂'.wk sec') :
    compRename r (roB K st sec) = roB K (Δ := Δ₂) st' sec' := by
  have hFlat : roB K (Γ₁ := Δ₂) (Γ₂ := Δ₂) (Δ := Δ₂) (r (h₁.wk st)) (r (h₂.wk sec)) =
      roB K (Δ := Δ₂) st' sec' := by rw [hst, hsec]; rfl
  rw [← hFlat]
  exact cr_bindV r (compRename_hkdfOrRoC K r true st _) <|
    cr_ret _ (er_rs _ rfl (er_stUpd _ (v st) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))

private theorem compRename_roRootB {Γ₁' Γ₂' : List PT} [h₁' : Ext Γ₁' Δ₂] [h₂' : Ext Γ₂' Δ₂]
    (st : Var Γ₁ authStateTy) (x : Var Γ₂ (.prod (B 32) (B 32)))
    (st' : Var Γ₁' authStateTy) (x' : Var Γ₂' (.prod (B 32) (B 32)))
    (hst : r (h₁.wk st) = h₁'.wk st') (hx : r (h₂.wk x) = h₂'.wk x') :
    compRename r (roRootB K st x) = roRootB K (Δ := Δ₂) st' x' := by
  have hFlat : roRootB K (Γ₁ := Δ₂) (Γ₂ := Δ₂) (Δ := Δ₂) (r (h₁.wk st)) (r (h₂.wk x)) =
      roRootB K (Δ := Δ₂) st' x' := by rw [hst, hx]; rfl
  rw [← hFlat]
  exact cr_bindV r (compRename_rootRoC K r st _ _) <|
    cr_ret _ (er_rs _ rfl (er_stUpd _ (v st) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))

end CompRenameLemmas

private theorem shcrFinishSendKC_sim (K_on K_ro Q : ℕ) {n : ℕ} {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (st : Var Γ₁ authStateTy) (d : Var Γ₂ pauseTy) (ks : Var Γ₃ ksTy) (sc : Var Γ₄ scTy)
    [h₁ : Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] (env : Env Δ)
    (fc : FuelBnd K_on K_ro Q n (env.get (h₁.wk st))) :
    HsSim (shcrFinishSendKC K_on K_ro st d ks sc) (finishC Q st d ks sc) env
      (fun out => match out.2 with
        | none => True
        | some b' => BaseStepOk n (env.get (h₁.wk st)) b') := by
  unfold shcrFinishSendKC finishC
  iterate 5 refine hs_sim_letV rfl fun _ _ => ?_
  refine hs_sim_letV rfl fun pp _ => ?_
  iterate 5 refine hs_sim_letV rfl fun _ _ => ?_
  iterate 5 refine hs_sim_bindV_refl fun _ _ => ?_
  refine hs_sim_bindV (hkdfOrRoC_sim K_ro Q true st _ _ fc.hRoK fc.hRoQ) fun _ _ hdrStep =>
    hs_sim_bindV_refl fun _ _ => hs_sim_bindV_refl fun _ _ =>
    hs_sim_bindV (rootRoC_hs_sim K_ro Q st _ _ _ fc.hRtK fc.hRtQ) fun _ _ hrkStep => ?_
  iterate 3 refine hs_sim_bindV_refl fun _ _ => ?_
  refine hs_sim_caseOptV_ret rfl trivial fun _ => hs_sim_bindV_refl fun _ _ =>
    hs_sim_letV rfl fun _ _ => hs_sim_bindV_refl fun _ _ => hs_sim_letV rfl fun _ _ =>
    hs_sim_letV (by
        dsimp only [eCaseOpt, Expr.eval]
        cases pp
        · rfl
        · exact Prod.ext
            (hs_eAny_eq K_on Q _ _ _ (Nat.le_trans fc.hb.spkBundles_le fc.hOnK)
              (Nat.le_trans fc.hb.spkBundles_le fc.hOnQ))
            (hs_eAny_eq K_on Q _ _ _ (Nat.le_trans fc.hb.spkBundles_le fc.hOnK)
              (Nat.le_trans fc.hb.spkBundles_le fc.hOnQ)))
      fun _ _ => hs_sim_letV rfl fun _ _ => hs_sim_ret rfl (by
        simp only [Expr.eval, v, ext_step_wk, ext_refl_wk, env_cons_get_succ, env_cons_get_zero]
        exact ⟨{ fc.hb.mono (Nat.le_succ n) with
            sessions_le := Nat.succ_le_succ fc.hb.sessions_le,
            usedSendSessions_le := Nat.succ_le_succ fc.hb.usedSendSessions_le },
          hdrStep, hrkStep⟩)

private theorem stUpd_ro_ok {n : ℕ} {Δ' : List PT} {st0 : authStateTy.denote}
    {stE : E Δ' authStateTy} {roE : E Δ' _} {rtE : E Δ' _} {e : E Δ' authRespTy} {ρ : Env Δ'}
    (hb1 : AuthBaseValOnlineBounded (n + 1) st0) (hSt : stE.eval ρ = st0)
    (hRo : CacheStepAtMostOne (valRoCache st0) (roE.eval ρ))
    (hRt : CacheStepAtMostOne (valRootRoCache st0) (rtE.eval ρ)) :
    BaseStepOk n st0 ((rs e (stUpd stE (ro := roE) (root := rtE))).eval ρ).2 ∧
      ((rs e (stUpd stE (ro := roE) (root := rtE))).eval ρ).2.2.2.2.1 = st0.2.2.2.1 := by
  simp only [rs, stUpd, stMk, Expr.eval, hSt]
  exact ⟨⟨{ hb1 with }, hRo, hRt⟩, trivial⟩

private theorem recvTail_stUpd_sim (S : Setup) (b : QueryBudget) (opk : Bool) {n : ℕ}
    {Δ' : List PT} {st0 : authStateTy.denote} {stE : E Δ' authStateTy} {roE : E Δ' _}
    {rtE : E Δ' _} {kjoE : E Δ' _}
    {kybE : E Δ' (.list (.prod .nat (.prod .u32 (.prod .u32 (B 32)))))}
    {fOpk : Var (_ :: Δ') _ → E (_ :: Δ') _} {respE : E (authStateTy :: Δ') authRespTy}
    {ρ : Env Δ'} (hb : AuthBaseValOnlineBounded n st0) (hOnK : n ≤ kOn S b) (hSt : stE.eval ρ = st0)
    (hRo : CacheStepAtMostOne (valRoCache st0) (roE.eval ρ))
    (hRt : CacheStepAtMostOne (valRootRoCache st0) (rtE.eval ρ))
    (hKyb : (kybE.eval ρ).length ≤ n + 1) :
    let mkSt (K : ℕ) : E Δ' authStateTy := if opk then
      stUpd stE (opks := eMap K (stOpks stE) fOpk) (usedO := .listCons kjoE (stUsedO stE))
        (kyb := kybE) (ro := roE) (root := rtE)
    else
      stUpd stE (usedN := .listCons kjoE (stUsedN stE)) (kyb := kybE) (ro := roE) (root := rtE)
    HsSim (letV (mkSt (kOn S b)) fun st' => .ret (rs respE (v st')))
      (letV (mkSt b.q_total) fun st' => .ret (rs respE (v st'))) ρ
      (fun out => BaseStepOk n st0 out.2 ∧ out.2.2.2.2.1 = st0.2.2.2.1) := by
  have hOpkOn := Nat.le_trans hb.opkEntries_le hOnK
  have hb1 := hb.mono (Nat.le_succ n)
  cases opk
  all_goals
    refine hs_sim_letV (by
        simp only [Bool.false_eq_true, ↓reduceIte, stUpd, stMk, stOpks, stUsedO, eMap,
          Expr.mapBounded, Expr.eval, hSt,
          take_eq_of_length_le hOpkOn (Nat.le_trans hOpkOn (AuthKindFuels.K_on_le_q_total S b))])
      fun _ hst' => hs_sim_ret rfl ?_
    simp only [rs, v, Expr.eval, ext_refl_wk, env_cons_get_zero, hst', Bool.false_eq_true,
      ↓reduceIte, stUpd, stMk, stOpks, stUsedO, stUsedN, hSt]
  · exact ⟨⟨{ hb1 with
      usedRecvNoOPK_le := Nat.succ_le_succ hb.usedRecvNoOPK_le,
      seenKyberBaseKeys_le := hKyb }, hRo, hRt⟩, trivial⟩
  · exact ⟨⟨{ hb1 with
      opkEntries_le := by
        simp only [eMap, Expr.mapBounded, Expr.eval, List.length_map, List.length_take, hSt]
        exact Nat.le_trans (Nat.min_le_right _ _) hb1.opkEntries_le,
      usedRecvOPK_le := Nat.succ_le_succ hb.usedRecvOPK_le,
      seenKyberBaseKeys_le := hKyb }, hRo, hRt⟩, trivial⟩

private theorem recvTailKC_sim (S : Setup) (b : QueryBudget) (opk : Bool) {n : ℕ}
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT} (st : Var Γ₁ authStateTy) (x : Var Γ₂ recvQTy)
    (kE : Var Γ₃ principalEntryTy) (bE : Var Γ₄ spkBundleEntryTy) (oSk? : E Δ (.opt (B 32)))
    [h₁ : Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] (env : Env Δ)
    (fc : FuelBnd (kOn S b) (kRo S b) b.q_total n (env.get (h₁.wk st))) :
    HsSim (recvTailKC S (kOn S b) (kRo S b) opk st x kE bE oSk?)
      (recvTailC S b.q_total opk st x kE bE oSk?) env
      (fun out => BaseStepOk n (env.get (h₁.wk st)) out.2 ∧
        out.2.2.2.2.1 = (env.get (h₁.wk st)).2.2.2.1) := by
  have hKybOn := Nat.le_trans fc.hb.seenKyberBaseKeys_le fc.hOnK
  have hb1 := fc.hb.mono (Nat.le_succ n)
  have hAbort : BaseStepOk n (env.get (h₁.wk st)) (env.get (h₁.wk st)) ∧
      (env.get (h₁.wk st)).2.2.2.1 = (env.get (h₁.wk st)).2.2.2.1 := ⟨BaseStepOk.refl fc.hb, rfl⟩
  unfold recvTailKC recvTailC
  iterate 4 refine hs_sim_letV rfl fun _ _ => ?_
  iterate 2 refine hs_sim_bindV_refl fun _ _ => ?_
  refine hs_sim_letV (by
      simp only [kyberCheckE, eLet2, eLet, eAny, v, Expr.anyBounded, Expr.eval, ext_step_wk,
        ext_refl_wk, env_cons_get_succ, env_cons_get_zero,
        take_eq_of_length_le hKybOn (Nat.le_trans hKybOn (AuthKindFuels.K_on_le_q_total S b))]
      rfl)
    fun kcVal hkc => ?_
  have hkcLen : kcVal.2.length ≤ n + 1 := by
    have hIte : ∀ {α : Type} (c : Bool) (xs : List α) (e : α), xs.length ≤ n →
        ((if c = true then (false, xs) else (true, e :: xs)).2).length ≤ n + 1 := fun c _ _ h => by
      cases c
      · exact Nat.succ_le_succ h
      · exact Nat.le_succ_of_le h
    rw [hkc]
    exact hIte _ _ _ fc.hb.seenKyberBaseKeys_le
  refine hs_sim_ite_ret rfl (by simpa [rs, v, Expr.eval] using hAbort) (hs_sim_bindV_refl fun _ _ =>
    hs_sim_caseOptV_ret rfl (by simpa [rs, v, Expr.eval] using hAbort) fun _ => ?_)
  iterate 4 refine hs_sim_bindV_refl fun _ _ => ?_
  refine hs_sim_bindV (hkdfOrRoC_sim _ _ true st _ _ fc.hRoK fc.hRoQ) fun _ _ hdrStep =>
    hs_sim_bindV_refl fun _ _ =>
    hs_sim_bindV (rootRoC_hs_sim _ _ st _ _ _ fc.hRtK fc.hRtQ) fun _ _ hrkStep => ?_
  iterate 3 refine hs_sim_bindV_refl fun _ _ => ?_
  refine hs_sim_caseOptV_ret rfl (stUpd_ro_ok hb1 rfl hdrStep hrkStep) fun _ =>
    hs_sim_bindV_refl fun _ _ => hs_sim_bindV_refl fun _ _ =>
    hs_sim_caseOptV_ret rfl (stUpd_ro_ok hb1 rfl hdrStep hrkStep) fun _ =>
    hs_sim_bindV_eq (findHonestC_fuel_eq S b st _ _ fc.hb fc.hOnK) fun _ _ =>
    recvTail_stUpd_sim S b opk fc.hb fc.hOnK rfl hdrStep hrkStep hkcLen

attribute [local irreducible] shcrFinishSendKC finishC recvTailKC recvTailC

private theorem shcrResumeKC_sim (K_on1 K_ro Q : ℕ) {n : ℕ} {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (sc : Var Γ₁ scTy) (d : Var Γ₂ pauseTy) (s : Var Γ₃ shcrStTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ] (env : Env Δ)
    (fc : ShcrFullCtx K_on1 K_ro Q n (env.get (h₃.wk s))) :
    HsSim (shcrResumeKC K_on1 K_ro sc d s) (shcrResumeC Q sc d s) env
      (fun rVal => ShcrStepOk n (env.get (h₃.wk s)) rVal.2) := by
  unfold shcrResumeKC shcrResumeC
  refine hs_sim_letV rfl fun st hst => ?_
  have hst' : st = (env.get (h₃.wk s)).1 := hst
  iterate 3 refine hs_sim_bindV_refl fun _ _ => ?_
  refine hs_sim_letV rfl fun _ _ =>
    hs_sim_bindV (shcrFinishSendKC_sim K_on1 K_ro Q Var.zero d Var.zero sc _ (hst' ▸ fc.base))
      fun out _ hFin =>
    hs_sim_bindV (shcrFinC_sim s _ _ sc .zero _ fc.base.hb fc.hIR fc.hRR (hst' ▸ hFin))
      fun _ _ hS => hs_sim_ret rfl hS

private abbrev resumeArmCtx : List PT := [scTy, pauseTy, shcrStTy, .prod shcrStTy (.prod pauseTy scTy)]

private def shcrResumeRef (Q : ℕ) : CP [shcrStTy, pauseTy, scTy] SCS :=
  shcrResumeC Q (Γ₁ := [scTy]) (Γ₂ := [pauseTy, scTy]) (Γ₃ := [shcrStTy, pauseTy, scTy])
    (Δ := [shcrStTy, pauseTy, scTy]) .vz .vz .vz

private theorem shcrResumeC_env_eq (Q : ℕ) (sL : shcrStTy.denote) (pL : pauseTy.denote)
    (yL : scTy.denote) :
    (shcrResumeC Q (Γ₁ := resumeArmCtx) (Γ₂ := [pauseTy, shcrStTy, .prod shcrStTy (.prod pauseTy scTy)])
        (Γ₃ := [shcrStTy, .prod shcrStTy (.prod pauseTy scTy)]) (Δ := resumeArmCtx) .zero .zero .zero).eval
        (.cons yL (.cons pL (.cons sL
          (Env.cons (t := .prod shcrStTy (.prod pauseTy scTy)) (sL, (pL, yL)) .nil)))) =
      (shcrResumeRef Q).eval (.cons sL (.cons pL (.cons yL .nil))) := by
  have hc : compRename (threeVarRen (.succ (.succ .zero)) (.succ .zero) .zero) (shcrResumeRef Q) =
      shcrResumeC Q (Γ₁ := resumeArmCtx) (Γ₂ := [pauseTy, shcrStTy, .prod shcrStTy (.prod pauseTy scTy)])
        (Γ₃ := [shcrStTy, .prod shcrStTy (.prod pauseTy scTy)]) (Δ := resumeArmCtx) .zero .zero .zero :=
    compRename_shcrResumeC Q _ .vz .vz .vz .zero .zero .zero rfl rfl rfl
  rw [← hc]
  have hGet {A β C : PT} {Δ' : List PT} {ρ : Env Δ'} {vA : Var Δ' A} {vB : Var Δ' β} {vC : Var Δ' C} :
      ∀ {t} (w : Var [A, β, C] t),
        ρ.get (threeVarRen vA vB vC w) = (Env.cons (ρ.get vA) (.cons (ρ.get vB) (.cons (ρ.get vC) .nil))).get w
    | _, .zero | _, .succ .zero | _, .succ (.succ .zero) => rfl
  exact compRename_eval (shcrResumeRef Q) _ (.cons sL (.cons pL (.cons yL .nil))) _ hGet

/-! ## 4. `resume` -/

private theorem shcr_hResume (S : Setup) (b : QueryBudget) (c : Fin 4 → ℕ)
    (p' : (embedTy pauseTy).denote) (s' : authShcrShadowStTy.denote)
    (y : ((PB 32).prod (PB 1568)).denote)
    (_hc : ∀ j, c j ≤ authSimBounds b j) (hPause : AuthShcrPauseInv S b c p' s') :
    Prod.map id forgetShcr <$>
        (shcrAuth1KeyKindProg S b).resume.eval (.cons s' (.cons p' (.cons y .nil))) =
      (shcrOldAtomicProg S b).resume.eval (.cons (forgetShcr s') (.cons p' (.cons y .nil))) ∧
    ∀ vs' ∈ support
        ((shcrAuth1KeyKindProg S b).resume.eval (.cons s' (.cons p' (.cons y .nil)))),
      AuthShcrInv S b c vs'.2 := by
  have hBnd : (c 0 - 1) + 1 = c 0 ∧ c 0 - 1 ≤ (AuthKindFuels.ofBudget S b).K_on1 ∧
      c 0 - 1 ≤ b.q_total ∧ c 0 - 1 + c 1 ≤ kRo S b ∧ c 0 - 1 + c 2 ≤ kRo S b := by
    obtain ⟨_, _, _, _, _⟩ := hPause.counter_inv
    have := hPause.one_le_on
    dsimp only [kRo, AuthKindFuels.ofBudget]
    omega
  have hSim := shcrResumeKC_sim (AuthKindFuels.ofBudget S b).K_on1 (kRo S b) b.q_total
    (n := c 0 - 1) (Γ₁ := resumeArmCtx)
    (Γ₂ := [pauseTy, shcrStTy, .prod shcrStTy (.prod pauseTy scTy)])
    (Γ₃ := [shcrStTy, .prod shcrStTy (.prod pauseTy scTy)]) .zero .zero .zero
    (.cons (projVal scTy y) (.cons (projVal pauseTy p') (.cons (projVal shcrStTy s'.1)
      (Env.cons (t := .prod shcrStTy (.prod pauseTy scTy))
        (projVal shcrStTy s'.1, (projVal pauseTy p', projVal scTy y)) .nil))))
    (mk_shcrFullCtx hPause.shadow_pre hBnd.2.1 hBnd.2.2.1 hBnd.2.2.2.1 hBnd.2.2.2.2)
  have hEnvEq := shcrResumeC_env_eq b.q_total (projVal shcrStTy s'.1) (projVal pauseTy p') (projVal scTy y)
  obtain ⟨_, hRoLen0, hRtLen0, _, _⟩ := shcrShadow_proj_bounds hPause.shadow_pre
  dsimp only [shcrAuth1KeyKindProg, shcrKindResumeC, AuthCoreKArms.shcrResumeKC]
  rw [show (shcrOldAtomicProg S b).resume.eval (.cons (forgetShcr s') (.cons p' (.cons y .nil))) =
      embedVal SCS <$> (shcrResumeRef b.q_total).eval
        (.cons (projVal shcrStTy s'.1) (.cons (projVal pauseTy p') (.cons (projVal scTy y) .nil))) from
    mapComp_tlAuthPrim_eval (shcrResumeRef b.q_total) (.cons s'.1 (.cons p' (.cons y .nil)))]
  exact sync_shcr_step_ok s' _ (.snd .v1) (.cons s' (.cons p' (.cons y .nil))) _
    hPause.counter_inv hPause.shadow_pre.base_ok.ro_shadow hBnd.1 (by omega) (by omega)
    (fun _ => rfl) (by
      rw [liftAuthPrim1_eval]
      exact congrArg (embedVal SCS <$> ·) (by
        iterate 3 rw [hs_letV_eval]
        exact hSim.1.trans hEnvEq))
    fun rL hrL => hSim.2 rL (hEnvEq.symm ▸ hrL)

/-! ## 5. `recv`, `send`, `genSpk`, `ro`, `roRoot`, and `handlePost` -/

section RecvSendSim

variable (S : Setup) (b : QueryBudget) {Γ₁ Γ₂ Δ : List PT}

private theorem recvKB_sim (opk : Bool) {n : ℕ} (st : Var Γ₁ authStateTy) (x : Var Γ₂ recvQTy)
    [h₁ : Ext Γ₁ Δ] [Ext Γ₂ Δ] (env : Env Δ)
    (fc : FuelBnd (kOn S b) (kRo S b) b.q_total n (env.get (h₁.wk st))) :
    HsSim (recvKB S (kOn S b) (kRo S b) opk st x) (recvB S b.q_total opk st x) env
      (fun out => BaseStepOk n (env.get (h₁.wk st)) out.2 ∧
        out.2.2.2.2.1 = (env.get (h₁.wk st)).2.2.2.1) := by
  have hAb : ∀ {Δ' : List PT} [h' : Ext Γ₁ Δ'] (ρ : Env Δ') (e : E Δ' authRespTy),
      ρ.get (h'.wk st) = env.get (h₁.wk st) →
      BaseStepOk n (env.get (h₁.wk st)) ((rs e (v st)).eval ρ).2 ∧
        ((rs e (v st)).eval ρ).2.2.2.2.1 = (env.get (h₁.wk st)).2.2.2.1 := fun _ _ h =>
    ⟨by simpa only [rs, v, Expr.eval, h] using BaseStepOk.refl fc.hb, by simp only [rs, v, Expr.eval, h]⟩
  unfold recvKB recvB
  iterate 3 refine hs_sim_letV rfl fun _ _ => ?_
  refine hs_sim_ite_ret rfl (hAb _ _ rfl) (hs_sim_ite_ret (by
        cases opk
        · exact hs_eAny_on S b _ _ _ (Nat.le_trans fc.hb.usedRecvNoOPK_le fc.hOnK)
        · exact hs_eAny_on S b _ _ _ (Nat.le_trans fc.hb.usedRecvOPK_le fc.hOnK)) (hAb _ _ rfl)
      (hs_sim_bindV_eq (koskSenderOkC_hs_fuel_eq S b st _ _ fc.hb fc.hOnK)
        fun _ _ => hs_sim_ite_ret rfl (hAb _ _ rfl)
        (hs_sim_caseOptV_ret (hs_eFind_on S b _ _ _ (Nat.le_trans fc.hb.principals_le fc.hOnK))
          (hAb _ _ rfl) fun _ =>
        hs_sim_caseOptV_ret (hs_eFind_on S b _ _ _ (Nat.le_trans fc.hb.spkBundles_le fc.hOnK))
          (hAb _ _ rfl) fun _ => ?_)))
  iterate 2 refine hs_sim_letV rfl fun _ _ => ?_
  cases opk
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact recvTailKC_sim S b false st x _ _ _ _ fc
  · simp only [↓reduceIte]
    exact hs_sim_caseOptV_ret (hs_eFind_on S b _ _ _ (Nat.le_trans fc.hb.opkEntries_le fc.hOnK))
      (hAb _ _ rfl) fun _ => hs_sim_ite_ret rfl (hAb _ _ rfl) (recvTailKC_sim S b true st x _ _ _ _ fc)

attribute [local irreducible] recvKB recvB

private theorem shcrAcceptKB_sim (opk : Bool) {n : ℕ} (s : Var Γ₁ shcrStTy) (x : Var Γ₂ recvQTy)
    [h₁ : Ext Γ₁ Δ] [Ext Γ₂ Δ] (env : Env Δ)
    (fc : ShcrFullCtx (kOn S b) (kRo S b) b.q_total n (env.get (h₁.wk s))) :
    HsSim (shcrAcceptKB S (kOn S b) (kRo S b) opk s x) (shcrAcceptB S b.q_total opk s x) env
      (fun rVal => ShcrStepOk n (env.get (h₁.wk s)) rVal.2) := by
  unfold shcrAcceptKB shcrAcceptB
  refine hs_sim_bindV (hs_sim_onBase s (recvKB_sim S b opk (Γ₁ := authStateTy :: Δ) .zero x _ fc.base)
      (P' := fun r => BaseStepOk n (env.get (h₁.wk s)).1 r.2.1 ∧
        r.2.1.2.2.2.1 = (env.get (h₁.wk s)).1.2.2.2.1 ∧
        r.2.2.2.2.2.2.1 = (env.get (h₁.wk s)).2.2.2.2.2.1 ∧
        r.2.2.2.2.2.2.2.1 = (env.get (h₁.wk s)).2.2.2.2.2.2.1)
      fun _ h => ⟨h.1, h.2, rfl, rfl⟩)
    fun r _ ⟨hB, hSpksEq, hIREq, hRREq⟩ => ?_
  have hRetR : ShcrStepOk n (env.get (h₁.wk s)) r.2 :=
    ⟨hB, hIREq.symm ▸ Nat.le_succ_of_le fc.hIR, hRREq.symm ▸ Nat.le_succ_of_le fc.hRR⟩
  exact hs_sim_letV rfl fun _ _ =>
    hs_sim_caseOptV_ret (hs_eFind_on S b _ _ _ (by
        change r.2.1.2.2.2.1.length ≤ kOn S b
        exact hSpksEq.symm ▸ Nat.le_trans fc.base.hb.spkBundles_le fc.base.hOnK))
      hRetR fun _ => hs_sim_bindV_refl fun _ _ => hs_sim_caseOptV_ret rfl hRetR fun _ =>
      hs_sim_ret rfl (by
        simp only [Expr.eval, v, ext_step_wk, ext_refl_wk, env_cons_get_succ, env_cons_get_zero]
        exact ⟨hB, hIREq.symm ▸ Nat.le_succ_of_le fc.hIR, hRREq.symm ▸ Nat.succ_le_succ fc.hRR⟩)

private theorem tryPauseC_fuel_eq (opk : Bool) {n : ℕ} (s : Var Γ₁ shcrStTy) (x : Var Γ₂ sendQTy)
    [h₁ : Ext Γ₁ Δ] [Ext Γ₂ Δ] (env : Env Δ)
    (hb : AuthBaseValOnlineBounded n (env.get (h₁.wk s)).1) (hn : n ≤ kOn S b) :
    (tryPauseC S (kOn S b) opk s x).eval env = (tryPauseC S b.q_total opk s x).eval env :=
  (hs_sim_ite_ret (P := fun _ => True) rfl trivial (hs_sim_letV rfl fun st hst =>
    hs_sim_bindV_eq (preCheckC_fuel_eq S b opk (Γ₁ := authStateTy :: Δ) .zero x (.cons st env)
      (hst ▸ hb) hn) fun _ _ =>
    hs_sim_caseOptV_ret rfl trivial fun _ => hs_sim_letV rfl fun _ _ =>
    hs_sim_bindV_eq (checkSigsC_fuel_eq S b (Γ₁ := authStateTy :: Δ) .zero .zero _ (hst ▸ hb) hn)
      fun _ _ => hs_sim_ret rfl trivial)).1

private theorem shcrSendKC_sim (opk : Bool) {n : ℕ} (s : Var Γ₁ shcrStTy) (x : Var Γ₂ sendQTy)
    [h₁ : Ext Γ₁ Δ] [Ext Γ₂ Δ] (env : Env Δ)
    (fc : ShcrFullCtx (kOn S b) (kRo S b) b.q_total n (env.get (h₁.wk s))) :
    HsSim (shcrSendKC S (kOn S b) (kRo S b) opk s x) (shcrSendC S b.q_total opk s x) env
      (fun rVal => ShcrStepOk n (env.get (h₁.wk s)) rVal.2) := by
  have hNoop : ShcrStepOk n (env.get (h₁.wk s)) (env.get (h₁.wk s)) :=
    ShcrStepOk.refl fc.base.hb fc.hIR fc.hRR
  unfold shcrSendKC shcrSendC
  refine hs_sim_ite_ret rfl hNoop (hs_sim_letV rfl fun st hst => ?_)
  have hst' : st = (env.get (h₁.wk s)).1 := hst
  refine hs_sim_bindV_eq (preCheckC_fuel_eq S b opk (Γ₁ := authStateTy :: Δ) .zero x
      (.cons st env) (hst' ▸ fc.base.hb) fc.base.hOnK) fun _ _ =>
    hs_sim_caseOptV_ret rfl hNoop fun _ => ?_
  iterate 4 refine hs_sim_bindV_refl fun _ _ => ?_
  exact hs_sim_letV rfl fun _ _ =>
    hs_sim_bindV_eq (checkSigsC_fuel_eq S b (Γ₁ := authStateTy :: Δ) .zero .zero _
      (hst' ▸ fc.base.hb) fc.base.hOnK) fun _ _ =>
    hs_sim_ite_ret rfl hNoop (hs_sim_bindV_refl fun _ _ =>
    hs_sim_caseOptV_ret rfl hNoop fun _ => hs_sim_letV rfl fun _ _ =>
    hs_sim_bindV (shcrFinishSendKC_sim (kOn S b) (kRo S b) b.q_total (Γ₁ := authStateTy :: Δ)
        (Γ₂ := pauseTy :: .opt pauseTy :: authStateTy :: Δ) .zero .zero .zero .zero _
        (hst' ▸ fc.base))
      fun _ _ hFin => shcrFinC_sim s _ _ .zero .zero _ fc.base.hb fc.hIR fc.hRR (hst' ▸ hFin))

end RecvSendSim

section EnvEqLemmas

variable (S : Setup) (K : ℕ) {Γ₁ Δ : List PT}

private theorem tryPauseC_env_eq (opk : Bool) (s : Var Γ₁ shcrStTy)
    [h₁ : Ext Γ₁ (sendQTy :: Δ)] (env : Env (sendQTy :: Δ)) :
    (tryPauseC S K opk s (Var.zero : Var (sendQTy :: Δ) _)).eval env =
      (shcrStep (fun s x => tryPauseC S K opk s x)).eval (shcrEnv (env.get .zero) (env.get (h₁.wk s))) :=
  twoVarRen_eval _ .zero (h₁.wk s) env (compRename_tryPauseC S K _ opk .vz .vz)

private theorem shcrSendC_env_eq (opk : Bool) (s : Var Γ₁ shcrStTy)
    [h₁ : Ext Γ₁ (sendQTy :: Δ)] (env : Env (sendQTy :: Δ)) :
    (shcrSendC S K opk s (Var.zero : Var (sendQTy :: Δ) _)).eval env =
      (shcrStep (fun s x => shcrSendC S K opk s x)).eval (shcrEnv (env.get .zero) (env.get (h₁.wk s))) :=
  twoVarRen_eval _ .zero (h₁.wk s) env (compRename_shcrSendC S K _ opk .vz .vz)

private theorem shcrAcceptB_env_eq (opk : Bool) (s : Var Γ₁ shcrStTy)
    [h₁ : Ext Γ₁ (recvQTy :: Δ)] (env : Env (recvQTy :: Δ)) :
    (shcrAcceptB S K opk s (Var.zero : Var (recvQTy :: Δ) _)).eval env =
      (shcrStep (fun s x => shcrAcceptB S K opk s x)).eval (shcrEnv (env.get .zero) (env.get (h₁.wk s))) :=
  twoVarRen_eval _ .zero (h₁.wk s) env (compRename_shcrAcceptB S K _ opk .vz .vz)

end EnvEqLemmas

attribute [local irreducible] tryPauseC shcrSendC shcrAcceptB

private theorem shcrPost1KeyC_eval_match (S : Setup) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (s : Var Γ₁ shcrStTy) (q : Var Γ₂ authQueryTy) [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ]
    (env : Env Δ) (t : AuthQuery S)
    (hq : env.get (h₂.wk q) = (_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc t) :
    let s0 := env.get (h₁.wk s)
    (shcrPost1KeyC S K s q).eval env =
      match t with
      | .initPrin u => (onBaseStep (fun g x => initPrin1KeyB K g x)).eval (shcrEnv u.val s0)
      | .corruptIK u => (onBaseStep (fun g x => corruptB K g x)).eval (shcrEnv u.val s0)
      | .genSPK u j => (shcrStep (fun s x => shcrGenSpkB S K s x)).eval (shcrEnv (u.val, j.val) s0)
      | .genOPK u j o => (onBaseStep (fun g x => genOpkB K g x)).eval (shcrEnv (u.val, (j.val, o.val)) s0)
      | .sendOPK u i bu m0 m1 =>
        (shcrStep (fun s x => shcrSendC S K true s x)).eval (shcrEnv (u.val, (i.val, (bundleV bu, (m0, m1)))) s0)
      | .sendNoOPK u i bu m0 m1 =>
        (shcrStep (fun s x => shcrSendC S K false s x)).eval (shcrEnv (u.val, (i.val, (bundleV bu, (m0, m1)))) s0)
      | .recvOPK k j o msg =>
        (shcrStep (fun s x => shcrAcceptB S K true s x)).eval (shcrEnv (k.val, (j.val, (o.val, preKeyMsgV msg))) s0)
      | .recvNoOPK k j l msg =>
        (shcrStep (fun s x => shcrAcceptB S K false s x)).eval (shcrEnv (k.val, (j.val, (l.val, preKeyMsgV msg))) s0)
      | .roQuery sec => (onBaseStep (fun g x => roB K g x)).eval (shcrEnv sec s0)
      | .roRootQuery rk dh => (onBaseStep (fun g x => roRootB K g x)).eval (shcrEnv (rk, dh) s0)
      | .revealDhSecrets => pure ((.inl (), s0) : SCS.denote)
      | .registerKey sk => (onBaseStep (fun g x => registerB g x)).eval (shcrEnv sk s0) := by
  have hq' : (v q).eval env = (_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc t := hq
  dsimp only [shcrPost1KeyC]
  cases t with
  | initPrin u =>
    rw [hs_caseSumV_inl_eval _ _ _ hq']
    exact twoVarRen_eval _ .zero (Ext.wk s) _
      (cr_onBase _ .vz (compRename_initPrin1KeyB K _ .zero .vz .zero .zero rfl rfl))
  | corruptIK u =>
    rw [hs_caseSumV_inr_eval _ _ _ hq', hs_caseSumV_inl_eval _ _ _ rfl]
    exact twoVarRen_eval _ .zero (Ext.wk s) _
      (cr_onBase _ .vz (compRename_corruptB K _ .zero .vz .zero .zero rfl rfl))
  | genSPK u j =>
    rw [hs_caseSumV_inr_eval _ _ _ hq', hs_caseSumV_inr_eval _ _ _ rfl, hs_caseSumV_inl_eval _ _ _ rfl]
    exact twoVarRen_eval _ .zero (Ext.wk s) _ (compRename_shcrGenSpkB S K _ .vz .vz)
  | genOPK u j o =>
    rw [hs_caseSumV_inr_eval _ _ _ hq']
    iterate 2 rw [hs_caseSumV_inr_eval _ _ _ rfl]
    rw [hs_caseSumV_inl_eval _ _ _ rfl]
    exact twoVarRen_eval _ .zero (Ext.wk s) _
      (cr_onBase _ .vz (compRename_genOpkB K _ .zero .vz .zero .zero rfl rfl))
  | sendOPK u i bu m0 m1 =>
    rw [hs_caseSumV_inr_eval _ _ _ hq']
    iterate 3 rw [hs_caseSumV_inr_eval _ _ _ rfl]
    rw [hs_caseSumV_inl_eval _ _ _ rfl]
    exact shcrSendC_env_eq S K true s _
  | sendNoOPK u i bu m0 m1 =>
    rw [hs_caseSumV_inr_eval _ _ _ hq']
    iterate 4 rw [hs_caseSumV_inr_eval _ _ _ rfl]
    rw [hs_caseSumV_inl_eval _ _ _ rfl]
    exact shcrSendC_env_eq S K false s _
  | recvOPK k j o msg =>
    rw [hs_caseSumV_inr_eval _ _ _ hq']
    iterate 5 rw [hs_caseSumV_inr_eval _ _ _ rfl]
    rw [hs_caseSumV_inl_eval _ _ _ rfl]
    exact shcrAcceptB_env_eq S K true s _
  | recvNoOPK k j l msg =>
    rw [hs_caseSumV_inr_eval _ _ _ hq']
    iterate 6 rw [hs_caseSumV_inr_eval _ _ _ rfl]
    rw [hs_caseSumV_inl_eval _ _ _ rfl]
    exact shcrAcceptB_env_eq S K false s _
  | roQuery sec =>
    rw [hs_caseSumV_inr_eval _ _ _ hq']
    iterate 7 rw [hs_caseSumV_inr_eval _ _ _ rfl]
    rw [hs_caseSumV_inl_eval _ _ _ rfl]
    exact twoVarRen_eval _ .zero (Ext.wk s) _
      (cr_onBase _ .vz (compRename_roB K _ .zero .vz .zero .zero rfl rfl))
  | roRootQuery rk dh =>
    rw [hs_caseSumV_inr_eval _ _ _ hq']
    iterate 8 rw [hs_caseSumV_inr_eval _ _ _ rfl]
    rw [hs_caseSumV_inl_eval _ _ _ rfl]
    exact twoVarRen_eval _ .zero (Ext.wk s) _
      (cr_onBase _ .vz (compRename_roRootB K _ .zero .vz .zero .zero rfl rfl))
  | revealDhSecrets =>
    rw [hs_caseSumV_inr_eval _ _ _ hq']
    iterate 9 rw [hs_caseSumV_inr_eval _ _ _ rfl]
    rw [hs_caseSumV_inl_eval _ _ _ rfl]
    rfl
  | registerKey sk =>
    rw [hs_caseSumV_inr_eval _ _ _ hq']
    iterate 10 rw [hs_caseSumV_inr_eval _ _ _ rfl]
    exact twoVarRen_eval _ .zero (Ext.wk s) _
      (cr_onBase _ .vz (compRename_registerB _ .zero .vz .zero .zero rfl rfl))

private theorem shcrPost1KeyC_wk_eval (S : Setup) (K : ℕ) (p : (Ty.opt pauseTy).denote)
    (s0 : shcrStTy.denote) (t : AuthQuery S) :
    (shcrPost1KeyC S K (Γ₁ := postCtx) (Γ₂ := [authQueryTy]) (Δ := .opt pauseTy :: postCtx)
        .vz .vz).eval (.cons p (.cons s0
        (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc t : authQueryTy.denote) .nil))) =
      shcrPostOld S K s0 t := by
  dsimp only [shcrPostOld]
  rw [shcrPost1KeyC_eval_match S K _ _ _ t rfl, shcrPost1KeyC_eval_match S K _ _ _ t rfl]
  cases t
  all_goals rfl

private abbrev armCA (S : Setup) (out A : AT) := CA [A, authShcrShadowStTy, (authCodec S).Q] out

private theorem dispatchAuthQ_qenc_eval {S : Setup} {out : AT}
    (s' : authShcrShadowStTy.denote) (t : AuthQuery S)
    (a1 a2 : armCA S out .nat) (a3 : armCA S out (.prod .nat .nat))
    (a4 : armCA S out (.prod .nat (.prod .nat .nat))) (a5 a6 : armCA S out authSendQAtomicTy)
    (a7 a8 : armCA S out authRecvQAtomicTy) (a9 : armCA S out (PB 192))
    (a10 : armCA S out (.prod (PB 32) (PB 32))) (a11 : armCA S out .unit) (a12 : armCA S out (PB 32)) :
    (dispatchAuthQ (Γ := [authShcrShadowStTy, (authCodec S).Q]) (.var (.succ .zero))
        a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12).eval
        (.cons s' (Env.cons (t := (authCodec S).Q) ((authCodec S).qenc t) .nil)) =
      match t with
      | .initPrin u => a1.eval (armEnv (arg := .nat) u.val s' t)
      | .corruptIK u => a2.eval (armEnv (arg := .nat) u.val s' t)
      | .genSPK u j => a3.eval (armEnv (arg := .prod .nat .nat) (u.val, j.val) s' t)
      | .genOPK u j o => a4.eval (armEnv (arg := .prod .nat (.prod .nat .nat)) (u.val, (j.val, o.val)) s' t)
      | .sendOPK u i bu m0 m1 =>
        a5.eval (armEnv (arg := sendQTy) (u.val, (i.val, (bundleV bu, (m0, m1)))) s' t)
      | .sendNoOPK u i bu m0 m1 =>
        a6.eval (armEnv (arg := sendQTy) (u.val, (i.val, (bundleV bu, (m0, m1)))) s' t)
      | .recvOPK k j o msg => a7.eval (armEnv (arg := recvQTy) (k.val, (j.val, (o.val, preKeyMsgV msg))) s' t)
      | .recvNoOPK k j l msg => a8.eval (armEnv (arg := recvQTy) (k.val, (j.val, (l.val, preKeyMsgV msg))) s' t)
      | .roQuery sec => a9.eval (armEnv (arg := B 192) sec s' t)
      | .roRootQuery rk dh => a10.eval (armEnv (arg := .prod (B 32) (B 32)) (rk, dh) s' t)
      | .revealDhSecrets => a11.eval (.cons () (.cons s' (.cons ((authCodec S).qenc t) .nil)))
      | .registerKey sk => a12.eval (armEnv (arg := B 32) sk s' t) := by
  refine Eq.trans (dispatchAuthQ_eval_qenc (Γ := [authShcrShadowStTy, (authCodec S).Q])
    (.var (.succ .zero)) _ t rfl _ _ _ _ _ _ _ _ _ _ _ _) ?_
  cases t with
  | sendOPK _ _ bu _ _ | sendNoOPK _ _ bu _ _ =>
    rcases bu with ⟨_, _, _, _, _ | ⟨_, _⟩, _, _, _⟩
    all_goals rfl
  | recvOPK _ _ _ msg | recvNoOPK _ _ _ msg =>
    rcases msg with ⟨⟨_, _, _, _ | _, _, _⟩, _, _, _⟩
    all_goals rfl
  | _ => rfl

section HandlePostSims

variable (S : Setup) (b : QueryBudget) (c : Fin 4 → ℕ) (s' : authShcrShadowStTy.denote) (t : AuthQuery S)

private theorem shcr_onBase_forget_eq {arg : PT} (xL : arg.denote)
    (refB : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authStateTy → Var Γ₂ arg → CP Δ RS)
    (mBase : OracleComp PrimBaseSpec ((authCodec S).R.denote × (embedTy authStateTy).denote))
    (hLeg : mBase = embedVal RS <$> (baseArgStep refB).eval
      (Env.cons (t := authStateTy) (projVal shcrStTy s'.1).1 (Env.cons (t := arg) xL .nil)))
    (hRen : compRename (twoVarRen .zero (.succ .zero)) (baseArgStep refB) =
      refB (Γ₁ := [authStateTy, arg, shcrStTy]) (Γ₂ := [arg, shcrStTy])
        (Δ := [authStateTy, arg, shcrStTy]) .zero .zero) :
    (mBase >>= fun rVal => pure ((rVal.1, (rVal.2, s'.1.2)) :
        (Ty.prod (authCodec S).R (embedTy shcrStTy)).denote)) =
      embedVal SCS <$> (onBaseStep refB).eval (shcrEnv xL (projVal shcrStTy s'.1)) := by
  have hOnBase : (onBaseStep refB).eval (shcrEnv xL (projVal shcrStTy s'.1)) =
      (baseArgStep refB).eval (Env.cons (t := authStateTy) (projVal shcrStTy s'.1).1
        (Env.cons (t := arg) xL .nil)) >>=
      fun r => pure ((r.1, (r.2, (projVal shcrStTy s'.1).2)) : SCS.denote) := by
    unfold onBaseStep onBase
    rw [hs_bindV_eval, hs_letV_eval]
    exact congrArg (· >>= _) (twoVarRen_eval _ .zero (.succ .zero) _ hRen)
  have hs2 : s'.1.2 = (embedVal shcrStTy (projVal shcrStTy s'.1)).2 :=
    congrArg Prod.snd (embedVal_projVal shcrStTy s'.1).symm
  rw [hLeg, hOnBase]
  erw [bind_map_left, map_bind]
  exact OracleComp.bind_congr_of_forall_mem_support _ fun _ _ => by
    rw [map_pure]
    exact congrArg pure (Prod.ext rfl (Prod.ext rfl hs2))

private theorem shcrBaseArmC_sim {arg : PT} (xL : arg.denote)
    (stepK stepRef : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ], Var Γ₁ authStateTy → Var Γ₂ arg → CP Δ RS)
    (hroom : HasRoom S b c t) (hInv : AuthShcrInv S b c s')
    (hFuel : AuthBaseValOnlineBounded (c 0) (projVal shcrStTy s'.1).1 → c 0 ≤ kOn S b →
      (arm3Step stepK).eval (arm3Env (projVal shcrStTy s'.1).1 xL) =
      (arm3Step stepRef).eval (arm3Env (projVal shcrStTy s'.1).1 xL))
    (hPres : AuthBaseValOnlineBounded (c 0) (projVal shcrStTy s'.1).1 →
      ∀ r ∈ support ((arm3Step stepRef).eval (arm3Env (projVal shcrStTy s'.1).1 xL)),
      AuthBaseValOnlineBounded (c 0 + 1) r.2 ∧
      valRoCache r.2 = valRoCache (projVal shcrStTy s'.1).1 ∧
      valRootRoCache r.2 = valRootRoCache (projVal shcrStTy s'.1).1)
    (hPostEq : shcrPostOld S b.q_total (projVal shcrStTy s'.1) t =
      (onBaseStep stepRef).eval (shcrEnv xL (projVal shcrStTy s'.1)))
    (hOn : IsOnlineOnly S t := by exact ⟨trivial, nofun, nofun⟩)
    (hRen1 : compRename (twoVarRen (.succ .zero) .zero) (baseArgStep stepRef) = arm3Step stepRef := by rfl)
    (hRen2 : compRename (twoVarRen .zero (.succ .zero)) (baseArgStep stepRef) =
      stepRef (Γ₁ := [authStateTy, arg, shcrStTy]) (Γ₂ := [arg, shcrStTy])
        (Δ := [authStateTy, arg, shcrStTy]) .zero .zero := by rfl) :
    ShcrPostSim S b c s' t ((shcrBaseArmC (S := S) (fun st x => stepK st x)).eval (armEnv xL s' t)) := by
  obtain ⟨hb0, _, _, _, _⟩ := shcrShadow_proj_bounds hInv.shadow_ok
  have hArm : (shcrBaseArmC (S := S) (fun st x => stepK st x)).eval (armEnv xL s' t) =
      (embedVal RS <$> (arm3Step stepRef).eval (arm3Env (projVal shcrStTy s'.1).1 xL)) >>=
      fun rVal => pure ((rVal.1, ((rVal.2, s'.1.2), s'.2)) :
        (Ty.prod (authCodec S).R authShcrShadowStTy).denote) := by
    change (liftAuthPrim1 _ _).eval (armEnv xL s' t) >>= _ = _
    rw [liftAuthPrim1_pair_eval stepK (.pair (.fst (.fst .v1)) .v0) (armEnv xL s' t)
      (s0 := (projVal shcrStTy s'.1).1) (xL := xL) (by
        simp only [Expr.eval, Env.get, Expr.v0, Expr.v1, armEnv]
        exact congrArg (·, embedVal arg xL) (congrArg Prod.fst (embedVal_projVal shcrStTy s'.1).symm)),
      hFuel hb0 (Nat.le_of_succ_le (hInv.counter_inv.online_step_bounds hOn.1 hroom).1)]
    rfl
  refine ⟨by
      rw [hPostEq, hArm]
      erw [map_bind]
      exact (OracleComp.bind_congr_of_forall_mem_support _ fun _ _ => map_pure _ _).trans
        (shcr_onBase_forget_eq S s' xL stepRef _
          (congrArg (embedVal RS <$> ·) (twoVarRen_eval _ (.succ .zero) .zero _ hRen1)) hRen2),
    fun p hp => by
      rw [hArm] at hp
      erw [bind_map_left, mem_support_bind_iff] at hp
      rcases hp with ⟨r, hr, hp'⟩
      erw [mem_support_pure_iff] at hp'
      obtain ⟨hb1, hRoEq, hRtEq⟩ := hPres hb0 r hr
      exact hp' ▸ mk_shcrInv_of_base_step hroom hInv hOn hb1 hRoEq hRtEq⟩

private abbrev genSpkCtx : List PT := arm3Ctx shcrStTy (.prod .nat .nat)

private theorem shcrGenSpk_sim (u : Fin S.N_id) (j : Fin S.N_recv)
    (hroom : HasRoom S b c (.genSPK u j)) (hInv : AuthShcrInv S b c s') :
    ShcrPostSim S b c s' (.genSPK u j)
      ((Comp.bind (liftAuthPrim1
        (letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x =>
          shcrGenSpkB S (kOn S b) s x) (.pair (.fst .v1) .v0))
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v2))))).eval
        (armEnv (arg := (.prod .nat .nat : PT)) (u.val, j.val) s' (.genSPK u j))) := by
  let s0 := projVal shcrStTy s'.1
  let e3 := arm3Env (arg := (.prod .nat .nat : PT)) s0 (u.val, j.val)
  have hs1 : s'.1 = embedVal shcrStTy s0 := (embedVal_projVal shcrStTy s'.1).symm
  obtain ⟨hb0, _, _, _, _⟩ := shcrShadow_proj_bounds hInv.shadow_ok
  have hK : c 0 ≤ kOn S b :=
    Nat.le_of_succ_le (hInv.counter_inv.online_step_bounds (t := .genSPK u j) trivial hroom).1
  let Q (r : RS.denote) : Prop := AuthBaseValOnlineBounded (c 0 + 1) r.2 ∧
    valRoCache r.2 = valRoCache s0.1 ∧ valRootRoCache r.2 = valRootRoCache s0.1
  let P (r : SCS.denote) : Prop := Q (r.1, r.2.1) ∧ r.2.2 = s0.2
  have hSpkK := Nat.le_trans hb0.spkBundles_le hK
  have hPrinK := Nat.le_trans hb0.principals_le hK
  have hOB : ∀ {Δ' : List PT} [h₁ : Ext [shcrStTy, .prod shcrStTy (.prod .nat .nat)] Δ']
      [Ext genSpkCtx Δ'] (env : Env Δ'), env.get (h₁.wk .zero) = s0 →
      HsSim (onBase (Γ₁ := [shcrStTy, .prod shcrStTy (.prod .nat .nat)]) .zero
          fun g => genSpkB (kOn S b) g (.zero : Var genSpkCtx _))
        (onBase (Γ₁ := [shcrStTy, .prod shcrStTy (.prod .nat .nat)]) .zero
          fun g => genSpkB b.q_total g (.zero : Var genSpkCtx _)) env P := by
    intro Δ' h₁ _ env hs
    refine hs_sim_onBase (Γ₁ := [shcrStTy, .prod shcrStTy (.prod .nat .nat)]) (Q := Q) .zero ?_
      fun _ h => ⟨h, hs ▸ rfl⟩
    have hQ0 {e : E (authStateTy :: Δ') authRespTy} :
        Q ((rs e (v (Var.zero : Var (authStateTy :: Δ') authStateTy))).eval (.cons (env.get (h₁.wk .zero)).1 env)) := by
      dsimp only [Q, rs, v, Expr.eval, ext_refl_wk, env_cons_get_zero]
      rw [hs]
      exact ⟨hb0.mono (Nat.le_succ _), rfl, rfl⟩
    unfold genSpkB
    refine hs_sim_ite_ret (hs_eAny_on S b _ _ _ (congrArg Prod.fst hs.symm ▸ hSpkK)) hQ0
      (hs_sim_caseOptV_ret (hs_eFind_on S b _ _ _ (congrArg Prod.fst hs.symm ▸ hPrinK)) hQ0 fun _ => ?_)
    iterate 8 refine hs_sim_bindV_refl fun _ _ => ?_
    exact hs_sim_ret rfl (by
      simp only [Q, rs, stUpd, stMk, v, Expr.eval, ext_step_wk, ext_refl_wk, env_cons_get_succ,
        env_cons_get_zero, hs]
      exact ⟨{ hb0.mono (Nat.le_succ _) with spkBundles_le := Nat.succ_le_succ hb0.spkBundles_le }, rfl, rfl⟩)
  have hSim : HsSim (arm3Step (fun s x => shcrGenSpkB S (kOn S b) s x))
      (arm3Step (fun s x => shcrGenSpkB S b.q_total s x)) e3 P := by
    unfold arm3Step shcrGenSpkB
    refine hs_sim_caseOptV rfl (hOB _ rfl) fun _ => hs_sim_ite rfl (fun _ => hOB _ rfl) fun _ =>
      hs_sim_ite_ret (hs_eAny_on S b _ _ _ hSpkK) ⟨⟨hb0.mono (Nat.le_succ _), rfl, rfl⟩, rfl⟩
        (hs_sim_caseOptV_ret (hs_eFind_on S b _ _ _ hPrinK) ⟨⟨hb0.mono (Nat.le_succ _), rfl, rfl⟩, rfl⟩
          fun _ => ?_)
    iterate 6 refine hs_sim_bindV_refl fun _ _ => ?_
    exact hs_sim_ret rfl ⟨⟨{ hb0.mono (Nat.le_succ _) with
      spkBundles_le := Nat.succ_le_succ hb0.spkBundles_le }, rfl, rfl⟩, rfl⟩
  have hArm : (Comp.bind (liftAuthPrim1
        (letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x =>
          shcrGenSpkB S (kOn S b) s x) (.pair (.fst .v1) .v0))
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v2))))).eval
        (armEnv (arg := (.prod .nat .nat : PT)) (u.val, j.val) s' (.genSPK u j)) =
      (embedVal SCS <$> (arm3Step (fun s x => shcrGenSpkB S b.q_total s x)).eval e3) >>=
      fun rVal => pure ((rVal.1, (rVal.2, s'.2)) : (Ty.prod (authCodec S).R authShcrShadowStTy).denote) := by
    change (liftAuthPrim1 _ _).eval _ >>= _ = _
    rw [liftAuthPrim1_pair_eval (fun s x => shcrGenSpkB S (kOn S b) s x) (.pair (.fst .v1) .v0)
      (armEnv (arg := (.prod .nat .nat : PT)) (u.val, j.val) s' (.genSPK u j))
      (s0 := s0) (xL := (u.val, j.val)) (by
        simp only [Expr.eval, Env.get, Expr.v0, Expr.v1, armEnv]
        exact Prod.ext hs1 rfl), hSim.1]
    rfl
  refine ⟨by
      rw [show shcrPostOld S b.q_total s0 (.genSPK u j) =
          (arm3Step (fun s x => shcrGenSpkB S b.q_total s x)).eval e3 from
        (shcrPost1KeyC_eval_match S b.q_total .vz .vz _ (.genSPK u j) rfl).trans
          (twoVarRen_eval (A := .prod .nat .nat) _ .zero (.succ .zero) e3
            (compRename_shcrGenSpkB S b.q_total _ .vz .vz)).symm, hArm]
      erw [bind_map_left, map_bind, map_eq_bind_pure_comp]
      exact OracleComp.bind_congr_of_forall_mem_support _ fun _ _ => map_pure _ _,
    fun p hp => by
      rw [hArm] at hp
      erw [bind_map_left, mem_support_bind_iff] at hp
      rcases hp with ⟨r, hr, hp'⟩
      erw [mem_support_pure_iff] at hp'
      obtain ⟨⟨hb1, hRoEq, hRtEq⟩, hr2Eq⟩ := hSim.2 r hr
      exact hp' ▸ (Prod.ext (Prod.ext rfl (by
          rw [show r.2 = (r.2.1, s0.2) from Prod.ext rfl hr2Eq, hs1]
          rfl)) rfl : (embedVal shcrStTy r.2, s'.2) = ((embedVal authStateTy r.2.1, s'.1.2), s'.2)) ▸
        mk_shcrInv_of_base_step hroom hInv ⟨trivial, nofun, nofun⟩ hb1 hRoEq hRtEq⟩

private theorem shcrRoLikeArm_sim {arg : PT} (inp : arg.denote)
    (arm0C : armCA S (.prod authRespAtomicTy authBaseShadowStTy) (embedTy arg))
    (refB : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authStateTy → Var Γ₂ arg → CP Δ RS)
    {nRo' nRt' : ℕ} (hroom : HasRoom S b c t) (hInv : AuthShcrInv S b c s')
    (hc0 : bumpPred (authSimPred S) c t 0 = c 0)
    (hRoEq : bumpPred (authSimPred S) c t 0 + bumpPred (authSimPred S) c t 1 = nRo')
    (hRtEq : bumpPred (authSimPred S) c t 0 + bumpPred (authSimPred S) c t 2 = nRt')
    (hSim : Prod.map id forgetAuthBaseShadow <$> arm0C.eval (armEnv inp s' t) =
        (mapComp tlAuthPrim (baseArgStep refB)).eval
          (Env.cons (t := embedTy authStateTy) (shcrShadowBase s').1
            (Env.cons (t := embedTy arg) (embedVal arg inp) .nil)) ∧
      ∀ r ∈ support (arm0C.eval (armEnv inp s' t)), AuthBaseShadowAt S b (c 0) nRo' nRt' r.2)
    (hPostEq : shcrPostOld S b.q_total (projVal shcrStTy s'.1) t =
      (onBaseStep refB).eval (shcrEnv inp (projVal shcrStTy s'.1)))
    (hRen : compRename (twoVarRen .zero (.succ .zero)) (baseArgStep refB) =
      refB (Γ₁ := [authStateTy, arg, shcrStTy]) (Γ₂ := [arg, shcrStTy])
        (Δ := [authStateTy, arg, shcrStTy]) .zero .zero := by rfl) :
    ShcrPostSim S b c s' t
      ((Comp.bind arm0C (.ret (.pair (.fst .v0)
        (.pair (.pair (.fst (.snd .v0)) (.snd (.fst .v2))) (.snd (.snd .v0)))))).eval
        (armEnv inp s' t)) := by
  have hLeg : Prod.map id forgetAuthBaseShadow <$> arm0C.eval (armEnv inp s' t) =
      embedVal RS <$> (baseArgStep refB).eval
        (Env.cons (t := authStateTy) (projVal shcrStTy s'.1).1 (Env.cons (t := arg) inp .nil)) := by
    rw [hSim.1, show (Env.cons (t := embedTy authStateTy) (shcrShadowBase s').1
        (Env.cons (t := embedTy arg) (embedVal arg inp) .nil)) =
        embedEnv (Env.cons (t := authStateTy) (projVal shcrStTy s'.1).1 (Env.cons (t := arg) inp .nil)) from
      congrArg (Env.cons · _) (congrArg Prod.fst (embedVal_projVal shcrStTy s'.1).symm)]
    exact mapComp_tlAuthPrim_eval_embed _ _
  refine ⟨by
      rw [hPostEq]
      refine Eq.trans ?_ (shcr_onBase_forget_eq S s' inp refB _ hLeg hRen)
      dsimp only [Comp.eval, Expr.eval, Env.get, Expr.v0, Expr.v2]
      erw [map_bind, bind_map_left]
      exact OracleComp.bind_congr_of_forall_mem_support _ fun _ _ => map_pure _ _,
    fun p hp => by
      dsimp only [Comp.eval, Expr.eval, Env.get, Expr.v0, Expr.v2] at hp
      generalize arm0C.eval (armEnv inp s' t) = m0 at hp hSim
      erw [mem_support_bind_iff] at hp
      rcases hp with ⟨qVal, hqVal, hp'⟩
      erw [mem_support_pure_iff] at hp'
      exact hp' ▸ ⟨hInv.counter_inv.bump t hroom, by
        rw [hRoEq, hRtEq, hc0]
        exact hSim.2 qVal hqVal, hc0.symm ▸ hInv.shadow_ok.ir_le, hc0.symm ▸ hInv.shadow_ok.rr_le⟩⟩

private theorem shcrSyncArm_sim {arg : PT} {Γ : List AT} (xL : arg.denote) (ρ : Env Γ)
    (pairE : Expr pqAtomicOps Γ (.prod (embedTy shcrStTy) (embedTy arg)))
    (roBothE : Expr pqAtomicOps (.prod authRespAtomicTy (embedTy shcrStTy) :: Γ) roBothAvlTy)
    (stepK stepRef : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ shcrStTy → Var Γ₂ arg → CP Δ SCS)
    (hroom : HasRoom S b c t) (hInv : AuthShcrInv S b c s')
    (hSim : ShcrFullCtx (kOn S b) (kRo S b) b.q_total (c 0) (projVal shcrStTy s'.1) →
      HsSim (arm3Step stepK) (arm3Step stepRef) (arm3Env (projVal shcrStTy s'.1) xL)
        (fun rL => ShcrStepOk (c 0) (projVal shcrStTy s'.1) rL.2))
    (hWk : (arm3Step stepRef).eval (arm3Env (projVal shcrStTy s'.1) xL) =
      (shcrStep stepRef).eval (shcrEnv xL (projVal shcrStTy s'.1)))
    (hPostEq : shcrPostOld S b.q_total (projVal shcrStTy s'.1) t =
      (shcrStep stepRef).eval (shcrEnv xL (projVal shcrStTy s'.1)))
    (hOn : IsOnlineOnly S t := by exact ⟨trivial, nofun, nofun⟩)
    (hPair : pairE.eval ρ = (s'.1, embedVal arg xL) := by rfl)
    (hBoth : ∀ rVal, roBothE.eval (.cons rVal ρ) = s'.2 := by exact fun _ => rfl) :
    ShcrPostSim S b c s' t
      ((Comp.bind (liftAuthPrim1
        (letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x => stepK s x)
        pairE) (syncShcrShadowRespC (kCap S b) .v0 roBothE)).eval ρ) := by
  obtain ⟨_, hRoLen0, hRtLen0, _, _⟩ := shcrShadow_proj_bounds hInv.shadow_ok
  obtain ⟨hc0On, hcRo1, hcRt1, _⟩ := hInv.counter_inv.online_step_bounds hOn.1 hroom
  have hOnK : c 0 ≤ kOn S b := Nat.le_of_succ_le hc0On
  have hRoK : c 0 + c 1 ≤ kRo S b ∧ c 0 + c 2 ≤ kRo S b := by
    dsimp only [kRo]
    omega
  obtain ⟨hFuel, hPres⟩ := hSim (mk_shcrFullCtx hInv.shadow_ok hOnK
    (Nat.le_trans hOnK (AuthKindFuels.K_on_le_q_total S b)) hRoK.1 hRoK.2)
  obtain ⟨hc0, hc1, hc2⟩ := (bumpPred_slots c t).1 hOn
  have hSync := sync_shcr_step_ok s' _ roBothE ρ _ (hInv.counter_inv.bump t hroom)
    hInv.shadow_ok.base_ok.ro_shadow hc0.symm (by omega) (by omega) hBoth
    (by
      rw [liftAuthPrim1_pair_eval stepK pairE ρ (s0 := projVal shcrStTy s'.1) (xL := xL)
        (hPair.trans (Prod.ext (embedVal_projVal shcrStTy s'.1).symm rfl)), hFuel, hWk])
    fun rL hrL => hPres rL (hWk ▸ hrL)
  exact ⟨hSync.1.trans (congrArg (embedVal SCS <$> ·) hPostEq.symm), hSync.2⟩

end HandlePostSims

attribute [local irreducible]
  liftAuthPrim1 syncShcrShadowRespC shcrSendKC shcrAcceptKB shcrGenSpkB
  roBaseShadowArmC roRootBaseShadowArmC initPrin1KeyB corruptB genOpkB registerB roB roRootB

section HandlePostCases

variable (S : Setup) (b : QueryBudget)

private theorem shcrOldAtomic_handle_eval (s' : authShcrShadowStTy.denote) (t : AuthQuery S) :
    (shcrOldAtomicProg S b).handlePost.eval
        (.cons (forgetShcr s') (.cons ((authCodec S).qenc t) .nil)) =
      embedVal SCS <$> shcrPostOld S b.q_total (projVal shcrStTy s'.1) t ∧
    (shcrOldAtomicProg S b).handlePre.eval
        (.cons (forgetShcr s') (.cons ((authCodec S).qenc t) .nil)) =
      embedVal (.sum SCS (.prod (B 1568) (.prod pauseTy shcrStTy))) <$>
        (shcrPre1KeyC S b.q_total (Γ₁ := postCtx) (Γ₂ := [authQueryTy]) (Δ := postCtx) .vz .vz).eval
          (.cons (projVal shcrStTy s'.1)
            (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc t) .nil)) := by
  dsimp only [shcrOldAtomicProg, liftAuth2Stage, shcrAuth1KeyDslProg, shcrReductionAuthProg1Key]
  have hf : forgetShcr s' = embedVal shcrStTy (projVal shcrStTy s'.1) :=
    (embedVal_projVal shcrStTy s'.1).symm
  exact ⟨hf.symm ▸ liftAuthHandle_eval tlAuthPrim S tlAuthPrim_unsupported_zero _ _ t,
    hf.symm ▸ liftAuthHandle_eval tlAuthPrim S tlAuthPrim_unsupported_zero _ _ t⟩

private theorem shcr_hPost (c : Fin 4 → ℕ) (s' : authShcrShadowStTy.denote) (t : AuthQuery S)
    (_hc : ∀ j, c j ≤ authSimBounds b j) (hroom : HasRoom S b c t) (hInv : AuthShcrInv S b c s') :
    Prod.map id forgetShcr <$>
        (shcrAuth1KeyKindProg S b).handlePost.eval (.cons s' (.cons ((authCodec S).qenc t) .nil)) =
      (shcrOldAtomicProg S b).handlePost.eval
        (.cons (forgetShcr s') (.cons ((authCodec S).qenc t) .nil)) ∧
    ∀ p ∈ support
        ((shcrAuth1KeyKindProg S b).handlePost.eval (.cons s' (.cons ((authCodec S).qenc t) .nil))),
      AuthShcrInv S b (bumpPred (authSimPred S) c t) p.2 := by
  rw [(shcrOldAtomic_handle_eval S b s' t).1]
  change ShcrPostSim S b c s' t
    ((shcrKindHandlePostC S (AuthKindFuels.ofBudget S b)).eval
      (.cons s' (.cons ((authCodec S).qenc t) .nil)))
  dsimp only [shcrKindHandlePostC, AuthCoreKArms.shcrSendKC, AuthCoreKArms.shcrAcceptKB]
  rw [dispatchAuthQ_qenc_eval]
  have hPost := shcrPost1KeyC_eval_match S b.q_total (Γ₁ := postCtx) (Γ₂ := [authQueryTy])
    (Δ := postCtx) .vz .vz (.cons (projVal shcrStTy s'.1)
      (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc t : authQueryTy.denote) .nil)) t rfl
  cases t with
  | initPrin u =>
    exact shcrBaseArmC_sim S b c s' (.initPrin u) (arg := .nat) u.val
      (fun st x => initPrin1KeyKB (AuthKindFuels.ofBudget S b) st x)
      (fun st x => initPrin1KeyB b.q_total st x) hroom hInv
      (fun hb hOnK => initPrin1KeyKB_fuel_eq S b .zero .zero _ hb hOnK)
      (fun hb => initPrin1KeyB_preserves_online_ro b.q_total .zero .zero _ hb) hPost
      (hRen1 := compRename_initPrin1KeyB b.q_total _ .vz .vz .zero .zero rfl rfl)
      (hRen2 := compRename_initPrin1KeyB b.q_total _ .vz .vz .zero .zero rfl rfl)
  | corruptIK u =>
    exact shcrBaseArmC_sim S b c s' (.corruptIK u) (arg := .nat) u.val
      (fun st x => corruptKB (AuthKindFuels.ofBudget S b) st x)
      (fun st x => corruptB b.q_total st x) hroom hInv
      (fun hb hOnK => corruptKB_fuel_eq S b .zero .zero _ hb hOnK)
      (fun hb r hr =>
        let ⟨hbN, hRo, hRt⟩ := corruptB_preserves_online_ro b.q_total .zero .zero _ hb r hr
        ⟨hbN.mono (Nat.le_succ _), hRo, hRt⟩) hPost
      (hRen1 := compRename_corruptB b.q_total _ .vz .vz .zero .zero rfl rfl)
      (hRen2 := compRename_corruptB b.q_total _ .vz .vz .zero .zero rfl rfl)
  | genSPK u j => exact shcrGenSpk_sim S b c s' u j hroom hInv
  | genOPK u j o =>
    exact shcrBaseArmC_sim S b c s' (.genOPK u j o) (arg := .prod .nat (.prod .nat .nat))
      (u.val, (j.val, o.val)) (fun st x => genOpkKB (AuthKindFuels.ofBudget S b) st x)
      (fun st x => genOpkB b.q_total st x) hroom hInv
      (fun hb hOnK => genOpkKB_fuel_eq S b .zero .zero _ hb hOnK)
      (fun hb => genOpkB_preserves_online_ro b.q_total .zero .zero _ hb) hPost
      (hRen1 := compRename_genOpkB b.q_total _ .vz .vz .zero .zero rfl rfl)
      (hRen2 := compRename_genOpkB b.q_total _ .vz .vz .zero .zero rfl rfl)
  | sendOPK u i bu m0 m1 | sendNoOPK u i bu m0 m1 =>
    exact shcrSyncArm_sim S b c s' _ (arg := sendQTy) (u.val, (i.val, (bundleV bu, (m0, m1)))) _
      (.pair (.fst .v1) .v0) (.snd .v2) (fun s x => shcrSendKC S (kOn S b) (kRo S b) _ s x)
      (fun s x => shcrSendC S b.q_total _ s x) hroom hInv
      (fun fc => shcrSendKC_sim S b _ .zero .zero _ fc) (shcrSendC_env_eq S b.q_total _ .zero _) hPost
  | recvOPK k j o msg | recvNoOPK k j o msg =>
    exact shcrSyncArm_sim S b c s' _ (arg := recvQTy) (k.val, (j.val, (o.val, preKeyMsgV msg))) _
      (.pair (.fst .v1) .v0) (.snd .v2) (fun s x => shcrAcceptKB S (kOn S b) (kRo S b) _ s x)
      (fun s x => shcrAcceptB S b.q_total _ s x) hroom hInv
      (fun fc => shcrAcceptKB_sim S b _ .zero .zero _ fc) (shcrAcceptB_env_eq S b.q_total _ .zero _)
      hPost
  | roQuery sec =>
    obtain ⟨_, _, _⟩ := hInv.counter_inv.ro_step_bounds (t := .roQuery sec) trivial hroom
    obtain ⟨hc0, hc1, hc2⟩ := (bumpPred_slots c (.roQuery sec)).2.1 nofun trivial nofun
    exact shcrRoLikeArm_sim S b c s' (.roQuery sec) (arg := B 192) sec _ (fun g x => roB b.q_total g x)
      hroom hInv hc0 (by omega) (by omega)
      (roBaseShadowArmC_sim S b (.pair (.fst (.fst .v1)) (.snd .v1)) .v0 _ (shcrShadowBase s')
        (embedVal (B 192) sec) rfl rfl hInv.shadow_ok.base_ok (by omega) (by omega)) hPost
      (hRen := compRename_roB b.q_total _ .vz .vz .zero .zero rfl rfl)
  | roRootQuery rk dh =>
    obtain ⟨_, _, _⟩ := hInv.counter_inv.roRoot_step_bounds (t := .roRootQuery rk dh) trivial hroom
    obtain ⟨hc0, hc1, hc2⟩ := (bumpPred_slots c (.roRootQuery rk dh)).2.2 nofun nofun trivial
    exact shcrRoLikeArm_sim S b c s' (.roRootQuery rk dh) (arg := .prod (B 32) (B 32)) (rk, dh) _
      (fun g x => roRootB b.q_total g x) hroom hInv hc0 (by omega) (by omega)
      (roRootBaseShadowArmC_sim S b (.pair (.fst (.fst .v1)) (.snd .v1)) .v0 _ (shcrShadowBase s')
        (embedVal (.prod (B 32) (B 32)) (rk, dh)) rfl rfl hInv.shadow_ok.base_ok (by omega) (by omega))
      hPost
      (hRen := compRename_roRootB b.q_total _ .vz .vz .zero .zero rfl rfl)
  | revealDhSecrets =>
    obtain ⟨hc0, hc1, hc2⟩ := (bumpPred_slots c .revealDhSecrets).1 ⟨trivial, nofun, nofun⟩
    refine ⟨by
        rw [show shcrPostOld S b.q_total (projVal shcrStTy s'.1) .revealDhSecrets = pure _ from hPost]
        change Prod.map id forgetShcr <$> pure ((.inl (), s') :
          (Ty.prod (authCodec S).R authShcrShadowStTy).denote) = _
        erw [map_pure, map_pure]
        exact congrArg pure (Prod.ext rfl (embedVal_projVal shcrStTy s'.1).symm),
      fun p hp => by
        erw [mem_support_pure_iff] at hp
        refine hp ▸ ⟨hInv.counter_inv.bump .revealDhSecrets hroom, ?_⟩
        rw [hc0, hc1, hc2]
        exact ⟨hInv.shadow_ok.base_ok.mono (Nat.le_succ _) (by omega) (by omega),
          Nat.le_succ_of_le hInv.shadow_ok.ir_le, Nat.le_succ_of_le hInv.shadow_ok.rr_le⟩⟩
  | registerKey sk =>
    exact shcrBaseArmC_sim S b c s' (.registerKey sk) (arg := B 32) sk
      (fun st x => registerKB st x) (fun st x => registerB st x) hroom hInv (fun _ _ => rfl)
      (fun hb => registerKB_preserves_online_ro .zero .zero _ hb) hPost
      (hRen1 := compRename_registerB _ .vz .vz .zero .zero rfl rfl)
      (hRen2 := compRename_registerB _ .vz .vz .zero .zero rfl rfl)

end HandlePostCases

/-! ## 6. `handlePre` and main `TwoStageForgetSim` theorem -/

private def sendQuery (S : Setup) (opk : Bool) (u : Fin S.N_id)
    (i : Fin (if opk then S.N_send_opk else S.N_send_no_opk))
    (bu : PreKeyBundleInput) (m0 m1 : Bytes) : AuthQuery S :=
  match opk, i with
  | true, i => .sendOPK u i bu m0 m1
  | false, i => .sendNoOPK u i bu m0 m1

private theorem shcr_pre_none_eq {S : Setup} {b : QueryBudget} {s' : authShcrShadowStTy.denote}
    {t : AuthQuery S} {m : OracleComp PrimBaseSpec ((authCodec S).R.denote × authShcrShadowStTy.denote)}
    (hPost : Prod.map id forgetShcr <$> m =
      embedVal SCS <$> shcrPostOld S b.q_total (projVal shcrStTy s'.1) t) :
    forgetPreOut id forgetShcr <$> (Sum.inl <$> m :
      OracleComp PrimBaseSpec (((authCodec S).R.denote × authShcrShadowStTy.denote) ⊕
        ((PB 1568 : AT).denote × (embedTy pauseTy).denote × authShcrShadowStTy.denote))) =
    embedVal (.sum SCS (.prod (B 1568) (.prod pauseTy shcrStTy))) <$>
      (shcrPostOld S b.q_total (projVal shcrStTy s'.1) t >>= fun r => pure (.inl r)) := by
  have h1 := congrArg (Sum.inl (β := (PB 1568 : AT).denote ×
      (embedTy pauseTy).denote × (embedTy shcrStTy).denote) <$> ·) hPost
  simp only [forgetPreOut, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def,
    Sum.map_inl] at h1 ⊢
  erw [map_eq_bind_pure_comp, bind_assoc] at h1
  exact h1.trans (OracleComp.bind_congr_of_forall_mem_support _ fun _ _ => pure_bind _ _)

private theorem shcr_hPre_of_send (S : Setup) (b : QueryBudget) (c : Fin 4 → ℕ)
    (s' : authShcrShadowStTy.denote) (opk : Bool) (u : Fin S.N_id)
    (i : Fin (if opk then S.N_send_opk else S.N_send_no_opk))
    (bu : PreKeyBundleInput) (m0 m1 : Bytes)
    (hroom : HasRoom S b c (sendQuery S opk u i bu m0 m1)) (hInv : AuthShcrInv S b c s') :
    ShcrPreSim S b c s' (sendQuery S opk u i bu m0 m1) := by
  let t := sendQuery S opk u i bu m0 m1
  let x0 : sendQTy.denote := (u.val, (i.val, (bundleV bu, (m0, m1))))
  let s0 := projVal shcrStTy s'.1
  let M_pause := (shcrStep (fun s x => tryPauseC S b.q_total opk s x)).eval (shcrEnv x0 s0)
  have hOn : IsOnlineOnly S t := by
    cases opk
    all_goals exact ⟨trivial, nofun, nofun⟩
  have hPostEq : shcrPostOld S b.q_total s0 t =
      (shcrStep (fun s x => shcrSendC S b.q_total opk s x)).eval (shcrEnv x0 s0) := by
    cases opk
    · exact shcrPost1KeyC_eval_match S b.q_total .vz .vz _ (.sendNoOPK u i bu m0 m1) rfl
    · exact shcrPost1KeyC_eval_match S b.q_total .vz .vz _ (.sendOPK u i bu m0 m1) rfl
  let mNone := (Comp.bind (liftAuthPrim1
      (letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x =>
        shcrSendKC S (kOn S b) (kRo S b) opk s x) (.pair (.fst .v2) .v1))
    (syncShcrShadowRespC (kCap S b) .v0 (.snd .v3))).eval
      (Env.cons (t := embedTy (.opt (.prod (B 1568) pauseTy))) none (armEnv (arg := sendQTy) x0 s' t))
  have hNoneSim : ShcrPostSim S b c s' t mNone :=
    shcrSyncArm_sim S b c s' t (arg := sendQTy) x0 _ (.pair (.fst .v2) .v1) (.snd .v3)
      (fun s x => shcrSendKC S (kOn S b) (kRo S b) opk s x) (fun s x => shcrSendC S b.q_total opk s x)
      hroom hInv (fun fc => shcrSendKC_sim S b opk .zero .zero _ fc)
      (shcrSendC_env_eq S b.q_total opk .zero _) hPostEq hOn
  have hs0 : s'.1 = embedVal shcrStTy s0 := (embedVal_projVal shcrStTy s'.1).symm
  obtain ⟨hb0, _, _, _, _⟩ := shcrShadow_proj_bounds hInv.shadow_ok
  have hPreEval : (shcrAuth1KeyKindProg S b).handlePre.eval
        (.cons s' (.cons ((authCodec S).qenc t) .nil)) =
      (M_pause >>= fun p => match p with
        | none => Sum.inl <$> mNone
        | some d => pure (.inr (embedVal (B 1568)
            ((buPqspkB (pdBu (v (Var.zero : Var [pauseTy] pauseTy)))).eval (.cons d .nil)),
            (embedVal pauseTy d, s')))) := by
    let tryStep : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
        Var Γ₁ shcrStTy → Var Γ₂ sendQTy → CP Δ (.opt (.prod (B 1568) pauseTy)) :=
      fun s x => bindV (tryPauseC S (kOn S b) opk s x) fun p =>
        .ret (eCaseOpt (v p) .noneE fun d => .someE (.pair (buPqspkB (pdBu (v d))) (v d)))
    rw [show (shcrAuth1KeyKindProg S b).handlePre.eval (.cons s' (.cons ((authCodec S).qenc t) .nil)) =
        ((liftAuthPrim1 (letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x =>
            tryStep s x) (.pair (.fst .v1) .v0)).eval (armEnv (arg := sendQTy) x0 s' t) >>= fun p =>
          match p with
          | none => mNone >>= fun r => pure (.inl r)
          | some pkd => pure (.inr (pkd.1, (pkd.2, s')))) by
        cases opk
        all_goals
          dsimp only [t, sendQuery, shcrAuth1KeyKindProg, shcrKindHandlePreC, AuthCoreKArms.shcrSendKC]
          rw [dispatchAuthQ_qenc_eval]
          exact congrArg (_ >>= ·) (funext fun p => by
            cases p
            all_goals rfl),
      liftAuthPrim1_pair_eval tryStep (.pair (.fst .v1) .v0) (armEnv (arg := sendQTy) x0 s' t)
        (s0 := s0) (xL := x0) (Prod.ext hs0 rfl), hs_bindV_eval,
      tryPauseC_fuel_eq S b opk (Γ₁ := [shcrStTy, .prod shcrStTy sendQTy])
        (Γ₂ := arm3Ctx shcrStTy sendQTy) .zero .zero (arm3Env s0 x0) hb0
        (Nat.le_of_succ_le (hInv.counter_inv.online_step_bounds hOn.1 hroom).1),
      tryPauseC_env_eq S b.q_total opk (Γ₁ := [shcrStTy, .prod shcrStTy sendQTy]) .zero (arm3Env s0 x0),
      map_bind, bind_assoc]
    refine OracleComp.bind_congr_of_forall_mem_support M_pause fun p _ => ?_
    cases p
    all_goals
      dsimp only [Comp.eval, eCaseOpt, Expr.eval, v, Ext.wk, Env.get]
      rw [map_pure, pure_bind]
      try rw [map_eq_bind_pure_comp]
      rfl
  have hSupp : ∀ out ∈ support
      ((shcrAuth1KeyKindProg S b).handlePre.eval (.cons s' (.cons ((authCodec S).qenc t) .nil))),
      match out with
      | .inl (_, s'₁) => AuthShcrInv S b (bumpPred (authSimPred S) c t) s'₁
      | .inr (_, p', s'₁) => AuthShcrPauseInv S b (bumpPred (authSimPred S) c t) p' s'₁ := fun out hMem => by
    rw [hPreEval] at hMem
    erw [mem_support_bind_iff] at hMem
    rcases hMem with ⟨_ | _, _, hMem⟩
    · rcases mem_support_map_inl hMem with ⟨_, hIn, rfl⟩
      exact hNoneSim.2 _ hIn
    · erw [mem_support_pure_iff] at hMem
      subst hMem
      obtain ⟨hc0', hc1', hc2'⟩ := (bumpPred_slots c t).1 hOn
      exact ⟨hInv.counter_inv.bump t hroom, hc0'.symm ▸ Nat.le_add_left 1 (c 0), by
        rw [hc0', Nat.add_sub_cancel, hc1', hc2']
        exact hInv.shadow_ok, trivial⟩
  refine ⟨?_, fun _ _ h => hSupp (.inl (_, _)) h, fun _ _ _ h => hSupp (.inr (_, _, _)) h⟩
  rw [hPreEval, (shcrOldAtomic_handle_eval S b s' t).2]
  dsimp only [shcrPre1KeyC]
  rw [hs_bindV_eval, show (pauseCheckC S b.q_total (Γ₁ := postCtx) (Γ₂ := [authQueryTy])
        (Δ := postCtx) .vz .vz).eval (.cons s0
        (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc t : authQueryTy.denote) .nil)) =
      M_pause by
    cases opk
    all_goals
      dsimp only [t, sendQuery, pauseCheckC]
      repeat rw [hs_caseSumV_inr_eval _ _ _ rfl]
      rw [hs_caseSumV_inl_eval _ _ _ rfl]
      exact tryPauseC_env_eq S b.q_total _ .vz _, map_bind]
  erw [map_bind]
  refine OracleComp.bind_congr_of_forall_mem_support M_pause fun p _ => ?_
  cases p
  · dsimp only
    rw [hs_caseOptV_eval, hs_bindV_eval, shcrPost1KeyC_wk_eval S b.q_total none s0 t]
    exact shcr_pre_none_eq hNoneSim.1
  · simp only [hs_caseOptV_eval, Comp.eval, Expr.eval, Env.get, v, Ext.wk, forgetPreOut]
    erw [map_pure, map_pure]
    dsimp only [Sum.map, Sum.elim, Function.comp, Prod.map, id, forgetShcr]
    rw [hs0, projVal_embedVal]
    rfl

private theorem shcr_hPre (S : Setup) (b : QueryBudget) (c : Fin 4 → ℕ)
    (s' : authShcrShadowStTy.denote) (t : AuthQuery S)
    (hc : ∀ j, c j ≤ authSimBounds b j) (hroom : HasRoom S b c t) (hInv : AuthShcrInv S b c s') :
    ShcrPreSim S b c s' t := by
  have hOfInl
      (hKindInl : (shcrAuth1KeyKindProg S b).handlePre.eval
          (.cons s' (.cons ((authCodec S).qenc t) .nil)) =
        Sum.inl <$> (shcrAuth1KeyKindProg S b).handlePost.eval
          (.cons s' (.cons ((authCodec S).qenc t) .nil)))
      (hNoPause : (pauseCheckC S b.q_total (Γ₁ := postCtx) (Γ₂ := [authQueryTy])
          (Δ := postCtx) .vz .vz).eval (.cons (projVal shcrStTy s'.1)
          (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc t : authQueryTy.denote) .nil)) =
        pure none) : ShcrPreSim S b c s' t := by
    have hPostSim := shcr_hPost S b c s' t hc hroom hInv
    have hOld := shcrOldAtomic_handle_eval S b s' t
    refine ⟨by
        rw [hKindInl, hOld.2]
        dsimp only [shcrPre1KeyC]
        rw [hs_bindV_eval, hNoPause, pure_bind, hs_caseOptV_eval, hs_bindV_eval,
          shcrPost1KeyC_wk_eval S b.q_total none _ t]
        exact shcr_pre_none_eq (hPostSim.1.trans hOld.1),
      fun _ _ hMem => by
        rcases mem_support_map_inl (hKindInl ▸ hMem) with ⟨_, hIn, hEq⟩
        cases hEq
        exact hPostSim.2 _ hIn,
      fun _ _ _ hMem =>
        let ⟨_, _, hEq⟩ := mem_support_map_inl (hKindInl ▸ hMem)
        nomatch hEq⟩
  cases t with
  | sendOPK u i bu m0 m1 => exact shcr_hPre_of_send S b c s' true u i bu m0 m1 hroom hInv
  | sendNoOPK u i bu m0 m1 => exact shcr_hPre_of_send S b c s' false u i bu m0 m1 hroom hInv
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | recvOPK _ _ _ _ | recvNoOPK _ _ _ _
  | roQuery _ | roRootQuery _ _ | revealDhSecrets | registerKey _ =>
    refine hOfInl ?_ (by
      dsimp only [pauseCheckC]
      repeat rw [hs_caseSumV_inr_eval _ _ _ rfl]
      try rw [hs_caseSumV_inl_eval _ _ _ rfl]
      rfl)
    dsimp only [shcrAuth1KeyKindProg, shcrKindHandlePreC, shcrKindHandlePostC]
    rw [dispatchAuthQ_qenc_eval, dispatchAuthQ_qenc_eval]
    dsimp only [Comp.eval, Expr.eval, Env.get, Expr.v0]
    rw [map_eq_bind_pure_comp]
    try rw [pure_bind]
    rfl

public section

/-- Two-stage forgetful simulation from `shcrAuth1KeyKindProg` to `shcrOldAtomicProg`. -/
theorem shcrAuth1KeyKindProg_twoStageForgetSim
    (S : Setup) (b : QueryBudget) (x : ((PB 1568).prod (PB 3168)).denote) :
    TwoStageForgetSim (shcrAuth1KeyKindProg S b) (shcrOldAtomicProg S b)
      id forgetShcr (authSimPred S) (authSimBounds b) x
      (AuthShcrInv S b) (AuthShcrPauseInv S b) where
  hInit := shcr_hInit S b x
  hPre := shcr_hPre S b
  hChDone := shcr_hChDone S b
  hResume := shcr_hResume S b
  hPost := shcr_hPost S b
  hFinish := shcr_hFinish S b

end

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimShcr
