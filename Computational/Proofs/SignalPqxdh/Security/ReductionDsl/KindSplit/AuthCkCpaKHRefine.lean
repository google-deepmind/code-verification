/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.StepSimUnder -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfShadowRefine -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfSendShadowRefine -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimPrfBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfKArmsRefine
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfMkHmArmsElim
meta import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfMkHmArmsElim
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfMkKHRefine
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfHmKHRefine

/-!
# Program-Level Elimination Refinement for Hoisted One-Key `Auth` `PrfChainKey` and `AeadIndCpa`

Closes the pure-DSL `primElim0` refinements for the remaining two hoisted `Auth` reductions:

1. **`prfCk1KeyKindProgH` (`prfCk1KeyKindProgH_forgetSim`, `prfCk1KeyKindProgH_elim`,
   `prfCk1KeyKindProgH_simulateQ_eval_eq`):**
   One-stage `ForgetSimUnder (primElim0 P)` from `AuthCoreKArms.prfCk1KeyKindProg S b` to
   `AuthCoreKArmsH.prfCk1KeyKindProgH S b` via `liftCk P`.
2. **`aeadCpa1KeyKindProgH` (`aeadCpa1KeyKindProgH_forgetSim`, `aeadCpa1KeyKindProgH_eval1_elim`,
   `aeadCpa1KeyKindProgH_eval2_elim`, `aeadCpa1KeyKindProgH_simulateQ_eval_bind_eq`):**
   Two-stage `TwoStageForgetSimUnder (primElim0 P)` from `AuthCoreKArms.aeadCpa1KeyKindProg S b`
   to `AuthCoreKArmsH.aeadCpa1KeyKindProgH S b` via `forgetπ := id` and `forgetσ := liftCpa P`.
-/

public section

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCkCpaKHRefine

open OracleSpec OracleComp
open _root_.ReductionDsl (Comp Env Expr Iface Mid Ops PB Sig Ty Var pqAtomicOps pqAtomicSig)
open Computational.Proofs.ReductionDsl.StepSim (bind_congr_support mem_support_simulateQ)
open Computational.Proofs.ReductionDsl.StepSimTwoStage (MidSimInv forgetMid forgetPreOut)
open Computational.Proofs.ReductionDsl.StepSimUnder (ForgetSimUnder TwoStageForgetSimUnder)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiAuthPrim compRename compRename_eval
  embedTy embedVal exprRename_eval mapComp projVal projVal_embedVal tlAuthPrim)
open _root_.SignalPqxdh (AuthQuery Bytes PrimBaseSpec Primitives QueryBudget Setup authMaxAdLen
  authMaxMsgLen authMaxWireLen authSpec)
open _root_.SignalPqxdh.Costed (authCodec pqAuthPrimIface)
open _root_.SignalPqxdh.LegacyCosted (B pqPrimIface pqSig pqxdhOps)
open _root_.SignalPqxdh.Security.ReductionDsl (HoldsOnLeaves)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (Ext PT RSF ahsIdealSessions ahsMk ahsUpd
  ahsfHybrid ahsfMk ahsfMkSlots ahsfUpd authHybridStateFixedTy authHybridStateTy authMkSaltCacheTy
  authRespTy authStateTy bindV bindV_eval drKeyTy finishAuthRecvCkC
  handshakeHdrTy idealAuthSessionTy idealShadowTy letV letV_eval parFinishTag preKeyMsgTy
  prepareAuthHybridRecvC preparedAuthRecvTy prfCkInitDslK prfCkStTy principalEntryTy
  recvFinishResTy recvFinishTagRunC recvFinishTagTy recvQTy sendQTy spkBundleEntryTy v)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthAead (cpaInitC cpaPayloadTy cpaPreTy cpaResumeC
  cpaResumeHC cpaSlotSendResTy cpaStTy finishCpaC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfSendShadowRefine (cpaResume_elim
  shOf withShF)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim (primElim0)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shPostRen
  shPreRen shadowArmC shadowBind2C shadowInitC skipShadowRen)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  aNoneAtomicE authFixedAtomicTy authFixedShadowStTy authRecvQAtomicTy authSendQAtomicTy
  corruptFixedKB dispatchAuthQ emptyRoBothAvlE fixedRoCacheE fixedRootRoCacheE genOpkFixedKB
  genSpkFixedKB initPrin1KeyFixedKB liftExpr1 registerFixedKB roBothAvlTy roFixedShadowArmC
  roListAtomicTy roRootFixedShadowArmC roRootListAtomicTy syncFixedShadowRespC syncRoBothC
  syncRoHeadB192C syncRoHeadPair32C)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase (
  dispatchAuthQEval dispatchAuthQ_eval_qenc)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimPrfBase (
  AllLeaves_mem_support allLeaves_of_holdsOnLeaves mapComp_eval_of_zero)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (shA)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfKArmsRefine (
  authCkRecv_elim authCkSend_elim cpaRecvTailK cpaRecv_elim cpaSendSlot_elim withShC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfMkHmArmsElim (
  ce_bind ce_caseOpt ce_caseSum ce_ite checkBundleSpkHonIdealC_ce ckx_get_succ ckx_get_zero
  ckx_refl_wk ckx_step_wk findHonestC_ce finishAuthHybridSendC_ce hkdfRoC_ce isAdvRegC_ce
  isGameOpkC_ce isGameSpkC_ce koskBundleOkC_ce koskSenderOkC_ce matchIdealAuthHandshakeC_ce
  matchSentNoOPKC_ce matchSentOPKC_ce prepareAuthHybridRecvC_ce recvFinishTagRunC_ce
  resolveSigPkC_ce rootRoC_ce sampAtCkC_ce)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfMkKHRefine (IdealList
  bind_eq_bind_support caseSumV_eval comp_ret_eval corruptFixedKB_idealS embedVal_snd
  genOpkFixedKB_idealS genSpkFixedKB_idealS hl_bindV' hl_bindV_leaves hl_caseOptV' hl_caseOptV_eq
  hl_caseSumV' hl_caseSumV_eq hl_ite' hl_letV' hl_letV_eq' hl_ret' initPrin1KeyFixedKB_idealS
  mem_support_bind_ret projVal_pair registerFixedKB_idealS roFixedShadowArmC_idealS
  roRootFixedShadowArmC_idealS shadowArmC_eval shadowBindC_eval shadowFstC_eval shadowInitC_eval)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfHmKHRefine (
  checkBundleProvenanceExactC_ce spkHonIdealFromPeerC_ce)

/-! ## 1. `AuthShadowWrapH` evaluation, generic lift combinators, and shared fixed-handle dispatch -/

section ShadowWrapCombinators

/-- Unhoisted atomic state type `(embedTy stTy × roBothAvlTy)`. -/
private abbrev StR (stTy : Ty pqSig) : Ty pqAtomicSig :=
  .prod (embedTy stTy) roBothAvlTy

/-- Hoisted atomic state type `((embedTy stTy × roBothAvlTy) × shA)`. -/
private abbrev StH (stTy : Ty pqSig) : Ty pqAtomicSig :=
  .prod (StR stTy) shA

/-- Standard unhoisted handler output type `(R × StR stTy)`. -/
private abbrev OutR (S : Setup) (stTy : Ty pqSig) : Ty pqAtomicSig :=
  .prod (authCodec S).R (StR stTy)

/-- Standard hoisted handler output type `(R × StH stTy)`. -/
private abbrev OutH (S : Setup) (stTy : Ty pqSig) : Ty pqAtomicSig :=
  .prod (authCodec S).R (StH stTy)

/-- Unhoisted handler arm type for argument `a` and output `out`. -/
private abbrev ArmR (S : Setup) (stTy : Ty pqSig) (a out : Ty pqAtomicSig) : Type :=
  Comp pqAtomicOps pqAuthPrimIface [a, StR stTy, (authCodec S).Q] out

/-- Hoisted handler arm type for argument `a` and output `out`. -/
private abbrev ArmH (S : Setup) (stTy : Ty pqSig) (a out : Ty pqAtomicSig) : Type :=
  Comp pqAtomicOps pqAuthPrimIface [a, StH stTy, (authCodec S).Q] out

/-- Pointwise `primElim0` lifting relation between an unhoisted arm `m` and hoisted arm `mH`. -/
private abbrev ArmLift (S : Setup) (P : Primitives) {stTy : Ty pqSig} {a outR outH : Ty pqAtomicSig}
    (liftS : (StR stTy).denote → (StH stTy).denote) (liftOut : outR.denote → outH.denote)
    (sR : (StR stTy).denote) (m : ArmR S stTy a outR) (mH : ArmH S stTy a outH) : Prop :=
  ∀ xv qv, liftOut <$> simulateQ (primElim0 P) (m.eval (.cons xv (.cons sR (.cons qv .nil)))) =
    simulateQ (primElim0 P) (mH.eval (.cons xv (.cons (liftS sR) (.cons qv .nil))))

/-- Pairs an atomic state `sR` with the deterministic shadow of its ideal sessions `idealS sR`. -/
private abbrev mkShadowLift (P : Primitives) {σR : Ty pqAtomicSig}
    (idealS : σR.denote → IdealList) (sR : σR.denote) : (Ty.prod σR shA).denote :=
  (sR, embedVal idealShadowTy (shOf P (idealS sR)))

/-- Evaluation semantics of `AuthCoreKArms.liftAuthPrim1`. -/
private theorem liftAuthPrim1_eval {a r : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqPrimIface [a] r) (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) :
    (AuthCoreKArms.liftAuthPrim1 c e).eval ρ =
      embedVal r <$> c.eval (.cons (projVal a (e.eval ρ)) .nil) := by
  simp only [AuthCoreKArms.liftAuthPrim1, Comp.eval, pure_bind]
  exact (compRename_eval (mapComp tlAuthPrim c) AuthCoreKArms.dropShadow0
    (.cons (e.eval ρ) .nil) (.cons (e.eval ρ) ρ)
    fun | .zero => rfl | .succ v' => nomatch v').trans
    (mapComp_eval_of_zero tlAuthPrim (fun _ => rfl) c _)

/-- Evaluation semantics of `AuthCoreKArmsH.liftAuthPrim1`. -/
private theorem liftAuthPrim1H_eval {a r : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqPrimIface [a] r) (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) :
    (AuthCoreKArmsH.liftAuthPrim1 c e).eval ρ =
      embedVal r <$> c.eval (.cons (projVal a (e.eval ρ)) .nil) :=
  liftAuthPrim1_eval c e ρ

/-- Rewrites a `bind` equality `(mN >>= kN) = (mH >>= kH)` when `mH = f <$> mN`. -/
private theorem bind_lift_congr {ι : Type} {T : OracleSpec.{0, 0} ι} {α β γ : Type}
    {mN : OracleComp T α} {mH : OracleComp T β} {f : α → β}
    {kN : α → OracleComp T γ} {kH : β → OracleComp T γ}
    (hm : mH = f <$> mN) (hk : ∀ a, kN a = kH (f a)) :
    (mN >>= kN) = (mH >>= kH) := by
  rw [hm, bind_map_left]
  exact bind_congr hk

/-- Simplifies a `(val, shadow)` pair equality after `projVal_embedVal`. -/
private theorem embed_sh_projVal (P : Primitives) {a : Ty pqSig} (x : a.denote)
    (fhst : authHybridStateFixedTy.denote) (I : IdealList) (h : fhst.1.2.2.2 = I) :
    (embedVal a x, embedVal idealShadowTy (shOf P I)) =
      (embedVal a x, embedVal idealShadowTy
        (shOf P (projVal authHybridStateFixedTy (embedVal authHybridStateFixedTy fhst)).1.2.2.2)) := by
  rw [projVal_embedVal, h]

/-- Mapping `Prod.map id (mkShadowLift P idealS)` over a simulated computation whose output states
all share ideal sessions `I` equals pairing every output state with the constant shadow `shOf P I`. -/
private theorem sim_map_lift_const {ι : Type} {T : OracleSpec.{0, 0} ι}
    (φ : QueryImpl T (OracleComp T)) (P : Primitives) {σR : Ty pqAtomicSig} {R : Type}
    (idealS : σR.denote → IdealList) (I : IdealList) (m : OracleComp T (R × σR.denote))
    (hPres : ∀ q ∈ support m, idealS q.2 = I) :
    Prod.map id (mkShadowLift P idealS) <$> simulateQ φ m =
      simulateQ φ ((fun q => (q.1, (q.2, embedVal idealShadowTy (shOf P I)))) <$> m) := by
  rw [← simulateQ_map]
  refine congrArg (simulateQ φ) ?_
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  refine bind_congr_support _ _ _ fun q hq => ?_
  rcases q with ⟨r, s⟩
  dsimp only [Function.comp_apply, Prod.map, id_eq, mkShadowLift]
  rw [hPres (r, s) hq]

/-- Evaluation semantics of `AuthShadowWrapH.shadowBind2C`. -/
private theorem shadowBind2C_eval {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {a σR sh t r₁ r : Ty S₀} {Γ : List (Ty S₀)}
    (pre : Comp O I (a :: σR :: sh :: Γ) (.prod t sh))
    (post1 : Comp O I (t :: a :: σR :: Γ) r₁)
    (post2 : Comp O I (r₁ :: a :: σR :: Γ) (.prod r σR))
    (xv : a.denote) (sR : σR.denote) (shv : sh.denote) (ρ : Env Γ) :
    (shadowBind2C pre post1 post2).eval (.cons xv (.cons (sR, shv) ρ)) =
      pre.eval (.cons xv (.cons sR (.cons shv ρ))) >>= fun p =>
        (fun q => (q.1, (q.2, p.2))) <$>
          (post1.eval (.cons p.1 (.cons xv (.cons sR ρ))) >>= fun u =>
            post2.eval (.cons u (.cons xv (.cons sR ρ)))) := by
  simp only [shadowBind2C, Comp.eval, Expr.eval, Env.get, pure_bind]
  rw [compRename_eval pre (shPreRen (σH := .prod σR sh)) (.cons xv (.cons sR (.cons shv ρ)))
    (.cons shv (.cons sR (.cons xv (.cons (sR, shv) ρ))))
    fun | .zero => rfl | .succ .zero => rfl | .succ (.succ .zero) => rfl
        | .succ (.succ (.succ _)) => rfl]
  refine bind_congr fun p => ?_
  simp only [map_eq_bind_pure_comp, Function.comp_def]
  congr 1
  rw [compRename_eval post1 (shPostRen (p := .prod t sh) (σH := .prod σR sh))
    (.cons p.1 (.cons xv (.cons sR ρ)))
    (.cons p.1 (.cons p (.cons shv (.cons sR (.cons xv (.cons (sR, shv) ρ))))))
    fun | .zero => rfl | .succ .zero => rfl | .succ (.succ .zero) => rfl
        | .succ (.succ (.succ _)) => rfl]
  refine bind_congr fun u => ?_
  exact compRename_eval post2 (shPostRen (p := .prod t sh) (σH := .prod σR sh))
    (.cons u (.cons xv (.cons sR ρ)))
    (.cons u (.cons p (.cons shv (.cons sR (.cons xv (.cons (sR, shv) ρ))))))
    fun | .zero => rfl | .succ .zero => rfl | .succ (.succ .zero) => rfl
        | .succ (.succ (.succ _)) => rfl

/-- Type of a fixed-state DSL step taking `fhst` and `arg` and returning `RSF`. -/
private abbrev FixedStep (arg : Ty pqSig) : Type :=
  ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
    Var Γ₁ authHybridStateFixedTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSF

/-- Support-level `idealSessions` preservation property for a `FixedStep`. -/
private abbrev FixedStepIdealS {arg : Ty pqSig} (step : FixedStep arg) : Prop :=
  ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} (fhst : Var Γ₁ authHybridStateFixedTy) (x : Var Γ₂ arg)
    [h₁ : Ext Γ₁ Δ] [Ext Γ₂ Δ] (env : Env Δ),
    ∀ rsf ∈ support ((step fhst x).eval env), rsf.2.1.2.2.2 = (env.get (h₁.wk fhst)).1.2.2.2

/-- Type of a state-rebuilder expression taking `(sE, fsE)` to `StR stTy`. -/
private abbrev RebuildFn (stTy : Ty pqSig) : Type :=
  ∀ {Γ : List (Ty pqAtomicSig)},
    Expr pqAtomicOps Γ (embedTy stTy) → Expr pqAtomicOps Γ authFixedShadowStTy →
    Expr pqAtomicOps Γ (StR stTy)

/-- Shared atomic base-arm combinator matching `ckBaseArmC` and `cpaBaseArmC` definitionally. -/
private abbrev fixedBaseArm (S : Setup) {stTy arg : Ty pqSig}
    (getFhst : ∀ {Γ : List (Ty pqAtomicSig)},
      Expr pqAtomicOps Γ (embedTy stTy) → Expr pqAtomicOps Γ authFixedAtomicTy)
    (rebuild : RebuildFn stTy) (step : FixedStep arg) {Γ : List (Ty pqAtomicSig)} :
    Comp pqAtomicOps pqAuthPrimIface (embedTy arg :: StR stTy :: Γ) (OutR S stTy) :=
  .bind (AuthCoreKArms.liftAuthPrim1
      (letV (.fst (.var .zero)) fun fhst =>
       letV (.snd (.var (.succ .zero))) fun x =>
       step fhst x)
      (.pair (getFhst (.fst .v1)) .v0))
    (.ret (.pair (.fst .v0) (rebuild (.fst .v2) (.pair (.snd .v0) (.snd .v2)))))

/-- Shared fixed-state handler metadata bundled across `prfCk` and `aeadCpa` dispatch lifts. -/
private structure FixedHandleCtx (S : Setup) (P : Primitives) (stTy : Ty pqSig) where
  idealS : (StR stTy).denote → IdealList
  getFhst : ∀ {Γ : List (Ty pqAtomicSig)},
    Expr pqAtomicOps Γ (embedTy stTy) → Expr pqAtomicOps Γ authFixedAtomicTy
  rebuild : RebuildFn stTy
  hGet : ∀ {Γ : List (Ty pqAtomicSig)} (sE : Expr pqAtomicOps Γ (embedTy stTy)) (ρ : Env Γ)
    (ro : roBothAvlTy.denote),
    (projVal authHybridStateFixedTy ((getFhst sE).eval ρ)).1.2.2.2 = idealS (sE.eval ρ, ro)
  hRebuild : ∀ {Γ : List (Ty pqAtomicSig)} (sE : Expr pqAtomicOps Γ (embedTy stTy))
    (fsE : Expr pqAtomicOps Γ authFixedShadowStTy) (ρ : Env Γ),
    idealS ((rebuild sE fsE).eval ρ) = (projVal authHybridStateFixedTy (fsE.eval ρ).1).1.2.2.2

/-- Lifts a `shadowBind2C` arm whose post-steps run `syncFixedShadowRespC` and `ctx.rebuild`. -/
private theorem shadowBind2C_sync_lift {S : Setup} {P : Primitives} {stTy : Ty pqSig}
    (ctx : FixedHandleCtx S P stTy) (cap : ℕ) {a : Ty pqAtomicSig}
    (pre : Comp pqAtomicOps pqAuthPrimIface [a, StR stTy, shA, (authCodec S).Q]
      (.prod (embedTy RSF) shA))
    (preN : ArmR S stTy a (embedTy RSF))
    (xv : a.denote) (sR : (StR stTy).denote) (qv : ((authCodec S).Q).denote)
    (hPre : simulateQ (primElim0 P) (pre.eval (.cons xv (.cons sR
        (.cons (embedVal idealShadowTy (shOf P (ctx.idealS sR))) (.cons qv .nil))))) =
      (fun tv => (tv, embedVal idealShadowTy
          (shOf P (projVal authHybridStateFixedTy tv.2).1.2.2.2))) <$>
        simulateQ (primElim0 P) (preN.eval (.cons xv (.cons sR (.cons qv .nil))))) :
    Prod.map id (mkShadowLift P ctx.idealS) <$>
      simulateQ (primElim0 P)
        ((Comp.bind (.bind preN (syncFixedShadowRespC cap .v0 (.snd .v2)))
          (.ret (.pair (.fst .v0) (ctx.rebuild (.fst .v2) (.snd .v0)))) :
          ArmR S stTy a (OutR S stTy)).eval (.cons xv (.cons sR (.cons qv .nil)))) =
    simulateQ (primElim0 P)
      ((shadowBind2C (t := embedTy RSF) pre (syncFixedShadowRespC cap .v0 (.snd .v2))
        (.ret (.pair (.fst .v0) (ctx.rebuild (.fst .v2) (.snd .v0)))) :
        ArmH S stTy a (OutH S stTy)).eval
        (.cons xv (.cons (mkShadowLift P ctx.idealS sR) (.cons qv .nil)))) := by
  rw [shadowBind2C_eval, simulateQ_bind, Comp.eval, Comp.eval, bind_assoc, simulateQ_bind, map_bind]
  refine bind_lift_congr hPre fun tv => sim_map_lift_const (primElim0 P) P ctx.idealS
    (projVal authHybridStateFixedTy tv.2).1.2.2.2 _ fun q hq => ?_
  rw [mem_support_bind_iff] at hq
  obtain ⟨u, hu, hq'⟩ := hq
  change q ∈ support (pure _) at hq'
  rw [mem_support_pure_iff] at hq'
  subst hq'
  dsimp only [syncFixedShadowRespC, Comp.eval] at hu
  rw [pure_bind, mem_support_bind_iff] at hu
  obtain ⟨_, _, hu2⟩ := hu
  simp only [Expr.eval, Env.get, Expr.v0, Expr.v1, mem_support_pure_iff] at hu2
  subst hu2
  exact ctx.hRebuild _ _ _

/-- Cross-context evaluation congruence for `syncRoBothC` on fixed-state RO caches. -/
private theorem syncRoBothC_fixed_eval_eq {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : ℕ) {Γ₁ Γ₂ : List (Ty pqAtomicSig)}
    (fhst1 : Expr pqAtomicOps Γ₁ authFixedAtomicTy) (rb1 : Expr pqAtomicOps Γ₁ roBothAvlTy)
    (fhst2 : Expr pqAtomicOps Γ₂ authFixedAtomicTy) (rb2 : Expr pqAtomicOps Γ₂ roBothAvlTy)
    (ρ₁ : Env Γ₁) (ρ₂ : Env Γ₂)
    (hfhst : fhst1.eval ρ₁ = fhst2.eval ρ₂) (hrb : rb1.eval ρ₁ = rb2.eval ρ₂) :
    (syncRoBothC (I := I) cap (fixedRoCacheE fhst1) (fixedRootRoCacheE fhst1) rb1).eval ρ₁ =
      (syncRoBothC (I := I) cap (fixedRoCacheE fhst2) (fixedRootRoCacheE fhst2) rb2).eval ρ₂ := by
  have hLift : ∀ {b : Ty pqSig} (e : Expr pqxdhOps [authHybridStateFixedTy] b),
      (liftExpr1 e fhst1).eval ρ₁ = (liftExpr1 e fhst2).eval ρ₂ := fun e => by
    dsimp only [liftExpr1, Expr.eval]
    rw [exprRename_eval _ _ (.cons (fhst1.eval ρ₁) .nil) _
        (fun | .zero => rfl | .succ v' => nomatch v'),
      exprRename_eval _ _ (.cons (fhst2.eval ρ₂) .nil) _
        (fun | .zero => rfl | .succ v' => nomatch v'), hfhst]
  have hRo : (fixedRoCacheE fhst1).eval ρ₁ = (fixedRoCacheE fhst2).eval ρ₂ := hLift _
  have hRoot : (fixedRootRoCacheE fhst1).eval ρ₁ = (fixedRootRoCacheE fhst2).eval ρ₂ := hLift _
  dsimp only [syncRoBothC]
  change (pure ((fixedRoCacheE fhst1).eval ρ₁, ((fixedRootRoCacheE fhst1).eval ρ₁, rb1.eval ρ₁)) >>= _) =
    (pure ((fixedRoCacheE fhst2).eval ρ₂, ((fixedRootRoCacheE fhst2).eval ρ₂, rb2.eval ρ₂)) >>= _)
  rw [pure_bind, pure_bind, hRo, hRoot, hrb]
  generalize (fixedRoCacheE fhst2).eval ρ₂ = rV
  generalize (fixedRootRoCacheE fhst2).eval ρ₂ = rtV
  let k0 : Comp pqAtomicOps I [.prod roListAtomicTy (.prod roRootListAtomicTy roBothAvlTy)]
      roBothAvlTy :=
    .bind (syncRoHeadB192C cap (.fst .v0) (.fst (.snd (.snd .v0))))
      (.bind (syncRoHeadPair32C cap (.fst (.snd .v1)) (.snd (.snd (.snd .v1))))
        (.ret (.pair .v1 .v0)))
  have hk : ∀ {Γ : List (Ty pqAtomicSig)},
      (.bind (syncRoHeadB192C cap (.fst .v0) (.fst (.snd (.snd .v0))))
        (.bind (syncRoHeadPair32C cap (.fst (.snd .v1)) (.snd (.snd (.snd .v1))))
          (.ret (.pair .v1 .v0))) :
        Comp pqAtomicOps I (.prod roListAtomicTy (.prod roRootListAtomicTy roBothAvlTy) :: Γ)
          roBothAvlTy) = compRename AuthCoreKArms.dropShadow0 k0 := rfl
  rw [hk (Γ := Γ₁), hk (Γ := Γ₂),
    compRename_eval k0 _ (.cons (rV, (rtV, rb2.eval ρ₂)) .nil) _ (fun | .zero => rfl),
    compRename_eval k0 _ (.cons (rV, (rtV, rb2.eval ρ₂)) .nil) _ (fun | .zero => rfl)]

/-- Lifts a `shadowInitC`-wrapped atomic initializer when every initial state has empty ideal
sessions. -/
private theorem kindInit_lift (P : Primitives) {inTy stTy : Ty pqSig}
    (initC : Comp pqxdhOps pqPrimIface [inTy] (.prod .unit stTy))
    (idealS : (StR stTy).denote → IdealList) (x : (embedTy inTy).denote)
    (hEmpty : ∀ v ∈ support (initC.eval (.cons (projVal inTy x) .nil)),
      ∀ ro, idealS (embedVal stTy v.2, ro) = []) :
    Prod.map id (mkShadowLift P idealS) <$>
        ((Comp.bind (mapComp tlAuthPrim initC)
          (.ret (.pair (.fst .v0) (.pair (.snd .v0) emptyRoBothAvlE))) :
          Comp pqAtomicOps pqAuthPrimIface [embedTy inTy] (.prod .unit (StR stTy))).eval
          (.cons x .nil)) =
      (shadowInitC (Comp.bind (mapComp tlAuthPrim initC)
          (.ret (.pair (.fst .v0) (.pair (.snd .v0) emptyRoBothAvlE))) :
          Comp pqAtomicOps pqAuthPrimIface [embedTy inTy] (.prod .unit (StR stTy))) .nil).eval
        (.cons x .nil) := by
  rw [shadowInitC_eval, map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  refine bind_congr_support _ _ _ fun p hp => ?_
  dsimp only [Comp.eval] at hp
  rw [mem_support_bind_iff] at hp
  obtain ⟨u, hu, hp2⟩ := hp
  rw [mapComp_eval_of_zero tlAuthPrim (fun _ => rfl) initC _, support_map, Set.mem_image] at hu
  obtain ⟨v0, hv0, rfl⟩ := hu
  simp only [Expr.eval, Env.get, Expr.v0, mem_support_pure_iff] at hp2
  subst hp2
  dsimp only [Function.comp_apply, Prod.map_apply, id_eq, mkShadowLift]
  rw [embedVal_snd, hEmpty v0 hv0]
  rfl

/-- Lifts a read-only-shadow `RSF` computation paired with `shOf P I0` when the eliminated
computation matches `mN₀` and every leaf of `mN₀` preserves `I0`. -/
private theorem sim_readOnly_rsf_lift (P : Primitives) (I0 : IdealList)
    (mH mN mN₀ : OracleComp PrimBaseSpec RSF.denote)
    (hElim : simulateQ (primElim0 P) mH = simulateQ (primElim0 P) mN)
    (hCongr : mN = mN₀)
    (hLeaves : HoldsOnLeaves (fun rsf => rsf.2.1.2.2.2 = I0) mN₀) :
    embedVal (.prod RSF idealShadowTy) <$>
        simulateQ (primElim0 P) (mH >>= fun r => pure (r, shOf P I0)) =
      (fun tv : (embedTy RSF).denote =>
          (tv, embedVal idealShadowTy (shOf P (projVal authHybridStateFixedTy tv.2).1.2.2.2))) <$>
        (embedVal RSF <$> simulateQ (primElim0 P) mN₀) := by
  rw [simulateQ_bind, hElim, map_bind, Functor.map_map, map_eq_bind_pure_comp]
  refine bind_eq_bind_support (congrArg (simulateQ (primElim0 P)) hCongr) fun rsf hrsf => ?_
  have hLeaf := AllLeaves_mem_support (allLeaves_of_holdsOnLeaves hLeaves)
    (mem_support_simulateQ (primElim0 P) _ hrsf)
  simp only [simulateQ_pure, map_pure, Function.comp_apply]
  exact congrArg pure (embed_sh_projVal P rsf rsf.2 I0 hLeaf)

/-- Output wrapper data for `fixedHandle_dispatch_lift`, unifying identity wrapping (`prfCk`,
`cpaPost`) and `.inl`-sum wrapping (`cpaPre`). -/
private structure FixedWrapCtx {S : Setup} {P : Primitives} {stTy : Ty pqSig}
    (ctx : FixedHandleCtx S P stTy) (outR outH : Ty pqAtomicSig) (sR : (StR stTy).denote) where
  liftOut : outR.denote → outH.denote
  wrapN : ∀ {a : Ty pqAtomicSig}, ArmR S stTy a (OutR S stTy) → ArmR S stTy a outR
  wrapH : ∀ {a : Ty pqAtomicSig}, ArmH S stTy a (OutH S stTy) → ArmH S stTy a outH
  hWrap : ∀ {a : Ty pqAtomicSig} (m : ArmR S stTy a (OutR S stTy))
    (mH : ArmH S stTy a (OutH S stTy)),
    ArmLift S P (mkShadowLift P ctx.idealS) (Prod.map id (mkShadowLift P ctx.idealS)) sR m mH →
    ArmLift S P (mkShadowLift P ctx.idealS) liftOut sR (wrapN m) (wrapH mH)

/-- Identity output wrapper for `prfCkKindHandle_lift` and `cpaKindHandlePost_lift`. -/
private abbrev idWrapCtx {S : Setup} {P : Primitives} {stTy : Ty pqSig}
    (ctx : FixedHandleCtx S P stTy) (sR : (StR stTy).denote) :
    FixedWrapCtx ctx (OutR S stTy) (OutH S stTy) sR where
  liftOut := Prod.map id (mkShadowLift P ctx.idealS)
  wrapN := id
  wrapH := id
  hWrap _ _ h := h

/-- Lifts any shadow-oblivious arm wrapped by `w` and `shadowArmC`. -/
private theorem fixedShadowArm_lift {S : Setup} {P : Primitives} {stTy : Ty pqSig}
    {ctx : FixedHandleCtx S P stTy} {outR outH : Ty pqAtomicSig} {sR : (StR stTy).denote}
    (w : FixedWrapCtx ctx outR outH sR) {a : Ty pqAtomicSig} (arm : ArmR S stTy a (OutR S stTy))
    (hPres : ∀ xv qv p, p ∈ support (arm.eval (.cons xv (.cons sR (.cons qv .nil)))) →
      ctx.idealS p.2 = ctx.idealS sR) :
    ArmLift S P (mkShadowLift P ctx.idealS) w.liftOut sR (w.wrapN arm) (w.wrapH (shadowArmC arm)) :=
  w.hWrap arm (shadowArmC arm) fun xv qv => by
    rw [shadowArmC_eval]
    exact sim_map_lift_const (primElim0 P) P ctx.idealS (ctx.idealS sR) _ (hPres xv qv)

/-- Lifts a fixed-state base arm wrapped by `w` and `shadowArmC`. -/
private theorem fixedBaseArm_lift {S : Setup} {P : Primitives} {stTy : Ty pqSig}
    {ctx : FixedHandleCtx S P stTy} {outR outH : Ty pqAtomicSig} {sR : (StR stTy).denote}
    (w : FixedWrapCtx ctx outR outH sR) {arg : Ty pqSig} (step : FixedStep arg)
    (hStep : FixedStepIdealS step) :
    ArmLift S P (mkShadowLift P ctx.idealS) w.liftOut sR
      (w.wrapN (fixedBaseArm S ctx.getFhst ctx.rebuild step))
      (w.wrapH (shadowArmC (fixedBaseArm S ctx.getFhst ctx.rebuild step))) := by
  intro xv qv
  refine fixedShadowArm_lift w _ (fun xv' qv' p hp => ?_) xv qv
  obtain ⟨u, hu, rfl⟩ := mem_support_bind_ret _ _ _ p hp
  rw [liftAuthPrim1_eval, support_map, Set.mem_image] at hu
  obtain ⟨rsf, hrsf, rfl⟩ := hu
  simp only [letV_eval, Expr.v0, Expr.v1, Expr.eval, Env.get] at hrsf
  rw [projVal_pair (a := authHybridStateFixedTy) (b := arg)] at hrsf
  dsimp only [Expr.eval, Env.get, Expr.v0, Expr.v2]
  rw [ctx.hRebuild]
  simp only [Expr.eval, Env.get]
  have hEq := hStep (Γ₁ := [authHybridStateFixedTy, .prod authHybridStateFixedTy arg])
    (Γ₂ := [arg, authHybridStateFixedTy, .prod authHybridStateFixedTy arg])
    .zero .zero _ rsf (by with_reducible exact hrsf)
  rw [embedVal_snd, projVal_embedVal, hEq]
  exact ctx.hGet (.fst .v1) (.cons xv' (.cons sR (.cons qv' .nil))) sR.2

/-- Lifts a fixed-state RO arm wrapped by `w` and `shadowArmC`. -/
private theorem fixedRoArm_lift {S : Setup} {P : Primitives} {stTy : Ty pqSig}
    {ctx : FixedHandleCtx S P stTy} {outR outH : Ty pqAtomicSig} {sR : (StR stTy).denote}
    (w : FixedWrapCtx ctx outR outH sR) {a : Ty pqAtomicSig}
    (roArm : Comp pqAtomicOps pqAuthPrimIface [a, StR stTy, (authCodec S).Q]
      (.prod (authCodec S).R authFixedShadowStTy))
    (hArm : ∀ xv qv roOut, roOut ∈ support (roArm.eval (.cons xv (.cons sR (.cons qv .nil)))) →
      (projVal authHybridStateFixedTy roOut.2.1).1.2.2.2 =
        (projVal authHybridStateFixedTy
          ((ctx.getFhst (.fst .v1)).eval (.cons xv (.cons sR (.cons qv .nil))))).1.2.2.2) :
    ArmLift S P (mkShadowLift P ctx.idealS) w.liftOut sR
      (w.wrapN (.bind roArm (.ret (.pair (.fst .v0) (ctx.rebuild (.fst .v2) (.snd .v0))))))
      (w.wrapH (shadowArmC (.bind roArm
        (.ret (.pair (.fst .v0) (ctx.rebuild (.fst .v2) (.snd .v0))))))) := by
  intro xv qv
  refine fixedShadowArm_lift w _ (fun xv' qv' p hp => ?_) xv qv
  obtain ⟨roOut, hro, rfl⟩ := mem_support_bind_ret _ _ _ p hp
  dsimp only [Expr.eval, Env.get, Expr.v0, Expr.v2]
  rw [ctx.hRebuild]
  exact (hArm xv' qv' roOut hro).trans
    (ctx.hGet (.fst .v1) (.cons xv' (.cons sR (.cons qv' .nil))) sR.2)

/-- Shared 12-arm `dispatchAuthQ` lift combinator handling all 8 non-session arms (`initPrin`,
`corruptIK`, `genSPK`, `genOPK`, `roQuery`, `roRootQuery`, `revealDhSecrets`, `registerKey`)
uniformly across `prfCkKindHandleC`, `cpaKindHandlePostC`, and `cpaKindHandlePreC`. -/
private theorem fixedHandle_dispatch_lift {S : Setup} {P : Primitives} {stTy : Ty pqSig}
    {ctx : FixedHandleCtx S P stTy} {outR outH : Ty pqAtomicSig} {sR : (StR stTy).denote}
    (w : FixedWrapCtx ctx outR outH sR) (F : AuthKindFuels) (t : AuthQuery S)
    {a5 a6 : ArmR S stTy authSendQAtomicTy outR} {a7 a8 : ArmR S stTy authRecvQAtomicTy outR}
    {a11 : ArmR S stTy .unit outR}
    {a5' a6' : ArmH S stTy authSendQAtomicTy outH} {a7' a8' : ArmH S stTy authRecvQAtomicTy outH}
    (h5 : ArmLift S P (mkShadowLift P ctx.idealS) w.liftOut sR a5 a5')
    (h6 : ArmLift S P (mkShadowLift P ctx.idealS) w.liftOut sR a6 a6')
    (h7 : ArmLift S P (mkShadowLift P ctx.idealS) w.liftOut sR a7 a7')
    (h8 : ArmLift S P (mkShadowLift P ctx.idealS) w.liftOut sR a8 a8')
    (h11 : ∀ xv qv, a11.eval (.cons xv (.cons sR (.cons qv .nil))) =
      (w.wrapN (.ret (.pair aNoneAtomicE .v1))).eval (.cons xv (.cons sR (.cons qv .nil)))) :
    simulateQ (primElim0 P) (w.liftOut <$>
      (dispatchAuthQ (.var (.succ .zero))
        (w.wrapN (fixedBaseArm S ctx.getFhst ctx.rebuild (fun fhst u => initPrin1KeyFixedKB F fhst u)))
        (w.wrapN (fixedBaseArm S ctx.getFhst ctx.rebuild (fun fhst u => corruptFixedKB F fhst u)))
        (w.wrapN (fixedBaseArm S ctx.getFhst ctx.rebuild (fun fhst x => genSpkFixedKB F fhst x)))
        (w.wrapN (fixedBaseArm S ctx.getFhst ctx.rebuild (fun fhst x => genOpkFixedKB F fhst x)))
        a5 a6 a7 a8
        (w.wrapN (.bind (roFixedShadowArmC aiAuthPrim F.K_cap
            (.pair (ctx.getFhst (.fst .v1)) (.snd .v1)) .v0)
          (.ret (.pair (.fst .v0) (ctx.rebuild (.fst .v2) (.snd .v0))))))
        (w.wrapN (.bind (roRootFixedShadowArmC aiAuthPrim F.K_cap
            (.pair (ctx.getFhst (.fst .v1)) (.snd .v1)) .v0)
          (.ret (.pair (.fst .v0) (ctx.rebuild (.fst .v2) (.snd .v0))))))
        a11
        (w.wrapN (fixedBaseArm S ctx.getFhst ctx.rebuild (fun fhst sk => registerFixedKB fhst sk)))).eval
        (.cons sR (.cons ((authCodec S).qenc t) .nil))) =
    simulateQ (primElim0 P)
      ((dispatchAuthQ (.var (.succ .zero))
        (w.wrapH (shadowArmC (fixedBaseArm S ctx.getFhst ctx.rebuild
          (fun fhst u => initPrin1KeyFixedKB F fhst u))))
        (w.wrapH (shadowArmC (fixedBaseArm S ctx.getFhst ctx.rebuild
          (fun fhst u => corruptFixedKB F fhst u))))
        (w.wrapH (shadowArmC (fixedBaseArm S ctx.getFhst ctx.rebuild
          (fun fhst x => genSpkFixedKB F fhst x))))
        (w.wrapH (shadowArmC (fixedBaseArm S ctx.getFhst ctx.rebuild
          (fun fhst x => genOpkFixedKB F fhst x))))
        a5' a6' a7' a8'
        (w.wrapH (shadowArmC (.bind (roFixedShadowArmC aiAuthPrim F.K_cap
            (.pair (ctx.getFhst (.fst .v1)) (.snd .v1)) .v0)
          (.ret (.pair (.fst .v0) (ctx.rebuild (.fst .v2) (.snd .v0)))))))
        (w.wrapH (shadowArmC (.bind (roRootFixedShadowArmC aiAuthPrim F.K_cap
            (.pair (ctx.getFhst (.fst .v1)) (.snd .v1)) .v0)
          (.ret (.pair (.fst .v0) (ctx.rebuild (.fst .v2) (.snd .v0)))))))
        (w.wrapH (shadowArmC (.ret (.pair aNoneAtomicE .v1))))
        (w.wrapH (shadowArmC (fixedBaseArm S ctx.getFhst ctx.rebuild
          (fun fhst sk => registerFixedKB fhst sk))))).eval
        (.cons (mkShadowLift P ctx.idealS sR) (.cons ((authCodec S).qenc t) .nil))) := by
  rw [simulateQ_map]
  refine (congrArg (fun m => w.liftOut <$> simulateQ (primElim0 P) m)
      (dispatchAuthQ_eval_qenc (Γ := [StR stTy, (authCodec S).Q])
        (.var (.succ .zero)) (.cons sR (.cons ((authCodec S).qenc t) .nil)) t rfl
        _ _ _ _ _ _ _ _ _ _ _ _)).trans
    (Eq.trans ?_ (congrArg (simulateQ (primElim0 P))
      (dispatchAuthQ_eval_qenc (Γ := [StH stTy, (authCodec S).Q])
        (.var (.succ .zero)) (.cons (mkShadowLift P ctx.idealS sR) (.cons ((authCodec S).qenc t) .nil))
        t rfl _ _ _ _ _ _ _ _ _ _ _ _).symm))
  dsimp only [dispatchAuthQEval]
  rcases (authCodec S).qenc t with xv | xv | xv | xv | xv | xv | xv | xv | xv | xv | xv | xv
  · exact fixedBaseArm_lift w
      (fun fhst u => initPrin1KeyFixedKB F fhst u) (initPrin1KeyFixedKB_idealS F) xv _
  · exact fixedBaseArm_lift w
      (fun fhst u => corruptFixedKB F fhst u) (corruptFixedKB_idealS F) xv _
  · exact fixedBaseArm_lift w
      (fun fhst x => genSpkFixedKB F fhst x) (genSpkFixedKB_idealS F) xv _
  · exact fixedBaseArm_lift w
      (fun fhst x => genOpkFixedKB F fhst x) (genOpkFixedKB_idealS F) xv _
  · exact h5 xv _
  · exact h6 xv _
  · exact h7 xv _
  · exact h8 xv _
  · exact fixedRoArm_lift w
      (roFixedShadowArmC aiAuthPrim F.K_cap (.pair (ctx.getFhst (.fst .v1)) (.snd .v1)) .v0)
      (fun _ _ roOut hro => roFixedShadowArmC_idealS aiAuthPrim F.K_cap _ _ _ roOut hro) xv _
  · exact fixedRoArm_lift w
      (roRootFixedShadowArmC aiAuthPrim F.K_cap (.pair (ctx.getFhst (.fst .v1)) (.snd .v1)) .v0)
      (fun _ _ roOut hro => roRootFixedShadowArmC_idealS aiAuthPrim F.K_cap _ _ _ roOut hro) xv _
  · refine (congrArg (fun m => w.liftOut <$> simulateQ (primElim0 P) m) (h11 xv _)).trans
      (fixedShadowArm_lift w _ (fun _ _ p hp => ?_) xv _)
    change p ∈ support (pure _) at hp
    rw [mem_support_pure_iff] at hp
    subst hp
    rfl
  · exact fixedBaseArm_lift w (fun fhst sk => registerFixedKB fhst sk) registerFixedKB_idealS xv _

end ShadowWrapCombinators

/-! ## 2. Cross-context congruence (`ceAuto`) and `idealSessions` leaf preservation for `ck` & `cpa` -/

section CrossCtxAndLeaves

section CeLemmas

variable {S : Setup} {K K_on K_ro : ℕ} {opk allowPause : Bool}
  {Δ' Δ Γ₁' Γ₁ Γ₂' Γ₂ Γ₃' Γ₃ Γ₄' Γ₄ : List (Ty pqSig)} {ρ' : Env Δ'} {ρ : Env Δ}

/-- Cross-context evaluation congruence for a meta-level `if P then a else b` expression. -/
private theorem ee_ite_prop {α : Ty pqSig} {P : Prop} [Decidable P]
    {a' b' : Expr pqxdhOps Δ' α} {a b : Expr pqxdhOps Δ α}
    (ha : a'.eval ρ' = a.eval ρ) (hb : b'.eval ρ' = b.eval ρ) :
    (if P then a' else b').eval ρ' = (if P then a else b).eval ρ := by
  split_ifs
  · exact ha
  · exact hb

/-- Cross-context evaluation congruence for a meta-level `if P then a else b` computation. -/
private theorem ce_ite_prop {α : Ty pqSig} {P : Prop} [Decidable P]
    {a' b' : Comp pqxdhOps pqPrimIface Δ' α} {a b : Comp pqxdhOps pqPrimIface Δ α}
    (ha : a'.eval ρ' = a.eval ρ) (hb : b'.eval ρ' = b.eval ρ) :
    (if P then a' else b').eval ρ' = (if P then a else b).eval ρ := by
  split_ifs
  · exact ha
  · exact hb

/-- Cross-context evaluation congruence for `AuthCoreKArmsBase.authCkSendKB`. -/
private theorem authCkSendKB_ce
    {idx' : Var Γ₁' .nat} {idx : Var Γ₁ .nat} [Ext Γ₁' Δ'] [Ext Γ₁ Δ]
    {chalP' : Var Γ₂' (.prod (B 32) (B 32))} {chalP : Var Γ₂ (.prod (B 32) (B 32))}
    [Ext Γ₂' Δ'] [Ext Γ₂ Δ]
    {fhst' : Var Γ₃' authHybridStateFixedTy} {fhst : Var Γ₃ authHybridStateFixedTy}
    [Ext Γ₃' Δ'] [Ext Γ₃ Δ]
    {x' : Var Γ₄' sendQTy} {x : Var Γ₄ sendQTy} [Ext Γ₄' Δ'] [Ext Γ₄ Δ]
    (hidx : ρ'.get (Ext.wk idx') = ρ.get (Ext.wk idx))
    (hchal : ρ'.get (Ext.wk chalP') = ρ.get (Ext.wk chalP))
    (hfhst : ρ'.get (Ext.wk fhst') = ρ.get (Ext.wk fhst))
    (hx : ρ'.get (Ext.wk x') = ρ.get (Ext.wk x)) :
    (AuthCoreKArmsBase.authCkSendKB S K_on K_ro opk idx' chalP' fhst' x').eval ρ' =
      (AuthCoreKArmsBase.authCkSendKB S K_on K_ro opk idx chalP fhst x).eval ρ := by
  ceAuto [ee_ite_prop, findHonestC_ce, isAdvRegC_ce, isGameSpkC_ce, isGameOpkC_ce,
    koskBundleOkC_ce, resolveSigPkC_ce, checkBundleSpkHonIdealC_ce, hkdfRoC_ce, rootRoC_ce,
    sampAtCkC_ce, finishAuthHybridSendC_ce]

/-- Cross-context evaluation congruence for `AuthCoreKArmsBase.authCkRecvKB`. -/
private theorem authCkRecvKB_ce
    {idx' : Var Γ₁' .nat} {idx : Var Γ₁ .nat} [Ext Γ₁' Δ'] [Ext Γ₁ Δ]
    {chalP' : Var Γ₂' (.prod (B 32) (B 32))} {chalP : Var Γ₂ (.prod (B 32) (B 32))}
    [Ext Γ₂' Δ'] [Ext Γ₂ Δ]
    {fhst' : Var Γ₃' authHybridStateFixedTy} {fhst : Var Γ₃ authHybridStateFixedTy}
    [Ext Γ₃' Δ'] [Ext Γ₃ Δ]
    {x' : Var Γ₄' recvQTy} {x : Var Γ₄ recvQTy} [Ext Γ₄' Δ'] [Ext Γ₄ Δ]
    (hidx : ρ'.get (Ext.wk idx') = ρ.get (Ext.wk idx))
    (hchal : ρ'.get (Ext.wk chalP') = ρ.get (Ext.wk chalP))
    (hfhst : ρ'.get (Ext.wk fhst') = ρ.get (Ext.wk fhst))
    (hx : ρ'.get (Ext.wk x') = ρ.get (Ext.wk x)) :
    (AuthCoreKArmsBase.authCkRecvKB S K_on K_ro opk idx' chalP' fhst' x').eval ρ' =
      (AuthCoreKArmsBase.authCkRecvKB S K_on K_ro opk idx chalP fhst x).eval ρ := by
  ceAuto [findHonestC_ce, isAdvRegC_ce, isGameSpkC_ce, isGameOpkC_ce, koskBundleOkC_ce,
    resolveSigPkC_ce, checkBundleSpkHonIdealC_ce, hkdfRoC_ce, rootRoC_ce, sampAtCkC_ce,
    finishAuthHybridSendC_ce, koskSenderOkC_ce, matchSentOPKC_ce, matchSentNoOPKC_ce,
    matchIdealAuthHandshakeC_ce, recvFinishTagRunC_ce, prepareAuthHybridRecvC_ce]

/-- Cross-context evaluation congruence for `finishCpaC`. -/
private theorem finishCpaC_ce
    {fhst' : Var Γ₁' authHybridStateFixedTy} {fhst : Var Γ₁ authHybridStateFixedTy}
    [Ext Γ₁' Δ'] [Ext Γ₁ Δ]
    {fr' id' : Expr pqxdhOps Δ' .bool} {fr id : Expr pqxdhOps Δ .bool}
    {p' : Expr pqxdhOps Δ' cpaPayloadTy} {p : Expr pqxdhOps Δ cpaPayloadTy}
    {ct' : Expr pqxdhOps Δ' (B authMaxWireLen)} {ct : Expr pqxdhOps Δ (B authMaxWireLen)}
    (hfhst : ρ'.get (Ext.wk fhst') = ρ.get (Ext.wk fhst))
    (hfr : fr'.eval ρ' = fr.eval ρ) (hid : id'.eval ρ' = id.eval ρ)
    (hp : p'.eval ρ' = p.eval ρ) (hct : ct'.eval ρ' = ct.eval ρ) :
    (finishCpaC fhst' fr' id' p' ct').eval ρ' = (finishCpaC fhst fr id p ct).eval ρ := by
  ceAuto []

/-- Cross-context evaluation congruence for `AuthCoreKArmsBase.cpaSendSlotKB`. -/
private theorem cpaSendSlotKB_ce
    {idx' : Var Γ₁' .nat} {idx : Var Γ₁ .nat} [Ext Γ₁' Δ'] [Ext Γ₁ Δ]
    {ns' : Var Γ₂' .nat} {ns : Var Γ₂ .nat} [Ext Γ₂' Δ'] [Ext Γ₂ Δ]
    {fhst' : Var Γ₃' authHybridStateFixedTy} {fhst : Var Γ₃ authHybridStateFixedTy}
    [Ext Γ₃' Δ'] [Ext Γ₃ Δ]
    {x' : Var Γ₄' sendQTy} {x : Var Γ₄ sendQTy} [Ext Γ₄' Δ'] [Ext Γ₄ Δ]
    (hidx : ρ'.get (Ext.wk idx') = ρ.get (Ext.wk idx))
    (hns : ρ'.get (Ext.wk ns') = ρ.get (Ext.wk ns))
    (hfhst : ρ'.get (Ext.wk fhst') = ρ.get (Ext.wk fhst))
    (hx : ρ'.get (Ext.wk x') = ρ.get (Ext.wk x)) :
    (AuthCoreKArmsBase.cpaSendSlotKB S K_on K_ro opk allowPause idx' ns' fhst' x').eval ρ' =
      (AuthCoreKArmsBase.cpaSendSlotKB S K_on K_ro opk allowPause idx ns fhst x).eval ρ := by
  ceAuto [ee_ite_prop, findHonestC_ce, koskBundleOkC_ce, checkBundleProvenanceExactC_ce,
    spkHonIdealFromPeerC_ce, hkdfRoC_ce, rootRoC_ce, finishCpaC_ce]
  cases allowPause
  all_goals ceAuto [finishCpaC_ce]

/-- Cross-context evaluation congruence for `AuthPrfKArmsRefine.cpaRecvTailK`. -/
private theorem cpaRecvTailK_ce
    {Γst' Γst Γsec' Γsec ΓbE' ΓbE Γmsg' Γmsg Γun' Γun Γca' Γca Γrc' Γrc Γrc2' Γrc2
     ΓhD' ΓhD Γhdr' Γhdr ΓkE' ΓkE Γkjo' Γkjo Γkc' Γkc Γm' Γm : List (Ty pqSig)}
    {st' : Var Γst' authStateTy} {st : Var Γst authStateTy} [Ext Γst' Δ'] [Ext Γst Δ]
    {sec' : Var Γsec' (B 192)} {sec : Var Γsec (B 192)} [Ext Γsec' Δ'] [Ext Γsec Δ]
    {bE' : Var ΓbE' spkBundleEntryTy} {bE : Var ΓbE spkBundleEntryTy} [Ext ΓbE' Δ'] [Ext ΓbE Δ]
    {msg' : Var Γmsg' preKeyMsgTy} {msg : Var Γmsg preKeyMsgTy} [Ext Γmsg' Δ'] [Ext Γmsg Δ]
    {un' : Var Γun' .bool} {un : Var Γun .bool} [Ext Γun' Δ'] [Ext Γun Δ]
    {ca' : Var Γca' authMkSaltCacheTy} {ca : Var Γca authMkSaltCacheTy} [Ext Γca' Δ'] [Ext Γca Δ]
    {rc' : Var Γrc' .nat} {rc : Var Γrc .nat} [Ext Γrc' Δ'] [Ext Γrc Δ]
    {rc2' : Var Γrc2' .nat} {rc2 : Var Γrc2 .nat} [Ext Γrc2' Δ'] [Ext Γrc2 Δ]
    {hD' : Var ΓhD' authHybridStateTy} {hD : Var ΓhD authHybridStateTy} [Ext ΓhD' Δ'] [Ext ΓhD Δ]
    {hdr' : Var Γhdr' handshakeHdrTy} {hdr : Var Γhdr handshakeHdrTy} [Ext Γhdr' Δ'] [Ext Γhdr Δ]
    {kE' : Var ΓkE' principalEntryTy} {kE : Var ΓkE principalEntryTy} [Ext ΓkE' Δ'] [Ext ΓkE Δ]
    {kjo' : Var Γkjo' (.prod .nat (.prod .nat .nat))}
    {kjo : Var Γkjo (.prod .nat (.prod .nat .nat))} [Ext Γkjo' Δ'] [Ext Γkjo Δ]
    {kc' : Var Γkc' (.prod .bool (.list (.prod .nat (.prod (.base .u32) (.prod (.base .u32) (B 32))))))}
    {kc : Var Γkc (.prod .bool (.list (.prod .nat (.prod (.base .u32) (.prod (.base .u32) (B 32))))))}
    [Ext Γkc' Δ'] [Ext Γkc Δ]
    {m' : Var Γm' (.opt idealAuthSessionTy)} {m : Var Γm (.opt idealAuthSessionTy)}
    [Ext Γm' Δ'] [Ext Γm Δ]
    (hst : ρ'.get (Ext.wk st') = ρ.get (Ext.wk st))
    (hsec : ρ'.get (Ext.wk sec') = ρ.get (Ext.wk sec))
    (hbE : ρ'.get (Ext.wk bE') = ρ.get (Ext.wk bE))
    (hmsg : ρ'.get (Ext.wk msg') = ρ.get (Ext.wk msg))
    (hun : ρ'.get (Ext.wk un') = ρ.get (Ext.wk un))
    (hca : ρ'.get (Ext.wk ca') = ρ.get (Ext.wk ca))
    (hrc : ρ'.get (Ext.wk rc') = ρ.get (Ext.wk rc))
    (hrc2 : ρ'.get (Ext.wk rc2') = ρ.get (Ext.wk rc2))
    (hhD : ρ'.get (Ext.wk hD') = ρ.get (Ext.wk hD))
    (hhdr : ρ'.get (Ext.wk hdr') = ρ.get (Ext.wk hdr))
    (hkE : ρ'.get (Ext.wk kE') = ρ.get (Ext.wk kE))
    (hkjo : ρ'.get (Ext.wk kjo') = ρ.get (Ext.wk kjo))
    (hkc : ρ'.get (Ext.wk kc') = ρ.get (Ext.wk kc))
    (hm : ρ'.get (Ext.wk m') = ρ.get (Ext.wk m)) :
    (cpaRecvTailK S K_on K_ro opk st' sec' bE' msg' un' ca' rc' rc2' hD' hdr' kE' kjo' kc' m').eval ρ' =
      (cpaRecvTailK S K_on K_ro opk st sec bE msg un ca rc rc2 hD hdr kE kjo kc m).eval ρ := by
  ceAuto [ee_ite_prop, findHonestC_ce, hkdfRoC_ce, rootRoC_ce]

/-- Cross-context evaluation congruence for `AuthCoreKArmsBase.cpaRecvKC`. -/
private theorem cpaRecvKC_ce
    {fhst' : Var Γ₁' authHybridStateFixedTy} {fhst : Var Γ₁ authHybridStateFixedTy}
    [Ext Γ₁' Δ'] [Ext Γ₁ Δ]
    {x' : Var Γ₂' recvQTy} {x : Var Γ₂ recvQTy} [Ext Γ₂' Δ'] [Ext Γ₂ Δ]
    (hfhst : ρ'.get (Ext.wk fhst') = ρ.get (Ext.wk fhst))
    (hx : ρ'.get (Ext.wk x') = ρ.get (Ext.wk x)) :
    (AuthCoreKArmsBase.cpaRecvKC S K_on K_ro opk fhst' x').eval ρ' =
      (AuthCoreKArmsBase.cpaRecvKC S K_on K_ro opk fhst x).eval ρ := by
  unfold AuthCoreKArmsBase.cpaRecvKC
  iterate 39 first
    | refine ce_bind (by ceAuto [ce_ite_prop, koskSenderOkC_ce, findHonestC_ce,
        matchIdealAuthHandshakeC_ce]) fun _ => ?_
    | refine ce_ite (by ceAuto [ee_ite_prop]) (by ceAuto []) ?_
    | refine ce_caseOpt (by ceAuto []) (by ceAuto []) fun _ => ?_
    | refine ce_caseSum (by ceAuto []) (fun _ => by ceAuto []) fun _ => ?_
  exact cpaRecvTailK_ce rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

end CeLemmas

/-- Walks `letV`/`bindV`/`ite`/`caseOptV`/`caseSumV` binders discharging early-abort branches with
`hAb`. -/
local macro "hl_walk" hAb:term : tactic => `(tactic|
  repeat' first
  | (refine hl_letV' fun _ => ?_)
  | (refine hl_bindV' fun _ => ?_)
  | (refine hl_ite' $hAb ?_)
  | (refine hl_caseOptV' $hAb fun _ => ?_)
  | (refine hl_caseSumV' (fun _ => $hAb) fun _ => ?_))

/-- Propagates a leaf predicate through `bindV c fun x => .ret (f x)` when `f` preserves it. -/
private theorem hl_bind_ret_leaves {Γ : List PT} {a b : PT} {P : a.denote → Prop}
    {Q : b.denote → Prop} {c : Comp pqxdhOps pqPrimIface Γ a}
    {f : Var (a :: Γ) a → Expr pqxdhOps (a :: Γ) b} {ρ : Env Γ}
    (hc : HoldsOnLeaves P (c.eval ρ))
    (hf : ∀ x, P x → Q ((f .zero).eval (.cons x ρ)) := by exact fun _ h => h) :
    HoldsOnLeaves Q ((bindV c fun x => .ret (f x)).eval ρ) :=
  hl_bindV_leaves hc fun x hx => HoldsOnLeaves.pure (hf x hx)

/-- Local transparent predicate stating that a `recvFinishTagTy` payload preserves ideal sessions `I0`
(needed because `AuthPrfMkKHRefine.TagIdealEq` is opaque across module boundaries). -/
private def LocalTagIdealEq (I0 : IdealList) : recvFinishTagTy.denote → Prop
  | .inl opkT => opkT.2.2.2.2.2.2.2.2.2 = I0
  | .inr noOpkT => noOpkT.2.2.2.2.2.2.2.2 = I0

/-- Every leaf of `recvFinishTagRunC` preserves ideal sessions `I0` when its finish tag does. -/
private theorem recvFinishTagRunC_localIdealS (S : Setup) (K : ℕ) {I0 : IdealList}
    {Γ₁ Δ : List PT} (tag : Var Γ₁ recvFinishTagTy) [h₁ : Ext Γ₁ Δ]
    (res? : Expr pqxdhOps Δ recvFinishResTy) (ρ : Env Δ)
    (hTag : LocalTagIdealEq I0 (ρ.get (h₁.wk tag))) :
    HoldsOnLeaves (fun p => p.2.2.2.2 = I0) ((recvFinishTagRunC S K tag res?).eval ρ) := by
  unfold recvFinishTagRunC
  refine hl_letV' fun _ => hl_caseSumV_eq (fun opkT hT => ?_) (fun noOpkT hT => ?_)
  on_goal 1 =>
    have hT' : ρ.get (h₁.wk tag) = .inl opkT := by simpa [v, Expr.eval] using hT
    rw [hT'] at hTag
    iterate 6 refine hl_letV' fun _ => ?_
  on_goal 2 =>
    have hT' : ρ.get (h₁.wk tag) = .inr noOpkT := by simpa [v, Expr.eval] using hT
    rw [hT'] at hTag
    iterate 5 refine hl_letV' fun _ => ?_
  all_goals
    refine hl_letV_eq' fun hstDec hhst => ?_
    have hhstI : hstDec.2.2.2 = I0 := by
      simpa [v, Expr.eval] using
        (congrArg (fun q : authHybridStateTy.denote => q.2.2.2) hhst).trans hTag
    refine hl_letV' fun _ => hl_caseOptV' (hl_ret' (by simpa [v, Expr.eval] using hhstI)) fun _ => ?_
    iterate 6 refine hl_letV' fun _ => ?_
    try refine hl_letV' fun _ => ?_
    refine hl_bindV' fun _ => hl_caseOptV'
      (hl_ret' (by simpa [ahsUpd, ahsMk, ahsIdealSessions, v, Expr.eval] using hhstI)) fun _ =>
      hl_ite' (hl_letV' fun _ => hl_bindV' fun _ => hl_letV' fun _ =>
        hl_ret' (by simpa [ahsUpd, ahsMk, ahsIdealSessions, v, Expr.eval] using hhstI))
      (hl_ret' (by simpa [ahsUpd, ahsMk, ahsIdealSessions, v, Expr.eval] using hhstI))

/-- Every `some prep` leaf of `prepareAuthHybridRecvC` carries a finish tag preserving `hst`'s ideal
sessions. -/
private theorem prepareAuthHybridRecvC_localIdealS (S : Setup) (K : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List PT} (hst : Var Γ₁ authHybridStateTy) (x : Var Γ₂ recvQTy)
    [h₁ : Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ) :
    HoldsOnLeaves
      (fun prep? => ∀ prep, prep? = some prep → LocalTagIdealEq (ρ.get (h₁.wk hst)).2.2.2
        prep.2.2.2.2.2.2.2.2.2)
      ((prepareAuthHybridRecvC S K opk hst x).eval ρ) := by
  let I0 := (ρ.get (h₁.wk hst)).2.2.2
  let PPrep : (Ty.opt preparedAuthRecvTy).denote → Prop :=
    fun prep? => ∀ prep, prep? = some prep → LocalTagIdealEq I0 prep.2.2.2.2.2.2.2.2.2
  have hNone : ∀ {Γ' : List PT} (ρ' : Env Γ'),
      HoldsOnLeaves PPrep
        ((Comp.ret (I := pqPrimIface) (Expr.none : Expr pqxdhOps Γ' (.opt preparedAuthRecvTy))).eval ρ') :=
    fun _ => HoldsOnLeaves.pure fun _ h => by cases h
  change HoldsOnLeaves PPrep _
  unfold prepareAuthHybridRecvC
  hl_walk (hNone _)
  cases opk
  on_goal 1 =>
    rw [ite_eq_right Bool.false_ne_true]
  on_goal 2 =>
    rw [ite_eq_left rfl]
    refine hl_caseOptV' (hNone _) fun _ => hl_letV' fun _ => hl_ite' (hNone _) ?_
  all_goals
    iterate 2 refine hl_bindV' fun _ => ?_
    refine hl_ite' (hNone _) (hl_bindV' fun _ => hl_caseOptV' (hNone _) fun _ =>
      hl_letV' fun _ => hl_letV_eq' fun hstDec hhst => ?_)
    have hhstI : hstDec.2.2.2 = I0 := by
      simpa [ahsUpd, ahsMk, ahsIdealSessions, v, Expr.eval, I0] using
        congrArg (fun q => q.2.2.2) hhst
    iterate 13 first | (refine hl_letV' fun _ => ?_) | (refine hl_bindV' fun _ => ?_)
  on_goal 2 =>
    refine hl_bindV' fun _ => ?_
  all_goals
    refine hl_letV_eq' fun fTag hfTag => HoldsOnLeaves.pure fun _ h => ?_
    cases h
    subst hfTag
    simpa [LocalTagIdealEq, v, Expr.eval] using hhstI

/-- Every leaf of `finishAuthRecvCkC` preserves the ideal session list `I0`. -/
private theorem finishAuthRecvCkC_idealS (S : Setup) (K : ℕ) {I0 : IdealList}
    {Γ₁ Γ₂ Δ : List PT} (msg : Var Γ₁ preKeyMsgTy) (prep : Var Γ₂ preparedAuthRecvTy)
    (drKey : Expr pqxdhOps Δ drKeyTy) (rk1 : Expr pqxdhOps Δ (B 32))
    (spqrSalt? : Expr pqxdhOps Δ (.opt (B 32))) (rc' : Expr pqxdhOps Δ .nat)
    (p : Expr pqxdhOps Δ (.prod (B 32) (B 32))) [Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] (ρ : Env Δ)
    (hPrep : LocalTagIdealEq I0 (ρ.get (h₂.wk prep)).2.2.2.2.2.2.2.2.2) :
    HoldsOnLeaves (fun rsf => rsf.2.1.2.2.2 = I0)
      ((finishAuthRecvCkC S K msg prep drKey rk1 spqrSalt? rc' p).eval ρ) := by
  unfold finishAuthRecvCkC
  iterate 8 refine hl_letV' fun _ => ?_
  refine hl_letV_eq' fun fTag hfTag => ?_
  have hTag : LocalTagIdealEq I0 fTag := by
    have : fTag = (ρ.get (h₂.wk prep)).2.2.2.2.2.2.2.2.2 := by
      simpa [parFinishTag, v, Expr.eval] using hfTag
    rw [this]
    exact hPrep
  refine hl_bindV' fun _ => hl_letV' fun _ => hl_bindV' fun _ => hl_letV' fun _ =>
    hl_bind_ret_leaves (recvFinishTagRunC_localIdealS S K _ _ _ hTag)

/-- Every leaf of `AuthCoreKArmsBase.authCkRecvKB` preserves the incoming state's ideal sessions. -/
private theorem authCkRecvKB_idealS (S : Setup) (K_on K_ro : ℕ) (opk : Bool) {I0 : IdealList}
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT} (idx : Var Γ₁ .nat) (chalP : Var Γ₂ (.prod (B 32) (B 32)))
    (fhst : Var Γ₃ authHybridStateFixedTy) (x : Var Γ₄ recvQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ] [Ext Γ₄ Δ] (ρ : Env Δ)
    (hI0 : (ρ.get (h₃.wk fhst)).1.2.2.2 = I0 := by rfl) :
    HoldsOnLeaves (fun rsf => rsf.2.1.2.2.2 = I0)
      ((AuthCoreKArmsBase.authCkRecvKB S K_on K_ro opk idx chalP fhst x).eval ρ) := by
  subst hI0
  let I0 := (ρ.get (h₃.wk fhst)).1.2.2.2
  change HoldsOnLeaves (fun rsf : RSF.denote => rsf.2.1.2.2.2 = I0) _
  unfold AuthCoreKArmsBase.authCkRecvKB
  refine hl_letV_eq' fun hst hhst => ?_
  have hhstI : hst.2.2.2 = I0 := by
    have : hst = (ρ.get (h₃.wk fhst)).1 := by simpa [ahsfHybrid, v, Expr.eval] using hhst
    rw [this]
  iterate 4 refine hl_letV' fun _ => ?_
  refine hl_bindV_leaves (prepareAuthHybridRecvC_localIdealS S K_on opk _ _ _) fun prep? hprep? =>
    hl_caseOptV_eq (fun _ => hl_ret' (by
      dsimp only [ahsfUpd, ahsfMkSlots, ahsfHybrid, v, Expr.eval, ckx_step_wk, ckx_refl_wk,
        ckx_get_succ, ckx_get_zero, I0])) fun prep hp => ?_
  have hPrep : LocalTagIdealEq I0 prep.2.2.2.2.2.2.2.2.2 := by
    simpa [hhstI] using hprep? prep (by simpa [v, Expr.eval] using hp)
  refine hl_letV' fun _ => hl_letV_eq' fun fTag hfTag => ?_
  have hTag : LocalTagIdealEq I0 fTag := by
    have : fTag = prep.2.2.2.2.2.2.2.2.2 := by simpa [parFinishTag, v, Expr.eval] using hfTag
    rw [this]
    exact hPrep
  refine hl_letV' fun _ => hl_ite' ?_ ?_
  · refine hl_caseOptV' ?_ fun _ => ?_
    · iterate 3 refine hl_bindV' fun _ => ?_
      refine hl_caseOptV' (hl_bind_ret_leaves (recvFinishTagRunC_localIdealS S K_on _ _ _ hTag))
        fun _ => hl_letV' fun _ => hl_bindV' fun _ =>
          hl_bind_ret_leaves (finishAuthRecvCkC_idealS S K_on _ _ _ _ _ _ _ _ hPrep)
    · refine hl_ite'
        (hl_bindV' fun _ => hl_caseOptV'
          (hl_bind_ret_leaves (recvFinishTagRunC_localIdealS S K_on _ _ _ hTag))
          fun _ => hl_bind_ret_leaves (finishAuthRecvCkC_idealS S K_on _ _ _ _ _ _ _ _ hPrep))
        (hl_bindV' fun _ => hl_bindV' fun _ => hl_caseOptV'
          (hl_bind_ret_leaves (recvFinishTagRunC_localIdealS S K_on _ _ _ hTag))
          fun _ => hl_letV' fun _ => hl_bindV' fun _ =>
            hl_bind_ret_leaves (finishAuthRecvCkC_idealS S K_on _ _ _ _ _ _ _ _ hPrep))
  · iterate 10 first | (refine hl_letV' fun _ => ?_) | (refine hl_bindV' fun _ => ?_)
    refine hl_caseOptV' (hl_bind_ret_leaves (recvFinishTagRunC_localIdealS S K_on _ _ _ hTag))
      fun _ => hl_bindV' fun _ => hl_letV' fun _ => hl_bindV' fun _ => hl_letV' fun _ =>
        hl_bind_ret_leaves (recvFinishTagRunC_localIdealS S K_on _ _ _ hTag)

/-- Every leaf of `AuthCoreKArmsBase.cpaRecvKC` preserves the incoming state's ideal sessions. -/
private theorem cpaRecvKC_idealS (S : Setup) (K_on K_ro : ℕ) (opk : Bool) {I0 : IdealList}
    {Γ₁ Γ₂ Δ : List PT} (fhst : Var Γ₁ authHybridStateFixedTy) (x : Var Γ₂ recvQTy)
    [h₁ : Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ)
    (hI0 : (ρ.get (h₁.wk fhst)).1.2.2.2 = I0 := by rfl) :
    HoldsOnLeaves (fun rsf => rsf.2.1.2.2.2 = I0)
      ((AuthCoreKArmsBase.cpaRecvKC S K_on K_ro opk fhst x).eval ρ) := by
  subst hI0
  let I0 := (ρ.get (h₁.wk fhst)).1.2.2.2
  change HoldsOnLeaves (fun rsf : RSF.denote => rsf.2.1.2.2.2 = I0) _
  unfold AuthCoreKArmsBase.cpaRecvKC
  refine hl_letV_eq' fun hst hhst => ?_
  have hhstI : hst.2.2.2 = I0 := by
    have : hst = (ρ.get (h₁.wk fhst)).1 := by simpa [ahsfHybrid, v, Expr.eval] using hhst
    rw [this]
  refine hl_letV' fun _ => hl_letV' fun _ => hl_letV_eq' fun noneRc hnoneRc => ?_
  have hNoneI : noneRc.2.1.2.2.2 = I0 := by
    simpa [ahsfUpd, ahsfMkSlots, ahsfHybrid, v, Expr.eval, I0] using
      congrArg (fun q : RSF.denote => q.2.1.2.2.2) hnoneRc
  iterate 20 first
    | (refine hl_letV' fun _ => ?_)
    | (refine hl_bindV' fun _ => ?_)
    | (refine hl_ite' (hl_ret' hNoneI) ?_)
    | (refine hl_caseOptV' (hl_ret' hNoneI) fun _ => ?_)
    | (refine hl_caseSumV' (fun _ => hl_ret' hNoneI) fun _ => ?_)
  refine hl_letV_eq' fun hstDec hhstDec => ?_
  have hhstDecI : hstDec.2.2.2 = I0 := by
    simpa [ahsUpd, ahsMk, ahsIdealSessions, v, Expr.eval] using
      (congrArg (fun q : authHybridStateTy.denote => q.2.2.2) hhstDec).trans hhstI
  iterate 27 first
    | (refine hl_letV' fun _ => ?_)
    | (refine hl_bindV' fun _ => ?_)
  refine hl_letV_eq' fun hstDecV hhstDecV => ?_
  have hhstDecVI : hstDecV.2.2.2 = I0 := by
    simpa [ahsUpd, ahsMk, ahsIdealSessions, v, Expr.eval] using
      (congrArg (fun q : authHybridStateTy.denote => q.2.2.2) hhstDecV).trans hhstDecI
  refine hl_caseOptV' (hl_ret' (by simpa [ahsfMk, ahsfMkSlots, v, Expr.eval] using hhstDecVI))
    fun _ => ?_
  iterate 6 first
    | (refine hl_letV' fun _ => ?_)
    | (refine hl_bindV' fun _ => ?_)
  refine hl_letV_eq' fun noneDec hnoneDec => ?_
  have hNoneDecI : noneDec.2.1.2.2.2 = I0 := by
    simpa [ahsfMk, ahsfMkSlots, v, Expr.eval] using
      (congrArg (fun q : RSF.denote => q.2.1.2.2.2) hnoneDec).trans hhstDecVI
  hl_walk (hl_ret' hNoneDecI)
  exact hl_ret'
    (by simpa [ahsfMk, ahsfMkSlots, ahsUpd, ahsMk, ahsIdealSessions, v, Expr.eval] using hhstDecI)

/-- Leaf predicate for `cpaSendSlotKB`: paused `.inr` leaves preserve `fhst`'s ideal sessions `I0`
(finished `.inl` leaves recompute their own shadow via `withShC`). -/
private def CpaSendLeafOk (I0 : IdealList) : cpaSlotSendResTy.denote → Prop
  | .inl _ => True
  | .inr p => p.2.2.2.1.2.2.2 = I0

/-- Every paused leaf of `AuthCoreKArmsBase.cpaSendSlotKB` preserves the incoming state's ideal
sessions. -/
private theorem cpaSendSlotKB_pause_idealS (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT} (idx : Var Γ₁ .nat) (ns : Var Γ₂ .nat)
    (fhst : Var Γ₃ authHybridStateFixedTy) (x : Var Γ₄ sendQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ] [Ext Γ₄ Δ] (ρ : Env Δ) :
    HoldsOnLeaves (CpaSendLeafOk (ρ.get (h₃.wk fhst)).1.2.2.2)
      ((AuthCoreKArmsBase.cpaSendSlotKB S K_on K_ro opk true idx ns fhst x).eval ρ) := by
  let I0 := (ρ.get (h₃.wk fhst)).1.2.2.2
  change HoldsOnLeaves (CpaSendLeafOk I0) _
  unfold AuthCoreKArmsBase.cpaSendSlotKB
  refine hl_letV_eq' fun noneDone hnoneDone => ?_
  have hNoneOk : CpaSendLeafOk I0 noneDone := by
    subst hnoneDone
    trivial
  hl_walk (hl_ret' hNoneOk)
  refine hl_ite' (hl_letV' fun _ => hl_ite' (hl_ret' (by
      dsimp only [CpaSendLeafOk, v, Expr.eval, ckx_step_wk, ckx_refl_wk, ckx_get_succ,
        ckx_get_zero, I0]))
      (hl_bindV' fun _ => hl_bindV' fun _ => hl_bindV' fun _ => hl_ret' trivial))
    (hl_bindV' fun _ => hl_bindV' fun _ => hl_bindV' fun _ => hl_ret' trivial)

end CrossCtxAndLeaves

/-! ## 3. Program-level `primElim0` refinement for `prfCk1KeyKindProgH` -/

section CkProgram

@[expose] def ckIdealS (sR : (Ty.prod (embedTy prfCkStTy) roBothAvlTy).denote) :
    List idealAuthSessionTy.denote :=
  (projVal authHybridStateFixedTy sR.1.2.2.2).1.2.2.2

@[expose] def liftCk (P : Primitives) (sR : (Ty.prod (embedTy prfCkStTy) roBothAvlTy).denote) :
    (Ty.prod (.prod (embedTy prfCkStTy) roBothAvlTy) shA).denote :=
  (sR, embedVal idealShadowTy (shOf P (ckIdealS sR)))

/-- Fixed-handle context bundle for `prfCk1KeyKindProgH`. -/
private abbrev ckCtx (S : Setup) (P : Primitives) : FixedHandleCtx S P prfCkStTy where
  idealS := ckIdealS
  getFhst s := .snd (.snd (.snd s))
  rebuild := AuthCoreKArms.ckRebuildE
  hGet _ _ _ := rfl
  hRebuild _ _ _ := rfl

/-- Lifts the full 12-arm `prfCkKindHandleC` query handler along `liftCk P`. -/
private theorem prfCkKindHandle_lift (S : Setup) (F : AuthKindFuels) (P : Primitives)
    (sR : (StR prfCkStTy).denote) (t : AuthQuery S) :
    simulateQ (primElim0 P) (Prod.map id (liftCk P) <$>
        (AuthCoreKArms.prfCkKindHandleC S F).eval (.cons sR (.cons ((authCodec S).qenc t) .nil))) =
      simulateQ (primElim0 P) ((AuthCoreKArmsH.prfCkKindHandleC S F).eval
        (.cons (liftCk P sR) (.cons ((authCodec S).qenc t) .nil))) := by
  dsimp only [AuthCoreKArms.prfCkKindHandleC, AuthCoreKArmsH.prfCkKindHandleC]
  refine fixedHandle_dispatch_lift (idWrapCtx (ckCtx S P) sR) F t ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  all_goals
    intro xv qv
    refine shadowBind2C_sync_lift (ckCtx S P) F.K_cap _ _ xv sR qv ?_
    rw [liftAuthPrim1H_eval, liftAuthPrim1_eval, simulateQ_map, simulateQ_map]
  any_goals
    rw [Functor.map_map]
    simp only [Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get,
      AuthCoreKArmsH.authCkSendKB, AuthCoreKArms.authCkSendKB]
    rw [projVal_pair (a := .prod prfCkStTy sendQTy) (b := idealShadowTy),
      projVal_pair (a := prfCkStTy) (b := sendQTy), projVal_embedVal]
    simp only [letV_eval, v, Expr.eval, ckx_step_wk, ckx_refl_wk, ckx_get_succ, ckx_get_zero]
    rw [authCkSend_elim S F.K_on F.K_ro _ P _ _ _ _ _ _ (by
        dsimp only [ahsIdealSessions, ahsfHybrid, v, Expr.eval, ckx_step_wk, ckx_refl_wk,
          ckx_get_succ, ckx_get_zero]
        rfl), Functor.map_map, map_eq_bind_pure_comp, map_eq_bind_pure_comp]
    refine bind_eq_bind_support (congrArg (simulateQ (primElim0 P))
      (authCkSendKB_ce (hidx := rfl) (hchal := rfl) (hfhst := rfl) (hx := rfl))) fun rsf _ => ?_
    dsimp only [Function.comp_apply, withShF]
    exact congrArg pure (embed_sh_projVal P rsf rsf.2 rsf.2.1.2.2.2 rfl)
  all_goals
    simp only [Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get,
      AuthCoreKArmsH.authCkRecvKB, AuthCoreKArms.authCkRecvKB]
    rw [projVal_pair (a := .prod prfCkStTy recvQTy) (b := idealShadowTy),
      projVal_pair (a := prfCkStTy) (b := recvQTy), projVal_embedVal]
    simp only [letV_eval, bindV_eval, Comp.eval, v, Expr.eval, ckx_step_wk, ckx_refl_wk,
      ckx_get_succ, ckx_get_zero]
    exact sim_readOnly_rsf_lift P (ckIdealS sR) _ _ _
      (authCkRecv_elim S F.K_on F.K_ro _ P _ _ _ _ _ _ (by
        dsimp only [ahsIdealSessions, ahsfHybrid, v, Expr.eval, ckx_step_wk, ckx_refl_wk,
          ckx_get_succ, ckx_get_zero]
        rfl))
      (authCkRecvKB_ce (hidx := rfl) (hchal := rfl) (hfhst := rfl) (hx := rfl))
      (authCkRecvKB_idealS S F.K_on F.K_ro _ _ _ _ _ _)

/-- One-stage `ForgetSimUnder (primElim0 P)` witness from `prfCk1KeyKindProg S b` to
`prfCk1KeyKindProgH S b` via `liftCk P`. -/
theorem prfCk1KeyKindProgH_forgetSim (S : Setup) (b : QueryBudget) (P : Primitives)
    (x : Bytes × Bytes) :
    ForgetSimUnder (primElim0 P)
      (AuthCoreKArms.prfCk1KeyKindProg S b)
      (AuthCoreKArmsH.prfCk1KeyKindProgH S b)
      (liftCk P) (m := 0) (fun _ _ => False) (fun _ => 0) x
      (fun _ _ => True) where
  hInit := ⟨congrArg (simulateQ (primElim0 P)) (kindInit_lift P (prfCkInitDslK S b.q_total) ckIdealS
    x fun v0 hv0 _ => by
      simp only [prfCkInitDslK, bindV_eval, Comp.eval, mem_support_bind_iff,
        mem_support_pure_iff] at hv0
      rcases hv0 with ⟨_, _, _, _, rfl⟩
      dsimp only [ckIdealS]
      rw [embedVal_snd, embedVal_snd, embedVal_snd, projVal_embedVal]
      rfl),
    fun _ _ => trivial⟩
  hHandle _ sR t _ _ _ :=
    ⟨prfCkKindHandle_lift S (AuthKindFuels.ofBudget S b) P sR t, fun _ _ => trivial⟩
  hFinish _ sR bOut _ _ := by
    dsimp only [AuthCoreKArms.prfCk1KeyKindProg, AuthCoreKArmsH.prfCk1KeyKindProgH]
    rw [shadowFstC_eval]
    rfl

/-- **Program-level `primElim0 P` equality** for `prfCk1KeyKindProgH`. -/
theorem prfCk1KeyKindProgH_elim (S : Setup) (b : QueryBudget) (P : Primitives)
    (Adv : Unit → OracleComp (unifSpec + authSpec S) Bool) (x : Bytes × Bytes) :
    simulateQ (primElim0 P) ((AuthCoreKArmsH.prfCk1KeyKindProgH S b).eval Adv x) =
      simulateQ (primElim0 P) ((AuthCoreKArms.prfCk1KeyKindProg S b).eval Adv x) :=
  ((prfCk1KeyKindProgH_forgetSim S b P x).eval_eq (primElim0 P) Adv fun _ j => j.elim0).symm

/-- Challenger-level `simulateQ` equality for any implementation absorbing `primElim0 P`. -/
theorem prfCk1KeyKindProgH_simulateQ_eval_eq (S : Setup) (b : QueryBudget) (P : Primitives)
    {mm : Type → Type} [Monad mm] [LawfulMonad mm]
    (impl : QueryImpl PrimBaseSpec mm)
    (hAbs : ∀ q, simulateQ impl (primElim0 P q) = impl q)
    (Adv : Unit → OracleComp (unifSpec + authSpec S) Bool) (x : Bytes × Bytes) :
    simulateQ impl ((AuthCoreKArmsH.prfCk1KeyKindProgH S b).eval Adv x) =
      simulateQ impl ((AuthCoreKArms.prfCk1KeyKindProg S b).eval Adv x) :=
  ((prfCk1KeyKindProgH_forgetSim S b P x).simulateQ_eval_eq impl hAbs Adv
    fun _ j => j.elim0).symm

end CkProgram

/-! ## 4. Program-level two-stage `primElim0` refinement for `aeadCpa1KeyKindProgH` -/

section CpaProgram

/-- Unhoisted stage-1 handler output type for `aeadCpa`. -/
private abbrev CpaPreOutR (S : Setup) : Ty pqAtomicSig :=
  .sum (OutR S cpaStTy) (.prod (.prod (PB authMaxAdLen) (.prod (PB authMaxMsgLen) (PB authMaxMsgLen)))
    (.prod (embedTy cpaPayloadTy) (StR cpaStTy)))

/-- Hoisted stage-1 handler output type for `aeadCpa`. -/
private abbrev CpaPreOutH (S : Setup) : Ty pqAtomicSig :=
  .sum (OutH S cpaStTy) (.prod (.prod (PB authMaxAdLen) (.prod (PB authMaxMsgLen) (PB authMaxMsgLen)))
    (.prod (embedTy cpaPayloadTy) (StH cpaStTy)))

@[expose] def cpaIdealS (sR : (Ty.prod (embedTy cpaStTy) roBothAvlTy).denote) :
    List idealAuthSessionTy.denote :=
  (projVal authHybridStateFixedTy sR.1.2.2).1.2.2.2

@[expose] def liftCpa (P : Primitives) (sR : (Ty.prod (embedTy cpaStTy) roBothAvlTy).denote) :
    (Ty.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA).denote :=
  (sR, embedVal idealShadowTy (shOf P (cpaIdealS sR)))

/-- Fixed-handle context bundle for `aeadCpa1KeyKindProgH`. -/
private abbrev cpaCtx (S : Setup) (P : Primitives) : FixedHandleCtx S P cpaStTy where
  idealS := cpaIdealS
  getFhst s := .snd (.snd s)
  rebuild := AuthCoreKArms.cpaRebuildE
  hGet _ _ _ := rfl
  hRebuild _ _ _ := rfl

/-- Lifts `cpaRecvArmC` along `liftCpa P`. -/
private theorem cpaRecvArm_lift (S : Setup) (F : AuthKindFuels) (P : Primitives) (opk : Bool)
    (sR : (StR cpaStTy).denote) :
    ArmLift S P (liftCpa P) (Prod.map id (liftCpa P)) sR
      (AuthCoreKArms.cpaRecvArmC S F opk) (AuthCoreKArmsH.cpaRecvArmC S F opk) := by
  intro xv qv
  dsimp only [AuthCoreKArms.cpaRecvArmC, AuthCoreKArmsH.cpaRecvArmC]
  refine shadowBind2C_sync_lift (cpaCtx S P) F.K_cap _ _ xv sR qv ?_
  rw [liftAuthPrim1H_eval, liftAuthPrim1_eval, simulateQ_map, simulateQ_map]
  simp only [Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get,
    AuthCoreKArmsH.cpaRecvKC, AuthCoreKArms.cpaRecvKC]
  rw [projVal_pair (a := .prod authHybridStateFixedTy recvQTy) (b := idealShadowTy),
    projVal_pair (a := authHybridStateFixedTy) (b := recvQTy), projVal_embedVal]
  simp only [letV_eval, bindV_eval, Comp.eval, v, Expr.eval, ckx_step_wk, ckx_refl_wk,
    ckx_get_succ, ckx_get_zero]
  exact sim_readOnly_rsf_lift P (cpaIdealS sR) _ _ _
    (cpaRecv_elim S F.K_on F.K_ro opk P _ _ _ _ (by
      dsimp only [ahsIdealSessions, ahsfHybrid, v, Expr.eval, ckx_step_wk, ckx_refl_wk,
        ckx_get_succ, ckx_get_zero]
      rfl))
    (cpaRecvKC_ce (hfhst := rfl) (hx := rfl))
    (cpaRecvKC_idealS S F.K_on F.K_ro opk _ _ _)

/-- Shared `primElim0` lift for any `cpaSendSlotKB`-headed atomic step (unifying both pre-stage
`allowPause = true` and post-stage `allowPause = false` send arms). -/
private theorem cpaSendSlot_wrap_elim (S : Setup) (F : AuthKindFuels) (P : Primitives)
    (opk allowPause : Bool) {outTy : Ty pqSig} {ΓH : List (Ty pqAtomicSig)}
    (argH : Expr pqAtomicOps ΓH (embedTy (.prod (.prod cpaStTy sendQTy) idealShadowTy)))
    (ρH : Env ΓH) (xv : authSendQAtomicTy.denote) (sR : (StR cpaStTy).denote)
    (qv : ((authCodec S).Q).denote)
    (hArgH : argH.eval ρH = ((sR.1, xv), embedVal idealShadowTy (shOf P (cpaIdealS sR))))
    (kH : Comp pqxdhOps pqPrimIface
      [cpaSlotSendResTy, .prod cpaSlotSendResTy idealShadowTy, authHybridStateFixedTy, .nat, .nat,
       idealShadowTy, sendQTy, cpaStTy, .prod (.prod cpaStTy sendQTy) idealShadowTy]
      (.prod outTy idealShadowTy))
    (kN : Comp pqxdhOps pqPrimIface
      [cpaSlotSendResTy, authHybridStateFixedTy, .nat, .nat, sendQTy, cpaStTy,
       .prod cpaStTy sendQTy] outTy)
    (fSh : (embedTy outTy).denote → shA.denote)
    (hK : ∀ (rVal : cpaSlotSendResTy.denote),
      (allowPause = true → CpaSendLeafOk (cpaIdealS sR) rVal) →
      let sV := projVal cpaStTy sR.1
      let xV := projVal sendQTy xv
      let sh0 := shOf P (cpaIdealS sR)
      let rsV := withShC P sh0 rVal
      embedVal (.prod outTy idealShadowTy) <$>
          simulateQ (primElim0 P)
            (kH.eval (.cons rsV.1 (.cons rsV (.cons sV.2.2 (.cons sV.2.1 (.cons sV.1
              (.cons sh0 (.cons xV (.cons sV (.cons ((sV, xV), sh0) .nil)))))))))) =
        (fun tv => (tv, fSh tv)) <$>
          (embedVal outTy <$>
            simulateQ (primElim0 P)
              (kN.eval (.cons rVal (.cons sV.2.2 (.cons sV.2.1 (.cons sV.1
                (.cons xV (.cons sV (.cons (sV, xV) .nil)))))))))) :
    simulateQ (primElim0 P)
      ((AuthCoreKArmsH.liftAuthPrim1
        (letV (.fst (.fst (.var .zero))) fun s => letV (.snd (.fst (.var (.succ .zero)))) fun x =>
         letV (.snd (.var (.succ (.succ .zero)))) fun sh => letV (.fst (v s)) fun idx =>
         letV (.fst (.snd (v s))) fun ns => letV (.snd (.snd (v s))) fun fhst =>
         bindV (AuthCoreKArmsH.cpaSendSlotKB S F.K_on F.K_ro opk allowPause idx ns fhst x sh)
           fun rs => letV (.fst (v rs)) fun _ => kH)
        argH).eval ρH) =
      (fun tv => (tv, fSh tv)) <$>
        simulateQ (primElim0 P)
          ((AuthCoreKArms.liftAuthPrim1
            (letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x =>
             letV (.fst (v s)) fun idx => letV (.fst (.snd (v s))) fun ns =>
             letV (.snd (.snd (v s))) fun fhst =>
             bindV (AuthCoreKArms.cpaSendSlotKB S F.K_on F.K_ro opk allowPause idx ns fhst x)
               fun _ => kN)
            (.pair (.fst .v1) .v0)).eval (.cons xv (.cons sR (.cons qv .nil)))) := by
  rw [liftAuthPrim1H_eval, liftAuthPrim1_eval, simulateQ_map, simulateQ_map, hArgH, Functor.map_map]
  simp only [Expr.v0, Expr.v1, Expr.eval, Env.get,
    AuthCoreKArmsH.cpaSendSlotKB, AuthCoreKArms.cpaSendSlotKB]
  rw [projVal_pair (a := .prod cpaStTy sendQTy) (b := idealShadowTy),
    projVal_pair (a := cpaStTy) (b := sendQTy), projVal_embedVal]
  simp only [letV_eval, bindV_eval, v, Expr.eval, ckx_step_wk, ckx_refl_wk, ckx_get_succ,
    ckx_get_zero, simulateQ_bind, map_bind]
  rw [cpaSendSlot_elim S F.K_on F.K_ro opk P allowPause _ _ _ _ _ _
    (by
      dsimp only [ahsIdealSessions, ahsfHybrid, v, Expr.eval, ckx_step_wk, ckx_refl_wk,
        ckx_get_succ, ckx_get_zero]
      rfl), bind_map_left]
  simp only [v, Expr.eval, ckx_step_wk, ckx_refl_wk, ckx_get_succ, ckx_get_zero]
  refine bind_eq_bind_support (congrArg (simulateQ (primElim0 P))
    (cpaSendSlotKB_ce (hidx := rfl) (hns := rfl) (hfhst := rfl) (hx := rfl)))
    fun rVal hrVal => ?_
  have hOk : allowPause = true → CpaSendLeafOk (cpaIdealS sR) rVal := fun hP => by
    subst hP
    exact AllLeaves_mem_support
      (allLeaves_of_holdsOnLeaves (cpaSendSlotKB_pause_idealS S F.K_on F.K_ro opk _ _ _ _ _))
      (mem_support_simulateQ (primElim0 P) _ hrVal)
  simpa only [Functor.map_map] using hK rVal hOk

/-- Wraps a post-stage arm lift with `Comp.bind · (.ret (.inl .v0))` for `cpaKindHandlePreC`. -/
private theorem wrapInl_lift (S : Setup) (P : Primitives) {a : Ty pqAtomicSig}
    (m : ArmR S cpaStTy a (OutR S cpaStTy)) (mH : ArmH S cpaStTy a (OutH S cpaStTy))
    (sR : (StR cpaStTy).denote)
    (hm : ArmLift S P (liftCpa P) (Prod.map id (liftCpa P)) sR m mH) :
    ArmLift (outR := CpaPreOutR S) (outH := CpaPreOutH S) S P (liftCpa P)
      (forgetPreOut id (liftCpa P)) sR
      (Comp.bind m (.ret (.inl .v0))) (Comp.bind mH (.ret (.inl .v0))) := by
  intro xv qv
  simp only [Comp.eval, simulateQ_bind, simulateQ_pure, Expr.eval, Env.get, Expr.v0, ← hm xv qv,
    bind_map_left, map_bind, map_pure]
  rfl

/-- `.inl`-sum output wrapper for `cpaKindHandlePre_lift`. -/
private abbrev preWrapCtx (S : Setup) (P : Primitives) (sR : (StR cpaStTy).denote) :
    FixedWrapCtx (cpaCtx S P) (CpaPreOutR S) (CpaPreOutH S) sR where
  liftOut := forgetPreOut id (liftCpa P)
  wrapN m := Comp.bind m (.ret (.inl .v0))
  wrapH mH := Comp.bind mH (.ret (.inl .v0))
  hWrap m mH hm := wrapInl_lift S P m mH sR hm

/-- Deterministic shadow attached to a pre-stage CPA send output `cpaPreTy`. -/
private def cpaPreSh (P : Primitives) : (embedTy cpaPreTy).denote → shA.denote
  | .inl u => embedVal idealShadowTy (shOf P (projVal authHybridStateFixedTy u.2.2.2).1.2.2.2)
  | .inr w => embedVal idealShadowTy (shOf P (projVal authHybridStateFixedTy w.2.2.2.2).1.2.2.2)

/-- Lifts the full 12-arm `cpaKindHandlePreC` query handler along `forgetPreOut id (liftCpa P)`. -/
private theorem cpaKindHandlePre_lift (S : Setup) (F : AuthKindFuels) (P : Primitives)
    (sR : (StR cpaStTy).denote) (t : AuthQuery S) :
    simulateQ (primElim0 P) (forgetPreOut id (liftCpa P) <$>
        (AuthCoreKArms.cpaKindHandlePreC S F).eval (.cons sR (.cons ((authCodec S).qenc t) .nil))) =
      simulateQ (primElim0 P) ((AuthCoreKArmsH.cpaKindHandlePreC S F).eval
        (.cons (liftCpa P sR) (.cons ((authCodec S).qenc t) .nil))) := by
  dsimp only [AuthCoreKArms.cpaKindHandlePreC, AuthCoreKArmsH.cpaKindHandlePreC]
  refine fixedHandle_dispatch_lift (preWrapCtx S P sR) F t ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  rotate_right 2
  · exact wrapInl_lift S P _ _ sR (cpaRecvArm_lift S F P true sR)
  · exact wrapInl_lift S P _ _ sR (cpaRecvArm_lift S F P false sR)
  all_goals
    intro xv qv
    change forgetPreOut id (liftCpa P) <$> simulateQ (primElim0 P) (_ >>= _) =
      simulateQ (primElim0 P) (pure sR >>= fun _ =>
        pure (embedVal idealShadowTy (shOf P (cpaIdealS sR))) >>= fun _ => _ >>= _)
    rw [pure_bind, pure_bind, simulateQ_bind, simulateQ_bind, map_bind]
    refine bind_lift_congr (cpaSendSlot_wrap_elim S F P _ true (outTy := cpaPreTy)
      (.pair (.pair (.fst .v1) .v2) .v0) _ xv sR qv rfl _ _ (cpaPreSh P) fun rVal hOk => by
        rcases rVal with ⟨_, _, fhst'⟩ | ⟨_, _, _, fhst'⟩
        · simp only [withShC, caseSumV_eval, comp_ret_eval, v, Expr.eval, ckx_step_wk,
            ckx_refl_wk, ckx_get_succ, ckx_get_zero, simulateQ_pure, map_pure, cpaPreSh]
          exact congrArg pure (embed_sh_projVal P (a := cpaPreTy) _ fhst' fhst'.1.2.2.2 rfl)
        · simp only [withShC, caseSumV_eval, comp_ret_eval, v, Expr.eval, ckx_step_wk,
            ckx_refl_wk, ckx_get_succ, ckx_get_zero, simulateQ_pure, map_pure, cpaPreSh]
          exact congrArg pure (embed_sh_projVal P (a := cpaPreTy) _ fhst' (cpaIdealS sR) (hOk rfl)))
      fun preVal => ?_
    rcases preVal with u | w
    · have hSync := syncRoBothC_fixed_eval_eq (I := pqAuthPrimIface) F.K_cap
        (.snd (.snd (.snd .v0))) (.snd .v3) (.snd (.snd (.snd .v0))) (.snd .v3)
        (.cons u (.cons (t := embedTy cpaPreTy) (Sum.inl u) (.cons xv (.cons sR (.cons qv .nil)))))
        (.cons u (.cons (t := .prod (embedTy cpaPreTy) shA) (Sum.inl u, cpaPreSh P (.inl u))
          (.cons (embedVal idealShadowTy (shOf P (cpaIdealS sR)))
            (.cons sR (.cons xv (.cons (liftCpa P sR) (.cons qv .nil))))))) rfl rfl
      change forgetPreOut id (liftCpa P) <$> simulateQ (primElim0 P) (_ >>= fun avl' => pure _) =
        simulateQ (primElim0 P) (_ >>= fun avl' => pure _)
      rw [hSync, simulateQ_bind, simulateQ_bind, map_bind]
      refine bind_congr fun avl' => ?_
      rw [simulateQ_pure, simulateQ_pure, map_pure]
      rfl
    · change forgetPreOut id (liftCpa P) <$> simulateQ (primElim0 P) (pure _) =
        simulateQ (primElim0 P) (pure _)
      rw [simulateQ_pure, simulateQ_pure, map_pure]
      rfl

/-- Lifts the full 12-arm `cpaKindHandlePostC` query handler along `liftCpa P`. -/
private theorem cpaKindHandlePost_lift (S : Setup) (F : AuthKindFuels) (P : Primitives)
    (sR : (StR cpaStTy).denote) (t : AuthQuery S) :
    simulateQ (primElim0 P) (Prod.map id (liftCpa P) <$>
        (AuthCoreKArms.cpaKindHandlePostC S F).eval (.cons sR (.cons ((authCodec S).qenc t) .nil))) =
      simulateQ (primElim0 P) ((AuthCoreKArmsH.cpaKindHandlePostC S F).eval
        (.cons (liftCpa P sR) (.cons ((authCodec S).qenc t) .nil))) := by
  dsimp only [AuthCoreKArms.cpaKindHandlePostC, AuthCoreKArmsH.cpaKindHandlePostC]
  refine fixedHandle_dispatch_lift (idWrapCtx (cpaCtx S P) sR) F t ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  rotate_right 2
  · exact cpaRecvArm_lift S F P true sR
  · exact cpaRecvArm_lift S F P false sR
  all_goals
    intro xv qv
    rw [shadowBindC_eval, simulateQ_bind, Comp.eval, simulateQ_bind, map_bind]
    refine bind_lift_congr (cpaSendSlot_wrap_elim S F P _ false (outTy := .prod authRespTy cpaStTy)
      (.pair (.pair (.fst .v1) .v0) .v2) _ xv sR qv rfl _ _
      (fun tv => embedVal idealShadowTy (shOf P (projVal authHybridStateFixedTy tv.2.2.2).1.2.2.2))
      fun rVal _ => by
        rcases rVal with ⟨_, _, fhst'⟩ | _
        · simp only [withShC, caseSumV_eval, comp_ret_eval, v, Expr.eval, ckx_step_wk,
            ckx_refl_wk, ckx_get_succ, ckx_get_zero, simulateQ_pure, map_pure]
          exact congrArg pure (embed_sh_projVal P (a := .prod authRespTy cpaStTy) _ fhst'
            fhst'.1.2.2.2 rfl)
        · simp only [withShC, caseSumV_eval, comp_ret_eval, v, Expr.eval, ckx_step_wk,
            ckx_refl_wk, ckx_get_succ, ckx_get_zero, simulateQ_pure, map_pure]
          exact congrArg pure (embed_sh_projVal P (a := .prod authRespTy cpaStTy) _
            (projVal cpaStTy sR.1).2.2 (cpaIdealS sR) rfl))
      fun tv => sim_map_lift_const (primElim0 P) P cpaIdealS
        (projVal authHybridStateFixedTy tv.2.2.2).1.2.2.2 _ fun q hq => ?_
    rw [Comp.eval, mem_support_bind_iff] at hq
    obtain ⟨_, _, hq'⟩ := hq
    simp only [Comp.eval, Expr.eval, Env.get, Expr.v0, Expr.v1, mem_support_pure_iff] at hq'
    subst hq'
    rfl

/-- Lifts `cpaKindResumeC` along `liftCpa P`. -/
private theorem cpaKindResume_lift (S : Setup) (P : Primitives)
    (plA : (embedTy cpaPayloadTy).denote) (sR : (StR cpaStTy).denote)
    (ctA : (Ty.opt (PB authMaxWireLen)).denote) :
    simulateQ (primElim0 P) (Prod.map id (liftCpa P) <$>
        (AuthCoreKArms.cpaKindResumeC S).eval (.cons sR (.cons plA (.cons ctA .nil)))) =
      simulateQ (primElim0 P) ((AuthCoreKArmsH.cpaKindResumeC S).eval
        (.cons (liftCpa P sR) (.cons plA (.cons ctA .nil)))) := by
  have hRen : ∀ {a r : Ty pqSig} {Δ : List (Ty pqAtomicSig)}
      (c : Comp pqxdhOps pqPrimIface [a, cpaPayloadTy, .opt (B authMaxWireLen)] r)
      (ξ : ∀ {t}, Var [embedTy a, embedTy cpaPayloadTy, embedTy (.opt (B authMaxWireLen))] t →
        Var Δ t)
      (avA : (embedTy a).denote) (ρ' : Env Δ),
      ρ'.get (ξ .zero) = avA → ρ'.get (ξ (.succ .zero)) = plA →
      ρ'.get (ξ (.succ (.succ .zero))) = ctA →
      (compRename ξ (mapComp tlAuthPrim c)).eval ρ' =
        embedVal r <$> c.eval (.cons (projVal a avA) (.cons (projVal cpaPayloadTy plA)
          (.cons (projVal (.opt (B authMaxWireLen)) ctA) .nil))) := by
    intro a r Δ c ξ avA ρ' h0 h1 h2
    refine (compRename_eval (mapComp tlAuthPrim c) ξ (.cons avA (.cons plA (.cons ctA .nil))) ρ'
      ?_).trans (mapComp_eval_of_zero tlAuthPrim (fun _ => rfl) c _)
    intro _ vr
    cases vr with
    | zero => exact h0
    | succ vr =>
      cases vr with
      | zero => exact h1
      | succ vr =>
        cases vr with
        | zero => exact h2
        | succ vr => nomatch vr
  dsimp only [AuthCoreKArms.cpaKindResumeC, AuthCoreKArmsH.cpaKindResumeC, Comp.eval, Expr.eval,
    Env.get, Expr.v0, Expr.v1, liftCpa]
  rw [pure_bind, pure_bind,
    hRen cpaResumeC AuthCoreKArms.dropShadow1 sR.1 _ rfl rfl rfl,
    hRen cpaResumeHC skipShadowRen (sR.1, embedVal idealShadowTy (shOf P (cpaIdealS sR))) _
      rfl rfl rfl]
  simp only [projVal_pair (a := cpaStTy) (b := idealShadowTy), projVal_embedVal,
    simulateQ_bind, bind_map_left, map_bind, simulateQ_pure, map_pure,
    cpaResume_elim P (projVal cpaStTy sR.1) (shOf P (cpaIdealS sR)) _ _ rfl]
  refine bind_congr fun ⟨_, _, _, fhst⟩ => congrArg pure (Prod.ext rfl (Prod.ext rfl ?_))
  change embedVal idealShadowTy (shOf P (projVal authHybridStateFixedTy
      (embedVal authHybridStateFixedTy fhst)).1.2.2.2) = embedVal idealShadowTy (shOf P fhst.1.2.2.2)
  rw [projVal_embedVal]

/-- Unhoisted stage-1 outcome (`Mid`) type of `AuthCoreKArms.aeadCpa1KeyKindProg S b`. -/
abbrev AuthCpaMid (S : Setup) : Type :=
  Mid (authSpec S) (Ty.bool : Ty pqAtomicSig).denote (embedTy cpaPayloadTy).denote
    (Ty.prod (embedTy cpaStTy) roBothAvlTy).denote
    (Ty.prod (PB authMaxAdLen) (.prod (PB authMaxMsgLen) (PB authMaxMsgLen)) :
      Ty pqAtomicSig).denote

/-- Two-stage `TwoStageForgetSimUnder (primElim0 P)` witness from
`AuthCoreKArms.aeadCpa1KeyKindProg S b` to `AuthCoreKArmsH.aeadCpa1KeyKindProgH S b` via
`forgetπ := id` and `forgetσ := liftCpa P`. -/
theorem aeadCpa1KeyKindProgH_forgetSim (S : Setup) (b : QueryBudget) (P : Primitives)
    (x : Unit) :
    TwoStageForgetSimUnder (primElim0 P)
      (AuthCoreKArms.aeadCpa1KeyKindProg S b)
      (AuthCoreKArmsH.aeadCpa1KeyKindProgH S b)
      id (liftCpa P) (m := 0) (fun _ _ => False) (fun _ => 0) x
      (fun _ _ => True) (fun _ _ _ => True) where
  hInit := ⟨congrArg (simulateQ (primElim0 P)) (kindInit_lift P (cpaInitC S b.q_total) cpaIdealS x
    fun v0 hv0 _ => by
      simp only [cpaInitC, bindV_eval, Comp.eval, mem_support_bind_iff, mem_support_pure_iff] at hv0
      rcases hv0 with ⟨_, _, rfl⟩
      dsimp only [cpaIdealS]
      rw [embedVal_snd, embedVal_snd, projVal_embedVal]
      rfl),
    fun _ _ => trivial⟩
  hPre _ sR t _ _ _ :=
    ⟨cpaKindHandlePre_lift S (AuthKindFuels.ofBudget S b) P sR t,
      fun _ _ _ => trivial, fun _ _ _ _ => trivial⟩
  hChDone _ sR bOut _ _ := by
    dsimp only [AuthCoreKArms.aeadCpa1KeyKindProg, AuthCoreKArmsH.aeadCpa1KeyKindProgH]
    rw [shadowFstC_eval]
    rfl
  hResume _ plA sR ctA _ _ := ⟨cpaKindResume_lift S P plA sR ctA, fun _ _ => trivial⟩
  hPost _ sR t _ _ _ :=
    ⟨cpaKindHandlePost_lift S (AuthKindFuels.ofBudget S b) P sR t, fun _ _ => trivial⟩
  hFinish _ sR bOut ctA _ _ := by
    dsimp only [AuthCoreKArms.aeadCpa1KeyKindProg, AuthCoreKArmsH.aeadCpa1KeyKindProgH]
    rw [shadowFstC_eval]
    rfl

/-- Stage-1 `primElim0 P` equality for `aeadCpa1KeyKindProgH` up to `forgetMid id (liftCpa P)`. -/
theorem aeadCpa1KeyKindProgH_eval1_elim (S : Setup) (b : QueryBudget) (P : Primitives)
    (Adv : Unit → OracleComp (unifSpec + authSpec S) Bool)
    (x : Unit) (fuel : Nat) (dflt : Bool) :
    simulateQ (primElim0 P) ((AuthCoreKArmsH.aeadCpa1KeyKindProgH S b).eval1 Adv x fuel dflt) =
      Prod.map id (forgetMid (G := authSpec S) id (liftCpa P)) <$>
        simulateQ (primElim0 P) ((AuthCoreKArms.aeadCpa1KeyKindProg S b).eval1 Adv x fuel dflt) := by
  have h := ((aeadCpa1KeyKindProgH_forgetSim S b P x).eval1_eq Adv
    (fun _ j => j.elim0) fuel dflt).1
  exact h.symm.trans (simulateQ_map (primElim0 P) _ _)

/-- Stage-2 `primElim0 P` equality for `aeadCpa1KeyKindProgH` from any stage-1 outcome `m`. -/
theorem aeadCpa1KeyKindProgH_eval2_elim (S : Setup) (b : QueryBudget) (P : Primitives)
    (m : AuthCpaMid S)
    (y : (Ty.opt (PB authMaxWireLen) : Ty pqAtomicSig).denote) (fuel : Nat) (dflt : Bool) :
    simulateQ (primElim0 P)
        ((AuthCoreKArmsH.aeadCpa1KeyKindProgH S b).eval2
          (forgetMid (G := authSpec S) id (liftCpa P) m) y fuel dflt) =
      simulateQ (primElim0 P) ((AuthCoreKArms.aeadCpa1KeyKindProg S b).eval2 m y fuel dflt) := by
  have hm : MidSimInv (G := authSpec S) (m := 0) (fun _ _ => False) (fun _ => 0)
      (fun _ _ => True) (fun _ _ _ => True) m := by
    cases m with
    | done _ _ => exact ⟨fun j => j.elim0, fun j => j.elim0, trivial⟩
    | paused _ _ _ _ _ =>
      exact ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, trivial,
        fun _ j => j.elim0⟩
  exact ((aeadCpa1KeyKindProgH_forgetSim S b P ()).eval2_eq m hm y fuel dflt).symm

/-- Full two-stage experiment equality for any challenger `impl` absorbing `primElim0 P`. -/
theorem aeadCpa1KeyKindProgH_simulateQ_eval_bind_eq (S : Setup) (b : QueryBudget) (P : Primitives)
    {ι'' : Type} {T'' : OracleSpec ι''} {β : Type}
    (impl : QueryImpl PrimBaseSpec (OracleComp T''))
    (hAbs : ∀ q, simulateQ impl (primElim0 P q) = impl q)
    (Adv : Unit → OracleComp (unifSpec + authSpec S) Bool)
    (x : Unit) (fuel1 fuel2 : Nat) (dflt : Bool)
    (chall :
      (Ty.prod (PB authMaxAdLen) (.prod (PB authMaxMsgLen) (PB authMaxMsgLen)) :
        Ty pqAtomicSig).denote →
      ((Ty.opt (PB authMaxWireLen) : Ty pqAtomicSig).denote → OracleComp T'' Bool) →
      OracleComp T'' β) :
    (simulateQ impl ((AuthCoreKArmsH.aeadCpa1KeyKindProgH S b).eval1 Adv x fuel1 dflt) >>= fun cm =>
      chall cm.1 (fun y =>
        simulateQ impl ((AuthCoreKArmsH.aeadCpa1KeyKindProgH S b).eval2 cm.2 y fuel2 dflt))) =
    (simulateQ impl ((AuthCoreKArms.aeadCpa1KeyKindProg S b).eval1 Adv x fuel1 dflt) >>= fun cm =>
      chall cm.1 (fun y =>
        simulateQ impl ((AuthCoreKArms.aeadCpa1KeyKindProg S b).eval2 cm.2 y fuel2 dflt))) :=
  ((aeadCpa1KeyKindProgH_forgetSim S b P x).simulateQ_eval_bind_eq impl hAbs Adv
    (fun _ j => j.elim0) fuel1 fuel2 dflt chall).symm

end CpaProgram

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCkCpaKHRefine
