/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LegacySpec.Pqxdh.Security.Auth.Headline  -- proof-setup: allow-public-import
public import Computational.Proofs.LegacySpec.Pqxdh.Security.CostedBudgets  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKBranchCostPrfH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfHoistCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBaseClampedFixed
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostCpa
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapHCost
import Computational.Proofs.SignalPqxdh.AtomicLift
import Computational.Proofs.ReductionDsl.KindedCost
import Computational.Proofs.ReductionDsl.KindedDispatch
import Computational.Proofs.ReductionDsl.Size
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthAeadCpaProofs

/-!
# `aeadCpa1KeyKindProgH` Cost, Query, and Size Bounds

Kind-split `costAt`, static `cost`, primitive `queries`, and `TwoStageCostedReduction.size` bounds
for `aeadCpa1KeyKindProgH`, delegating all shadow-wrapped non-send/recv arms and init/chDone/finish
bounds to `AuthCoreKCostCpa`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostCpaH

open _root_.SignalPqxdh (authMaxMsgLen authMaxAdLen)
open _root_.ReductionDsl (Ty Var Comp Expr pqAtomicSig pqAtomicOps PB bits reductionSizeBudget
  TwoStageCostedReduction)
open _root_.SignalPqxdh (Setup QueryBudget AuthQuery)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface B)
open _root_.SignalPqxdh.Costed (authCodec pqAuthPrimIface)
open _root_.SignalPqxdh.Security
  (stepCostBudget authQueryKind authPrimIfacePrimQueryWeight samplerZeroQueryWeight)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift
  (embedTy mapComp tlAuthPrim tlAuthPrim_primW tlAuthPrim_sizeLe
   mapComp_cost_two_mul_le mapComp_queries_le mapComp_size_le
   compRename_cost compRename_queries compRename_size compLitSize exprLitSize
   sampR64W)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthAead
  (cpaStTy cpaPayloadTy cpaResumeHC finishCpaHC_cost finishCpaHC_queries getDBytes)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf
  (Ext RSF authHybridStateFixedTy sendQTy recvQTy idealShadowTy authRespTy
   v bindV letV caseSumV aNone queryPrim cost_letC queries_letC primW primWS eCaseOpt cost_litB
   bits_1)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs
  (avlHeightCap)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK
  (AuthKindFuels roBothAvlTy authSendQAtomicTy authRecvQAtomicTy
   fixedRoCacheE fixedRootRoCacheE aNoneAtomicE syncRoBothC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (cpaSendSlotKB cpaRecvKC liftAuthPrim1
   cpaKindInitC cpaRebuildE cpaRecvArmC
   cpaKindHandlePreC cpaKindChDoneC cpaKindResumeC cpaKindHandlePostC
   cpaKindFinishC aeadCpa1KeyKindProgH shA)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH
  (shadowArmC shadowFstC shadowInitC shadowBindC shadowBind2C
   shadowArmC_cost shadowArmC_size shadowArmC_queries shadowFstC_size shadowInitC_size
   shadowBindC_cost shadowBindC_size shadowBindC_queries
   shadowBind2C_cost shadowBind2C_size shadowBind2C_queries)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
  (dispatchAuthQ_v1_costAt_kind1_le dispatchAuthQ_v1_costAt_kind0_le
   dispatchAuthQ_cost_le dispatchAuthQ_queries_le dispatchAuthQ_size_le
   syncRoBothC_queries_zero syncRoBothC_size_le
   syncFixedShadowRespC_cost_le syncFixedShadowRespC_queries_zero syncFixedShadowRespC_size_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBaseClampedFixed
  (initPrin1KeyFixedKB_queries_prim_le corruptFixedKB_queries_prim_le
   genSpkFixedKB_queries_prim_le genOpkFixedKB_queries_prim_le registerFixedKB_queries_prim_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKBranchCostPrfH
  (cpaSendSlotKB_cost_le cpaSendSlotKB_r64_le cpaSendSlotKB_queries_prim_le
   cpaSendSlotKB_size_le cpaSendSlotKB_litSize_le
   cpaRecvKC_cost_le cpaRecvKC_r64_le cpaRecvKC_queries_prim_le
   cpaRecvKC_size_le cpaRecvKC_litSize_le)

section CpaBounds

local notation "cpaSRT" => (Ty.prod (embedTy cpaStTy) roBothAvlTy : Ty pqAtomicSig)
local notation "cpaSHT" => (Ty.prod (Ty.prod (embedTy cpaStTy) roBothAvlTy) shA : Ty pqAtomicSig)

private theorem liftAuthPrim1_eq :
    @liftAuthPrim1 = @AuthCoreKArms.liftAuthPrim1 := rfl

private theorem cpaKindInitC_eq :
    @cpaKindInitC = @AuthCoreKArms.cpaKindInitC := rfl

private theorem cpaKindChDoneC_eq :
    @cpaKindChDoneC = @AuthCoreKArms.cpaKindChDoneC := rfl

private theorem cpaKindFinishC_eq :
    @cpaKindFinishC = @AuthCoreKArms.cpaKindFinishC := rfl

private theorem cpaBaseArmC_eq :
    @AuthCoreKArmsH.cpaBaseArmC = @AuthCoreKArms.cpaBaseArmC := rfl

private theorem cpaRebuildE_eq :
    @cpaRebuildE = @AuthCoreKArms.cpaRebuildE := rfl

private abbrev cpaArmB0 (S : Setup) (F : AuthKindFuels) : ℕ :=
  137400 + 6100 * F.K_on + 2400 * min F.K_on S.N_dh + 11300 * min F.K_on S.N_sess_tot +
    797 * F.K_ro + (8500 * bits F.K_cap + 2055)

private theorem cpaArmB0_plain_le (S : Setup) (F : AuthKindFuels) :
    AuthCoreKCostCpa.cpaArmB0 S F ≤ cpaArmB0 S F := by
  unfold AuthCoreKCostCpa.cpaArmB0 cpaArmB0; omega

private theorem cpaWrapInl_cost_le (S : Setup) {a b σ : Ty pqAtomicSig}
    {Γ : List (Ty pqAtomicSig)}
    {m : Comp pqAtomicOps pqAuthPrimIface (a :: σ :: Γ) (.prod (authCodec S).R σ)}
    {B : ℕ} (hm : m.cost ≤ B) :
    (Comp.bind m (.ret (.inl .v0)) :
      Comp pqAtomicOps pqAuthPrimIface (a :: σ :: Γ)
        (.sum (.prod (authCodec S).R σ) b)).cost ≤ B + 4 := by
  simp only [Comp.cost, Expr.cost, Expr.v0]; omega

private theorem cpaShArm_cost_le {a r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {m : Comp pqAtomicOps pqAuthPrimIface (a :: cpaSRT :: Γ) (.prod r cpaSRT)}
    {B : ℕ} (hm : m.cost ≤ B) :
    (shadowArmC (sh := shA) m).cost ≤ B + 14 := by
  rw [shadowArmC_cost]; omega

private theorem cpaShArm_plain_cost_le (S : Setup) (F : AuthKindFuels)
    {a r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {m : Comp pqAtomicOps pqAuthPrimIface (a :: cpaSRT :: Γ) (.prod r cpaSRT)}
    (hm : m.cost ≤ AuthCoreKCostCpa.cpaArmB0 S F) :
    (shadowArmC (sh := shA) m).cost ≤ cpaArmB0 S F + 14 :=
  cpaShArm_cost_le (le_trans hm (cpaArmB0_plain_le S F))

theorem cpaKindInitC_cost_le (S : Setup) (b : QueryBudget) :
    (cpaKindInitC S b).cost ≤ 1000 + 2 * Nat.log 2 S.N_sess_tot :=
  AuthCoreKCostCpa.cpaKindInitC_cost_le S b

private abbrev cpaRecvInner (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp pqxdhOps pqPrimIface [.prod (.prod authHybridStateFixedTy recvQTy) idealShadowTy]
      (.prod RSF idealShadowTy) :=
  letV (.fst (.fst (.var .zero))) fun fhst =>
  letV (.snd (.fst (.var (.succ .zero)))) fun x =>
  letV (.snd (.var (.succ (.succ .zero)))) fun sh =>
  bindV (cpaRecvKC S F.K_on F.K_ro opk fhst x sh) fun r =>
  .ret (.pair (v r) (v sh))

private theorem cpaRecvArmC_cost_le (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)} :
    (cpaRecvArmC S F opk (Γ := Γ)).cost ≤ cpaArmB0 S F + 14 := by
  have hl := AuthCoreKCostCpa.liftAuthPrim1_cost_two_mul_le (cpaRecvInner S F opk)
    (.pair (.pair (.snd (.snd (.fst .v1))) .v0) .v2 :
      Expr pqAtomicOps (authRecvQAtomicTy :: .prod (embedTy cpaStTy) roBothAvlTy :: shA :: Γ) _)
  let Δr := [idealShadowTy, recvQTy, authHybridStateFixedTy,
    .prod (.prod authHybridStateFixedTy recvQTy) idealShadowTy]
  have hc := cpaRecvKC_cost_le S F.K_on F.K_ro opk
    (.zero : Var [authHybridStateFixedTy, .prod (.prod authHybridStateFixedTy recvQTy) idealShadowTy] _)
    (.zero : Var [recvQTy, authHybridStateFixedTy,
      .prod (.prod authHybridStateFixedTy recvQTy) idealShadowTy] _)
    (.zero : Var Δr _) (Δ := Δr)
  have hr := cpaRecvKC_r64_le S F.K_on F.K_ro opk
    (.zero : Var [authHybridStateFixedTy, .prod (.prod authHybridStateFixedTy recvQTy) idealShadowTy] _)
    (.zero : Var [recvQTy, authHybridStateFixedTy,
      .prod (.prod authHybridStateFixedTy recvQTy) idealShadowTy] _)
    (.zero : Var Δr _) (Δ := Δr)
  have hs := syncFixedShadowRespC_cost_le (I := pqAuthPrimIface) F.K_cap
    (.v0 : Expr pqAtomicOps
      (embedTy RSF :: authRecvQAtomicTy :: .prod (embedTy cpaStTy) roBothAvlTy :: Γ) _)
    (.snd .v2)
  unfold cpaRecvArmC
  rw [shadowBind2C_cost, liftAuthPrim1_eq]
  simp only [cpaRecvInner, letV, bindV, v, cost_letC, queries_letC, cpaRebuildE, Comp.cost,
    Comp.queries, Expr.cost, Expr.v0, Expr.v1, Expr.v2] at hl hs ⊢
  unfold cpaArmB0
  omega

theorem cpaKindHandlePreC_costAt_kind1_le (S : Setup) (F : AuthKindFuels)
    (s : (Ty.prod (Ty.prod (embedTy cpaStTy) roBothAvlTy) shA).denote) (q : AuthQuery S)
    (hk : authQueryKind q = 1) :
    (cpaKindHandlePreC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      4420 * bits F.K_cap + 1668 := by
  unfold cpaKindHandlePreC
  refine le_trans (dispatchAuthQ_v1_costAt_kind1_le _ _ _ _ _ _ _ _ _ _ _ _ s q .nil
    (B₁ := 4420 * bits F.K_cap + 1630 + 14 + 4) hk
    (cpaWrapInl_cost_le S (cpaShArm_cost_le (AuthCoreKCostCpa.cpaRoArm_cost_tight S F)))
    (cpaWrapInl_cost_le S (cpaShArm_cost_le (AuthCoreKCostCpa.cpaRoRootArm_cost_tight S F))))
    (by omega)

private abbrev cpaSendPreInner (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp pqxdhOps pqPrimIface [.prod (.prod cpaStTy sendQTy) idealShadowTy]
      (.prod (.sum (.prod authRespTy cpaStTy)
        (.prod (.prod (B 8318) (.prod (B authMaxMsgLen) (B authMaxMsgLen))) (.prod cpaPayloadTy cpaStTy))) idealShadowTy) :=
  letV (.fst (.fst (.var .zero))) fun s =>
  letV (.snd (.fst (.var (.succ .zero)))) fun x =>
  letV (.snd (.var (.succ (.succ .zero)))) fun sh =>
  letV (.fst (v s)) fun idx =>
  letV (.fst (.snd (v s))) fun ns =>
  letV (.snd (.snd (v s))) fun fhst =>
  bindV (cpaSendSlotKB S F.K_on F.K_ro opk true idx ns fhst x sh) fun rs =>
  letV (.fst (v rs)) fun r =>
  caseSumV (v r)
    (fun d => .ret (.pair (.inl (.pair (.fst (v d)) (.pair (v idx) (.snd (v d)))))
      (.snd (v rs))))
    (fun p => .ret (.pair (.inr (.pair (.fst (v p))
      (.pair (.fst (.snd (v p))) (.pair (v idx) (.snd (.snd (v p)))))))
      (.snd (v rs))))

private abbrev cpaSendPreArmH (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)} :
    Comp pqAtomicOps pqAuthPrimIface (authSendQAtomicTy :: cpaSHT :: Γ)
      (.sum (.prod (authCodec S).R cpaSHT)
        (.prod (.prod (PB authMaxAdLen) (.prod (PB authMaxMsgLen) (PB authMaxMsgLen))) (.prod (embedTy cpaPayloadTy) cpaSHT))) :=
  .bind (.ret (.fst .v1))
    (.bind (.ret (.snd .v2))
      (.bind (liftAuthPrim1 (cpaSendPreInner S F opk) (.pair (.pair (.fst .v1) .v2) .v0))
        (.caseSum (.fst .v0)
          (.bind (syncRoBothC F.K_cap
              (fixedRoCacheE (.snd (.snd (.snd .v0))))
              (fixedRootRoCacheE (.snd (.snd (.snd .v0))))
              (.snd .v3))
            (.ret (.inl (.pair (.fst .v1) (.pair (.pair (.snd .v1) .v0) (.snd .v2))))))
          (.ret (.inr (.pair (.fst .v0)
            (.pair (.fst (.snd .v0)) (.pair (.pair (.snd (.snd .v0)) (.snd .v3)) (.snd .v1)))))))))

private abbrev cpaSendPostInner (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp pqxdhOps pqPrimIface [.prod (.prod cpaStTy sendQTy) idealShadowTy]
      (.prod (.prod authRespTy cpaStTy) idealShadowTy) :=
  letV (.fst (.fst (.var .zero))) fun s =>
  letV (.snd (.fst (.var (.succ .zero)))) fun x =>
  letV (.snd (.var (.succ (.succ .zero)))) fun sh =>
  letV (.fst (v s)) fun idx =>
  letV (.fst (.snd (v s))) fun ns =>
  letV (.snd (.snd (v s))) fun fhst =>
  bindV (cpaSendSlotKB S F.K_on F.K_ro opk false idx ns fhst x sh) fun rs =>
  letV (.fst (v rs)) fun r =>
  caseSumV (v r)
    (fun d => .ret (.pair (.pair (.fst (v d)) (.pair (v idx) (.snd (v d)))) (.snd (v rs))))
    (fun _ => .ret (.pair (.pair aNone (.pair (v idx) (.pair (v ns) (v fhst)))) (.snd (v rs))))

private abbrev cpaSendPostArmH (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)} :
    Comp pqAtomicOps pqAuthPrimIface (authSendQAtomicTy :: cpaSHT :: Γ)
      (.prod (authCodec S).R cpaSHT) :=
  shadowBindC (t := embedTy (.prod authRespTy cpaStTy))
    (liftAuthPrim1 (cpaSendPostInner S F opk) (.pair (.pair (.fst .v1) .v0) .v2))
    (.bind (syncRoBothC F.K_cap
        (fixedRoCacheE (.snd (.snd (.snd .v0))))
        (fixedRootRoCacheE (.snd (.snd (.snd .v0))))
        (.snd .v2))
      (.ret (.pair (.fst .v1) (.pair (.snd .v1) .v0))))

private abbrev cpaSendΔ : List (Ty pqSig) :=
  [authHybridStateFixedTy, .nat, .nat, idealShadowTy, sendQTy, cpaStTy,
    .prod (.prod cpaStTy sendQTy) idealShadowTy]

private theorem cpaSendPreArm_cost_le (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)} :
    (cpaSendPreArmH S F opk (Γ := Γ)).cost ≤ cpaArmB0 S F + 14 + 4 := by
  have hl := AuthCoreKCostCpa.liftAuthPrim1_cost_two_mul_le (cpaSendPreInner S F opk)
    (.pair (.pair (.fst .v1) .v2) .v0 :
      Expr pqAtomicOps (shA :: cpaSRT :: authSendQAtomicTy :: cpaSHT :: Γ) _)
  have hc := cpaSendSlotKB_cost_le S F.K_on F.K_ro opk true
    (.zero : Var [.nat, idealShadowTy, sendQTy, cpaStTy, .prod (.prod cpaStTy sendQTy) idealShadowTy] _)
    (.zero : Var [.nat, .nat, idealShadowTy, sendQTy, cpaStTy, .prod (.prod cpaStTy sendQTy) idealShadowTy] _)
    (.zero : Var cpaSendΔ _)
    (.zero : Var [sendQTy, cpaStTy, .prod (.prod cpaStTy sendQTy) idealShadowTy] _)
    (.zero : Var [idealShadowTy, sendQTy, cpaStTy, .prod (.prod cpaStTy sendQTy) idealShadowTy] _)
    (Δ := cpaSendΔ)
  have hr := cpaSendSlotKB_r64_le S F.K_on F.K_ro opk true
    (.zero : Var [.nat, idealShadowTy, sendQTy, cpaStTy, .prod (.prod cpaStTy sendQTy) idealShadowTy] _)
    (.zero : Var [.nat, .nat, idealShadowTy, sendQTy, cpaStTy, .prod (.prod cpaStTy sendQTy) idealShadowTy] _)
    (.zero : Var cpaSendΔ _)
    (.zero : Var [sendQTy, cpaStTy, .prod (.prod cpaStTy sendQTy) idealShadowTy] _)
    (.zero : Var [idealShadowTy, sendQTy, cpaStTy, .prod (.prod cpaStTy sendQTy) idealShadowTy] _)
    (Δ := cpaSendΔ)
  have hA := AuthCoreKCostCpa.syncCpaSendRoC_cost_le F.K_cap
    (.snd (.snd (.snd (.v0 : Expr pqAtomicOps
      (embedTy (.prod authRespTy cpaStTy) ::
        embedTy (.prod (.sum (.prod authRespTy cpaStTy)
          (.prod (.prod (B 8318) (.prod (B authMaxMsgLen) (B authMaxMsgLen))) (.prod cpaPayloadTy cpaStTy))) idealShadowTy) ::
        shA :: cpaSRT :: authSendQAtomicTy :: cpaSHT :: Γ) _))))
    (.snd .v3)
  unfold cpaSendPreArmH
  rw [liftAuthPrim1_eq]
  simp only [cpaSendPreInner, letV, bindV, caseSumV, v, cost_letC, queries_letC,
    Comp.cost, Expr.cost, Comp.queries, Expr.v0, Expr.v1, Expr.v2, Expr.v3] at hl hA ⊢
  unfold cpaArmB0
  omega

private theorem cpaSendPostArm_cost_le (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)} :
    (cpaSendPostArmH S F opk (Γ := Γ)).cost ≤ cpaArmB0 S F + 14 := by
  have hl := AuthCoreKCostCpa.liftAuthPrim1_cost_two_mul_le (cpaSendPostInner S F opk)
    (.pair (.pair (.fst .v1) .v0) .v2 :
      Expr pqAtomicOps (authSendQAtomicTy :: cpaSRT :: shA :: Γ) _)
  have hc := cpaSendSlotKB_cost_le S F.K_on F.K_ro opk false
    (.zero : Var [.nat, idealShadowTy, sendQTy, cpaStTy, .prod (.prod cpaStTy sendQTy) idealShadowTy] _)
    (.zero : Var [.nat, .nat, idealShadowTy, sendQTy, cpaStTy, .prod (.prod cpaStTy sendQTy) idealShadowTy] _)
    (.zero : Var cpaSendΔ _)
    (.zero : Var [sendQTy, cpaStTy, .prod (.prod cpaStTy sendQTy) idealShadowTy] _)
    (.zero : Var [idealShadowTy, sendQTy, cpaStTy, .prod (.prod cpaStTy sendQTy) idealShadowTy] _)
    (Δ := cpaSendΔ)
  have hr := cpaSendSlotKB_r64_le S F.K_on F.K_ro opk false
    (.zero : Var [.nat, idealShadowTy, sendQTy, cpaStTy, .prod (.prod cpaStTy sendQTy) idealShadowTy] _)
    (.zero : Var [.nat, .nat, idealShadowTy, sendQTy, cpaStTy, .prod (.prod cpaStTy sendQTy) idealShadowTy] _)
    (.zero : Var cpaSendΔ _)
    (.zero : Var [sendQTy, cpaStTy, .prod (.prod cpaStTy sendQTy) idealShadowTy] _)
    (.zero : Var [idealShadowTy, sendQTy, cpaStTy, .prod (.prod cpaStTy sendQTy) idealShadowTy] _)
    (Δ := cpaSendΔ)
  have hA := AuthCoreKCostCpa.syncCpaSendRoC_cost_le F.K_cap
    (.snd (.snd (.snd (.v0 : Expr pqAtomicOps
      (embedTy (.prod authRespTy cpaStTy) :: authSendQAtomicTy :: cpaSRT :: Γ) _))))
    (.snd .v2)
  unfold cpaSendPostArmH
  rw [shadowBindC_cost, liftAuthPrim1_eq]
  simp only [cpaSendPostInner, letV, bindV, caseSumV, v, aNone, cost_letC, queries_letC,
    Comp.cost, Expr.cost, Comp.queries, Expr.v0, Expr.v1, Expr.v2] at hl hA ⊢
  unfold cpaArmB0
  omega

theorem cpaKindHandlePreC_costAt_kind0_le (S : Setup) (F : AuthKindFuels)
    (s : (Ty.prod (Ty.prod (embedTy cpaStTy) roBothAvlTy) shA).denote) (q : AuthQuery S)
    (hk : authQueryKind q = 0) :
    (cpaKindHandlePreC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      137100 + 6100 * F.K_on + 2400 * min F.K_on S.N_dh + 11300 * min F.K_on S.N_sess_tot +
        797 * F.K_ro + (8500 * bits F.K_cap + 2430) := by
  unfold cpaKindHandlePreC
  refine le_trans (dispatchAuthQ_v1_costAt_kind0_le _ _ _ _ _ _ _ _ _ _ _ _ s q .nil
    (B₀ := cpaArmB0 S F + 14 + 4) hk
    (cpaWrapInl_cost_le S (cpaShArm_plain_cost_le S F (AuthCoreKCostCpa.cpaInitPrinArm_cost_le S F)))
    (cpaWrapInl_cost_le S (cpaShArm_plain_cost_le S F (AuthCoreKCostCpa.cpaCorruptArm_cost_le S F)))
    (cpaWrapInl_cost_le S (cpaShArm_plain_cost_le S F (AuthCoreKCostCpa.cpaGenSpkArm_cost_le S F)))
    (cpaWrapInl_cost_le S (cpaShArm_plain_cost_le S F (AuthCoreKCostCpa.cpaGenOpkArm_cost_le S F)))
    (cpaSendPreArm_cost_le S F true)
    (cpaSendPreArm_cost_le S F false)
    (cpaWrapInl_cost_le S (cpaRecvArmC_cost_le S F true))
    (cpaWrapInl_cost_le S (cpaRecvArmC_cost_le S F false))
    (le_trans (cpaWrapInl_cost_le S (cpaShArm_cost_le (B := 40)
        (by simp only [Comp.cost, Expr.cost, Expr.v1, aNoneAtomicE]; omega)))
      (by unfold cpaArmB0; omega))
    (cpaWrapInl_cost_le S (cpaShArm_plain_cost_le S F (AuthCoreKCostCpa.cpaRegisterArm_cost_le S F))))
    (by unfold cpaArmB0; omega)

theorem cpaKindHandlePreC_cost_le (S : Setup) (F : AuthKindFuels) :
    (cpaKindHandlePreC S F).cost ≤
      137100 + 6100 * F.K_on + 2400 * min F.K_on S.N_dh + 11300 * min F.K_on S.N_sess_tot +
        797 * F.K_ro + (8500 * bits F.K_cap + 2430) := by
  unfold cpaKindHandlePreC; dsimp only
  refine le_trans (dispatchAuthQ_cost_le _ _ _ _ _ _ _ _ _ _ _ _ _ (B := cpaArmB0 S F + 14 + 4)
    (cpaWrapInl_cost_le S (cpaShArm_plain_cost_le S F (AuthCoreKCostCpa.cpaInitPrinArm_cost_le S F)))
    (cpaWrapInl_cost_le S (cpaShArm_plain_cost_le S F (AuthCoreKCostCpa.cpaCorruptArm_cost_le S F)))
    (cpaWrapInl_cost_le S (cpaShArm_plain_cost_le S F (AuthCoreKCostCpa.cpaGenSpkArm_cost_le S F)))
    (cpaWrapInl_cost_le S (cpaShArm_plain_cost_le S F (AuthCoreKCostCpa.cpaGenOpkArm_cost_le S F)))
    (cpaSendPreArm_cost_le S F true)
    (cpaSendPreArm_cost_le S F false)
    (cpaWrapInl_cost_le S (cpaRecvArmC_cost_le S F true))
    (cpaWrapInl_cost_le S (cpaRecvArmC_cost_le S F false))
    (cpaWrapInl_cost_le S (cpaShArm_plain_cost_le S F (AuthCoreKCostCpa.cpaRoArm_cost_le S F)))
    (cpaWrapInl_cost_le S (cpaShArm_plain_cost_le S F (AuthCoreKCostCpa.cpaRoRootArm_cost_le S F)))
    (le_trans (cpaWrapInl_cost_le S (cpaShArm_cost_le (B := 40)
        (by simp only [Comp.cost, Expr.cost, Expr.v1, aNoneAtomicE]; omega)))
      (by unfold cpaArmB0; omega))
    (cpaWrapInl_cost_le S (cpaShArm_plain_cost_le S F (AuthCoreKCostCpa.cpaRegisterArm_cost_le S F)))) ?_
  simp only [Expr.cost]; unfold cpaArmB0; omega

theorem cpaKindChDoneC_cost_le :
    cpaKindChDoneC.cost ≤ 25000 :=
  AuthCoreKCostCpa.cpaKindChDoneC_cost_le

private theorem cpaResumeHC_cost_eq : cpaResumeHC.cost = 25711 := by
  simp only [cpaResumeHC, finishCpaHC_cost,
    letV, bindV, cost_letC, getDBytes, eCaseOpt, cost_litB,
    v, Comp.cost, Expr.cost, List.length_nil, bits_1,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authMaxWireLen_val]
  omega

private theorem cpaResumeHC_queries_eq :
    cpaResumeHC.queries primW primWS = 3 := by
  simp [cpaResumeHC, finishCpaHC_queries, letV, bindV, queries_letC, Comp.queries]

theorem cpaKindResumeC_cost_le (S : Setup) :
    (cpaKindResumeC S).cost ≤ 38800 := by
  have hc : cpaResumeHC.cost = 25711 := cpaResumeHC_cost_eq
  have hr64 : cpaResumeHC.queries (fun _ => 0) (sampR64W tlAuthPrim.hsmp) = 0 := by
    simp [cpaResumeHC, _root_.SignalPqxdh.Security.ReductionDsl.AuthAead.finishCpaHC, letV, bindV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV, queryPrim, queries_letC,
      Comp.queries]
  have hm := mapComp_cost_two_mul_le tlAuthPrim cpaResumeHC
  unfold cpaKindResumeC
  simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v1]
  rw [compRename_cost]
  omega

theorem cpaKindHandlePostC_costAt_kind1_le (S : Setup) (F : AuthKindFuels)
    (s : (Ty.prod (Ty.prod (embedTy cpaStTy) roBothAvlTy) shA).denote) (q : AuthQuery S)
    (hk : authQueryKind q = 1) :
    (cpaKindHandlePostC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      4420 * bits F.K_cap + 1664 := by
  unfold cpaKindHandlePostC
  refine le_trans (dispatchAuthQ_v1_costAt_kind1_le _ _ _ _ _ _ _ _ _ _ _ _ s q .nil
    (B₁ := 4420 * bits F.K_cap + 1630 + 14) hk
    (cpaShArm_cost_le (AuthCoreKCostCpa.cpaRoArm_cost_tight S F))
    (cpaShArm_cost_le (AuthCoreKCostCpa.cpaRoRootArm_cost_tight S F))) (by omega)

theorem cpaKindHandlePostC_costAt_kind0_le (S : Setup) (F : AuthKindFuels)
    (s : (Ty.prod (Ty.prod (embedTy cpaStTy) roBothAvlTy) shA).denote) (q : AuthQuery S)
    (hk : authQueryKind q = 0) :
    (cpaKindHandlePostC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      137100 + 6100 * F.K_on + 2400 * min F.K_on S.N_dh + 11300 * min F.K_on S.N_sess_tot +
        797 * F.K_ro + (8500 * bits F.K_cap + 2430) := by
  unfold cpaKindHandlePostC
  refine le_trans (dispatchAuthQ_v1_costAt_kind0_le _ _ _ _ _ _ _ _ _ _ _ _ s q .nil
    (B₀ := cpaArmB0 S F + 14) hk
    (cpaShArm_plain_cost_le S F (AuthCoreKCostCpa.cpaInitPrinArm_cost_le S F))
    (cpaShArm_plain_cost_le S F (AuthCoreKCostCpa.cpaCorruptArm_cost_le S F))
    (cpaShArm_plain_cost_le S F (AuthCoreKCostCpa.cpaGenSpkArm_cost_le S F))
    (cpaShArm_plain_cost_le S F (AuthCoreKCostCpa.cpaGenOpkArm_cost_le S F))
    (cpaSendPostArm_cost_le S F true)
    (cpaSendPostArm_cost_le S F false)
    (cpaRecvArmC_cost_le S F true)
    (cpaRecvArmC_cost_le S F false)
    (le_trans (cpaShArm_cost_le (B := 40)
        (by simp only [Comp.cost, Expr.cost, Expr.v1, aNoneAtomicE]; omega))
      (by unfold cpaArmB0; omega))
    (cpaShArm_plain_cost_le S F (AuthCoreKCostCpa.cpaRegisterArm_cost_le S F)))
    (by unfold cpaArmB0; omega)

theorem cpaKindHandlePostC_cost_le (S : Setup) (F : AuthKindFuels) :
    (cpaKindHandlePostC S F).cost ≤
      137100 + 6100 * F.K_on + 2400 * min F.K_on S.N_dh + 11300 * min F.K_on S.N_sess_tot +
        797 * F.K_ro + (8500 * bits F.K_cap + 2430) := by
  unfold cpaKindHandlePostC; dsimp only
  refine le_trans (dispatchAuthQ_cost_le _ _ _ _ _ _ _ _ _ _ _ _ _ (B := cpaArmB0 S F + 14)
    (cpaShArm_plain_cost_le S F (AuthCoreKCostCpa.cpaInitPrinArm_cost_le S F))
    (cpaShArm_plain_cost_le S F (AuthCoreKCostCpa.cpaCorruptArm_cost_le S F))
    (cpaShArm_plain_cost_le S F (AuthCoreKCostCpa.cpaGenSpkArm_cost_le S F))
    (cpaShArm_plain_cost_le S F (AuthCoreKCostCpa.cpaGenOpkArm_cost_le S F))
    (cpaSendPostArm_cost_le S F true)
    (cpaSendPostArm_cost_le S F false)
    (cpaRecvArmC_cost_le S F true)
    (cpaRecvArmC_cost_le S F false)
    (cpaShArm_plain_cost_le S F (AuthCoreKCostCpa.cpaRoArm_cost_le S F))
    (cpaShArm_plain_cost_le S F (AuthCoreKCostCpa.cpaRoRootArm_cost_le S F))
    (le_trans (cpaShArm_cost_le (B := 40)
        (by simp only [Comp.cost, Expr.cost, Expr.v1, aNoneAtomicE]; omega))
      (by unfold cpaArmB0; omega))
    (cpaShArm_plain_cost_le S F (AuthCoreKCostCpa.cpaRegisterArm_cost_le S F))) ?_
  simp only [Expr.cost]; unfold cpaArmB0; omega

theorem cpaKindFinishC_cost_le (S : Setup) (F : AuthKindFuels) :
    (cpaKindFinishC S F).cost ≤
      200 + 620 * min F.K_on S.N_dh + 1632 * (min F.K_on S.N_dh) ^ 2 +
        150 * F.K_on + 14267 * F.K_on ^ 2 :=
  AuthCoreKCostCpa.cpaKindFinishC_cost_le S F

theorem cpaKindInitC_queries_prim_le (S : Setup) (b : QueryBudget) :
    (cpaKindInitC S b).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight = 0 :=
  AuthCoreKCostCpa.cpaKindInitC_queries_prim_le S b

private theorem cpaWrapInl_queries_prim_le (S : Setup) {a b σ : Ty pqAtomicSig}
    {Γ : List (Ty pqAtomicSig)}
    {m : Comp pqAtomicOps pqAuthPrimIface (a :: σ :: Γ) (.prod (authCodec S).R σ)}
    (hm : m.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ AuthCoreKCostCpa.cpaArmQ0 S) :
    (Comp.bind m (.ret (.inl .v0)) :
      Comp pqAtomicOps pqAuthPrimIface (a :: σ :: Γ)
        (.sum (.prod (authCodec S).R σ) b)).queries
        authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ AuthCoreKCostCpa.cpaArmQ0 S := by
  simpa only [Comp.queries, Nat.add_zero] using hm

private theorem cpaShArm_queries_prim_le {a r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {m : Comp pqAtomicOps pqAuthPrimIface (a :: cpaSRT :: Γ) (.prod r cpaSRT)} {Q : ℕ}
    (hm : m.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q) :
    (shadowArmC (sh := shA) m).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q := by
  rw [shadowArmC_queries]; exact hm

private theorem cpaRecvArmC_queries_prim_le (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)} :
    (cpaRecvArmC S F opk (Γ := Γ)).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      AuthCoreKCostCpa.cpaArmQ0 S := by
  let Δr := [idealShadowTy, recvQTy, authHybridStateFixedTy,
    .prod (.prod authHybridStateFixedTy recvQTy) idealShadowTy]
  have hq : (cpaRecvKC S F.K_on F.K_ro opk
      (.zero : Var [authHybridStateFixedTy, .prod (.prod authHybridStateFixedTy recvQTy) idealShadowTy] _)
      (.zero : Var [recvQTy, authHybridStateFixedTy,
        .prod (.prod authHybridStateFixedTy recvQTy) idealShadowTy] _)
      (.zero : Var Δr _) (Δ := Δr)).queries (fun _ => 1) (fun _ => 0) ≤
      25 + 20 * min F.K_on S.N_dh + 10 * min F.K_on S.N_sess_tot :=
    cpaRecvKC_queries_prim_le S F.K_on F.K_ro opk _ _ _
  have hdh : min F.K_on S.N_dh ≤ S.N_dh := Nat.min_le_right _ _
  have hsess : min F.K_on S.N_sess_tot ≤ S.N_sess_tot := Nat.min_le_right _ _
  unfold cpaRecvArmC
  rw [shadowBind2C_queries, liftAuthPrim1_eq]
  simp only [Comp.queries, syncFixedShadowRespC_queries_zero, Nat.add_zero]
  refine le_trans (AuthCoreKCostCpa.liftAuthPrim1_queries_prim_le _ _) ?_
  simp only [letV, bindV, v, queries_letC, Comp.queries, Nat.add_zero]
  unfold AuthCoreKCostCpa.cpaArmQ0; omega

private theorem cpaSendSlot_queries_aux (S : Setup) (F : AuthKindFuels) (opk pre : Bool) :
    (cpaSendSlotKB S F.K_on F.K_ro opk pre
      (.zero : Var [.nat, idealShadowTy, sendQTy, cpaStTy,
        .prod (.prod cpaStTy sendQTy) idealShadowTy] _)
      (.zero : Var [.nat, .nat, idealShadowTy, sendQTy, cpaStTy,
        .prod (.prod cpaStTy sendQTy) idealShadowTy] _)
      (.zero : Var cpaSendΔ _)
      (.zero : Var [sendQTy, cpaStTy, .prod (.prod cpaStTy sendQTy) idealShadowTy] _)
      (.zero : Var [idealShadowTy, sendQTy, cpaStTy, .prod (.prod cpaStTy sendQTy) idealShadowTy] _)
      (Δ := cpaSendΔ)).queries (fun _ => 1) (fun _ => 0) ≤
      28 + 20 * min F.K_on S.N_dh :=
  cpaSendSlotKB_queries_prim_le S F.K_on F.K_ro opk pre _ _ _ _ _

theorem cpaKindHandlePreC_queries_prim_le (S : Setup) (F : AuthKindFuels) :
    (cpaKindHandlePreC S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      40 + 30 * S.N_dh + 12 * S.N_sess_tot := by
  have hSend : ∀ opk : Bool,
      (cpaSendPreArmH S F opk (Γ := [(authCodec S).Q])).queries
        authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ AuthCoreKCostCpa.cpaArmQ0 S := fun opk => by
    have hq := cpaSendSlot_queries_aux S F opk true
    have hdh : min F.K_on S.N_dh ≤ S.N_dh := Nat.min_le_right _ _
    unfold cpaSendPreArmH
    rw [liftAuthPrim1_eq]
    simp only [Comp.queries, syncRoBothC_queries_zero, Nat.add_zero, Nat.zero_add, Nat.max_self]
    refine le_trans (AuthCoreKCostCpa.liftAuthPrim1_queries_prim_le _ _) ?_
    simp only [cpaSendPreInner, letV, bindV, caseSumV, v, queries_letC, Comp.queries,
      Nat.add_zero, Nat.max_self]
    unfold AuthCoreKCostCpa.cpaArmQ0; omega
  unfold cpaKindHandlePreC; dsimp only
  rw [cpaBaseArmC_eq, cpaRebuildE_eq]
  exact dispatchAuthQ_queries_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (cpaWrapInl_queries_prim_le S (cpaShArm_queries_prim_le (AuthCoreKCostCpa.cpaBaseArmC_queries_prim_le S _ (initPrin1KeyFixedKB_queries_prim_le F _ _) (by unfold AuthCoreKCostCpa.cpaArmQ0; omega))))
    (cpaWrapInl_queries_prim_le S (cpaShArm_queries_prim_le (AuthCoreKCostCpa.cpaBaseArmC_queries_prim_le S _ (Nat.le_of_eq (corruptFixedKB_queries_prim_le F _ _)) (by unfold AuthCoreKCostCpa.cpaArmQ0; omega))))
    (cpaWrapInl_queries_prim_le S (cpaShArm_queries_prim_le (AuthCoreKCostCpa.cpaBaseArmC_queries_prim_le S _ (genSpkFixedKB_queries_prim_le F _ _) (by unfold AuthCoreKCostCpa.cpaArmQ0; omega))))
    (cpaWrapInl_queries_prim_le S (cpaShArm_queries_prim_le (AuthCoreKCostCpa.cpaBaseArmC_queries_prim_le S _ (genOpkFixedKB_queries_prim_le F _ _) (by unfold AuthCoreKCostCpa.cpaArmQ0; omega))))
    (hSend true) (hSend false)
    (cpaWrapInl_queries_prim_le S (cpaRecvArmC_queries_prim_le S F true))
    (cpaWrapInl_queries_prim_le S (cpaRecvArmC_queries_prim_le S F false))
    (cpaWrapInl_queries_prim_le S (cpaShArm_queries_prim_le (AuthCoreKCostCpa.cpaRoArm_queries_prim_le S F)))
    (cpaWrapInl_queries_prim_le S (cpaShArm_queries_prim_le (AuthCoreKCostCpa.cpaRoRootArm_queries_prim_le S F)))
    (by simp only [Comp.queries, shadowArmC_queries]; exact Nat.zero_le _)
    (cpaWrapInl_queries_prim_le S (cpaShArm_queries_prim_le (AuthCoreKCostCpa.cpaBaseArmC_queries_prim_le S _ (registerFixedKB_queries_prim_le _ _) (by unfold AuthCoreKCostCpa.cpaArmQ0; omega))))

theorem cpaKindChDoneC_queries_prim_le :
    cpaKindChDoneC.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight = 0 :=
  AuthCoreKCostCpa.cpaKindChDoneC_queries_prim_le

theorem cpaKindResumeC_queries_prim_le (S : Setup) :
    (cpaKindResumeC S).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ 3 := by
  have hq : cpaResumeHC.queries primW primWS = 3 := cpaResumeHC_queries_eq
  have hm := mapComp_queries_le tlAuthPrim primW primWS
    authPrimIfacePrimQueryWeight tlAuthPrim_primW cpaResumeHC
  unfold cpaKindResumeC
  simp only [Comp.queries, Nat.zero_add]
  rw [compRename_queries]
  exact le_trans hm (by omega)

theorem cpaKindHandlePostC_queries_prim_le (S : Setup) (F : AuthKindFuels) :
    (cpaKindHandlePostC S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      40 + 30 * S.N_dh + 12 * S.N_sess_tot := by
  have hSend : ∀ opk : Bool,
      (cpaSendPostArmH S F opk (Γ := [(authCodec S).Q])).queries
        authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ AuthCoreKCostCpa.cpaArmQ0 S := fun opk => by
    have hq := cpaSendSlot_queries_aux S F opk false
    have hdh : min F.K_on S.N_dh ≤ S.N_dh := Nat.min_le_right _ _
    unfold cpaSendPostArmH
    rw [shadowBindC_queries, liftAuthPrim1_eq]
    simp only [Comp.queries, syncRoBothC_queries_zero, Nat.add_zero]
    refine le_trans (AuthCoreKCostCpa.liftAuthPrim1_queries_prim_le _ _) ?_
    simp only [cpaSendPostInner, letV, bindV, caseSumV, v, queries_letC, Comp.queries,
      Nat.add_zero, Nat.max_self]
    unfold AuthCoreKCostCpa.cpaArmQ0; omega
  unfold cpaKindHandlePostC; dsimp only
  rw [cpaBaseArmC_eq, cpaRebuildE_eq]
  exact dispatchAuthQ_queries_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (cpaShArm_queries_prim_le (AuthCoreKCostCpa.cpaBaseArmC_queries_prim_le S _ (initPrin1KeyFixedKB_queries_prim_le F _ _) (by unfold AuthCoreKCostCpa.cpaArmQ0; omega)))
    (cpaShArm_queries_prim_le (AuthCoreKCostCpa.cpaBaseArmC_queries_prim_le S _ (Nat.le_of_eq (corruptFixedKB_queries_prim_le F _ _)) (by unfold AuthCoreKCostCpa.cpaArmQ0; omega)))
    (cpaShArm_queries_prim_le (AuthCoreKCostCpa.cpaBaseArmC_queries_prim_le S _ (genSpkFixedKB_queries_prim_le F _ _) (by unfold AuthCoreKCostCpa.cpaArmQ0; omega)))
    (cpaShArm_queries_prim_le (AuthCoreKCostCpa.cpaBaseArmC_queries_prim_le S _ (genOpkFixedKB_queries_prim_le F _ _) (by unfold AuthCoreKCostCpa.cpaArmQ0; omega)))
    (hSend true) (hSend false)
    (cpaRecvArmC_queries_prim_le S F true)
    (cpaRecvArmC_queries_prim_le S F false)
    (cpaShArm_queries_prim_le (AuthCoreKCostCpa.cpaRoArm_queries_prim_le S F))
    (cpaShArm_queries_prim_le (AuthCoreKCostCpa.cpaRoRootArm_queries_prim_le S F))
    (by simp only [Comp.queries, shadowArmC_queries]; exact Nat.zero_le _)
    (cpaShArm_queries_prim_le (AuthCoreKCostCpa.cpaBaseArmC_queries_prim_le S _ (registerFixedKB_queries_prim_le _ _) (by unfold AuthCoreKCostCpa.cpaArmQ0; omega)))

theorem cpaKindFinishC_queries_prim_le (S : Setup) (F : AuthKindFuels) :
    (cpaKindFinishC S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      20 + 20 * S.N_dh :=
  AuthCoreKCostCpa.cpaKindFinishC_queries_prim_le S F

private theorem cpaWrapInl_size (S : Setup) {a b σ : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (m : Comp pqAtomicOps pqAuthPrimIface (a :: σ :: Γ) (.prod (authCodec S).R σ)) :
    (Comp.bind m (.ret (.inl .v0)) :
      Comp pqAtomicOps pqAuthPrimIface (a :: σ :: Γ) (.sum (.prod (authCodec S).R σ) b)).size =
      m.size + 4 := by
  simp only [Comp.size, Expr.size, Expr.v0]

private theorem cpaRecvArmC_size_le (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)} :
    (cpaRecvArmC S F opk (Γ := Γ)).size ≤
      130000 + 300 * bits F.K_on + 100 * bits F.K_ro + 4 * bits (avlHeightCap F.K_cap) := by
  have hl := AuthCoreKCostCpa.liftAuthPrim1_size_le (cpaRecvInner S F opk)
    (.pair (.pair (.snd (.snd (.fst .v1))) .v0) .v2 :
      Expr pqAtomicOps (authRecvQAtomicTy :: .prod (embedTy cpaStTy) roBothAvlTy :: shA :: Γ) _)
  let Δr := [idealShadowTy, recvQTy, authHybridStateFixedTy,
    .prod (.prod authHybridStateFixedTy recvQTy) idealShadowTy]
  have hz := cpaRecvKC_size_le S F.K_on F.K_ro opk
    (.zero : Var [authHybridStateFixedTy, .prod (.prod authHybridStateFixedTy recvQTy) idealShadowTy] _)
    (.zero : Var [recvQTy, authHybridStateFixedTy,
      .prod (.prod authHybridStateFixedTy recvQTy) idealShadowTy] _)
    (.zero : Var Δr _) (Δ := Δr)
  have hlt := cpaRecvKC_litSize_le S F.K_on F.K_ro opk
    (.zero : Var [authHybridStateFixedTy, .prod (.prod authHybridStateFixedTy recvQTy) idealShadowTy] _)
    (.zero : Var [recvQTy, authHybridStateFixedTy,
      .prod (.prod authHybridStateFixedTy recvQTy) idealShadowTy] _)
    (.zero : Var Δr _) (Δ := Δr)
  have hs := syncFixedShadowRespC_size_le (I := pqAuthPrimIface) F.K_cap
    (.v0 : Expr pqAtomicOps
      (embedTy RSF :: authRecvQAtomicTy :: .prod (embedTy cpaStTy) roBothAvlTy :: Γ) _) (.snd .v2)
  unfold cpaRecvArmC
  rw [shadowBind2C_size, liftAuthPrim1_eq]
  simp only [cpaRecvInner, letV, bindV, v, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    cpaRebuildE, Comp.size, Expr.size, compLitSize, exprLitSize, Expr.v0, Expr.v1, Expr.v2,
    Nat.zero_add, Nat.add_zero] at hl hs ⊢
  omega

private theorem cpaSendPreArm_size_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (cpaSendPreArmH S F opk (Γ := [(authCodec S).Q])).size ≤
      130000 + 300 * bits F.K_on + 100 * bits F.K_ro + 4 * bits (avlHeightCap F.K_cap) := by
  have hl := AuthCoreKCostCpa.liftAuthPrim1_size_le (cpaSendPreInner S F opk)
    (.pair (.pair (.fst .v1) .v2) .v0 :
      Expr pqAtomicOps [shA, cpaSRT, authSendQAtomicTy, cpaSHT, (authCodec S).Q] _)
  have hz := cpaSendSlotKB_size_le S F.K_on F.K_ro opk true
    (.zero : Var [.nat, idealShadowTy, sendQTy, cpaStTy, .prod (.prod cpaStTy sendQTy) idealShadowTy] _)
    (.zero : Var [.nat, .nat, idealShadowTy, sendQTy, cpaStTy, .prod (.prod cpaStTy sendQTy) idealShadowTy] _)
    (.zero : Var cpaSendΔ _)
    (.zero : Var [sendQTy, cpaStTy, .prod (.prod cpaStTy sendQTy) idealShadowTy] _)
    (.zero : Var [idealShadowTy, sendQTy, cpaStTy, .prod (.prod cpaStTy sendQTy) idealShadowTy] _)
    (Δ := cpaSendΔ)
  have hlt := cpaSendSlotKB_litSize_le S F.K_on F.K_ro opk true
    (.zero : Var [.nat, idealShadowTy, sendQTy, cpaStTy, .prod (.prod cpaStTy sendQTy) idealShadowTy] _)
    (.zero : Var [.nat, .nat, idealShadowTy, sendQTy, cpaStTy, .prod (.prod cpaStTy sendQTy) idealShadowTy] _)
    (.zero : Var cpaSendΔ _)
    (.zero : Var [sendQTy, cpaStTy, .prod (.prod cpaStTy sendQTy) idealShadowTy] _)
    (.zero : Var [idealShadowTy, sendQTy, cpaStTy, .prod (.prod cpaStTy sendQTy) idealShadowTy] _)
    (Δ := cpaSendΔ)
  let ΓL := [embedTy (.prod authRespTy cpaStTy),
    embedTy (.prod (.sum (.prod authRespTy cpaStTy)
      (.prod (.prod (B 8318) (.prod (B authMaxMsgLen) (B authMaxMsgLen))) (.prod cpaPayloadTy cpaStTy))) idealShadowTy),
    shA, cpaSRT, authSendQAtomicTy, cpaSHT, (authCodec S).Q]
  have hr1 := AuthCoreKCostCpa.fixedRoCacheE_size_le (.snd (.snd (.snd (.v0 : Expr pqAtomicOps ΓL _))))
  have hr2 := AuthCoreKCostCpa.fixedRootRoCacheE_size_le (.snd (.snd (.snd (.v0 : Expr pqAtomicOps ΓL _))))
  have hs := syncRoBothC_size_le (I := pqAuthPrimIface) F.K_cap
    (fixedRoCacheE (.snd (.snd (.snd (.v0 : Expr pqAtomicOps ΓL _)))))
    (fixedRootRoCacheE (.snd (.snd (.snd (.v0 : Expr pqAtomicOps ΓL _))))) (.snd .v3)
  unfold cpaSendPreArmH
  rw [liftAuthPrim1_eq]
  simp only [cpaSendPreInner, letV, bindV, caseSumV, v,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.size, Expr.size,
    compLitSize, exprLitSize, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Nat.zero_add, Nat.add_zero]
    at hl hr1 hr2 hs ⊢
  omega

private theorem cpaSendPostArm_size_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (cpaSendPostArmH S F opk (Γ := [(authCodec S).Q])).size ≤
      130000 + 300 * bits F.K_on + 100 * bits F.K_ro + 4 * bits (avlHeightCap F.K_cap) := by
  have hl := AuthCoreKCostCpa.liftAuthPrim1_size_le (cpaSendPostInner S F opk)
    (.pair (.pair (.fst .v1) .v0) .v2 :
      Expr pqAtomicOps [authSendQAtomicTy, cpaSRT, shA, (authCodec S).Q] _)
  have hz := cpaSendSlotKB_size_le S F.K_on F.K_ro opk false
    (.zero : Var [.nat, idealShadowTy, sendQTy, cpaStTy, .prod (.prod cpaStTy sendQTy) idealShadowTy] _)
    (.zero : Var [.nat, .nat, idealShadowTy, sendQTy, cpaStTy, .prod (.prod cpaStTy sendQTy) idealShadowTy] _)
    (.zero : Var cpaSendΔ _)
    (.zero : Var [sendQTy, cpaStTy, .prod (.prod cpaStTy sendQTy) idealShadowTy] _)
    (.zero : Var [idealShadowTy, sendQTy, cpaStTy, .prod (.prod cpaStTy sendQTy) idealShadowTy] _)
    (Δ := cpaSendΔ)
  have hlt := cpaSendSlotKB_litSize_le S F.K_on F.K_ro opk false
    (.zero : Var [.nat, idealShadowTy, sendQTy, cpaStTy, .prod (.prod cpaStTy sendQTy) idealShadowTy] _)
    (.zero : Var [.nat, .nat, idealShadowTy, sendQTy, cpaStTy, .prod (.prod cpaStTy sendQTy) idealShadowTy] _)
    (.zero : Var cpaSendΔ _)
    (.zero : Var [sendQTy, cpaStTy, .prod (.prod cpaStTy sendQTy) idealShadowTy] _)
    (.zero : Var [idealShadowTy, sendQTy, cpaStTy, .prod (.prod cpaStTy sendQTy) idealShadowTy] _)
    (Δ := cpaSendΔ)
  let ΓP := [embedTy (.prod authRespTy cpaStTy), authSendQAtomicTy, cpaSRT, (authCodec S).Q]
  have hr1 := AuthCoreKCostCpa.fixedRoCacheE_size_le (.snd (.snd (.snd (.v0 : Expr pqAtomicOps ΓP _))))
  have hr2 := AuthCoreKCostCpa.fixedRootRoCacheE_size_le (.snd (.snd (.snd (.v0 : Expr pqAtomicOps ΓP _))))
  have hs := syncRoBothC_size_le (I := pqAuthPrimIface) F.K_cap
    (fixedRoCacheE (.snd (.snd (.snd (.v0 : Expr pqAtomicOps ΓP _)))))
    (fixedRootRoCacheE (.snd (.snd (.snd (.v0 : Expr pqAtomicOps ΓP _))))) (.snd .v2)
  unfold cpaSendPostArmH
  rw [shadowBindC_size, liftAuthPrim1_eq]
  simp only [cpaSendPostInner, letV, bindV, caseSumV, v, aNone,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.size, Expr.size,
    compLitSize, exprLitSize, Expr.v0, Expr.v1, Expr.v2, Nat.zero_add, Nat.add_zero]
    at hl hr1 hr2 hs ⊢
  omega

set_option maxRecDepth 100000 in
private theorem cpaResumeHC_sizes :
    cpaResumeHC.size ≤ 2000 ∧ compLitSize cpaResumeHC ≤ 200 :=
  ⟨by decide, by decide⟩

theorem aeadCpa1KeyKindProgH_size_le (S : Setup) (b : QueryBudget) :
    (aeadCpa1KeyKindProgH S b).size ≤
      reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) := by
  let F := AuthKindFuels.ofBudget S b
  obtain ⟨hInit0, hCh0, hFin0, hRoA0, hRoRA0, hB1_0, hB2_0, hB3_0, hB4_0, hB12_0⟩ :=
    AuthCoreKCostCpa.cpaSharedArms_size_le S b F
  obtain ⟨hbOn, hbRo, hbSend, hbDh, hbDh4, hbAvl⟩ := AuthCoreKCostCpa.bits_fuels_le_stepCostBudget S b
  obtain ⟨hResS, hResL⟩ := cpaResumeHC_sizes
  have hInit : (shadowInitC (sh := shA) (cpaKindInitC S b) .nil).size ≤
      3700 + 20 * bits (min b.q_total S.N_send_tot) := by
    rw [shadowInitC_size, cpaKindInitC_eq]; simp only [Expr.size]; omega
  have hCh : (shadowFstC (sh := shA) cpaKindChDoneC).size ≤ 604 := by
    rw [shadowFstC_size, cpaKindChDoneC_eq]; omega
  have hRes : (cpaKindResumeC S).size ≤ 21000 := by
    have hm := mapComp_size_le tlAuthPrim tlAuthPrim_sizeLe cpaResumeHC
    unfold cpaKindResumeC; simp only [Comp.size, Expr.size, Expr.v0, Expr.v1, compRename_size]; omega
  have hFin : (shadowFstC (sh := shA) (cpaKindFinishC S F)).size ≤
      5104 + 80 * bits F.K_on + 50 * bits (min F.K_on S.N_dh) + 60 * bits (4 * min F.K_on S.N_dh) := by
    rw [shadowFstC_size, cpaKindFinishC_eq]; omega
  have hShB : ∀ {a : Ty pqAtomicSig}
      {m : Comp pqAtomicOps pqAuthPrimIface [a, cpaSRT, (authCodec S).Q] (.prod (authCodec S).R cpaSRT)}
      {k : ℕ}, m.size ≤ k → (shadowArmC (sh := shA) m).size ≤ k + 14 :=
    fun h => by rw [shadowArmC_size]; omega
  have hRoA := hShB hRoA0
  have hRoRA := hShB hRoRA0
  have hB1 := hShB hB1_0
  have hB2 := hShB hB2_0
  have hB3 := hShB hB3_0
  have hB4 := hShB hB4_0
  have hB12 := hShB hB12_0
  have hRcvT := cpaRecvArmC_size_le S F true (Γ := [(authCodec S).Q])
  have hRcvF := cpaRecvArmC_size_le S F false (Γ := [(authCodec S).Q])
  have hqE : (Expr.var (.succ .zero) :
      Expr pqAtomicOps [cpaSHT, (authCodec S).Q] _).size = 1 := rfl
  have hChP : (shadowArmC (sh := shA) (Comp.ret (.pair aNoneAtomicE .v1) :
      Comp pqAtomicOps pqAuthPrimIface [.unit, cpaSRT, (authCodec S).Q]
        (.prod (authCodec S).R cpaSRT))).size ≤ 49 := by
    rw [shadowArmC_size]
    simp only [aNoneAtomicE, Comp.size, Expr.size, Expr.v1]; omega
  have hPost : (cpaKindHandlePostC S F).size ≤
      551000 + 1300 * bits F.K_on + 400 * bits F.K_ro + 20 * bits (avlHeightCap F.K_cap) := by
    unfold cpaKindHandlePostC; dsimp only
    refine le_trans (dispatchAuthQ_size_le _ _ _ _ _ _ _ _ _ _ _ _ _) ?_
    exact le_trans (Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (Nat.le_of_eq hqE) hB1) hB2) hB3) hB4)
      (cpaSendPostArm_size_le S F true)) (cpaSendPostArm_size_le S F false))
      hRcvT) hRcvF) hRoA) hRoRA) hChP) hB12) 21) (by omega)
  have hPre : (cpaKindHandlePreC S F).size ≤
      551000 + 1300 * bits F.K_on + 400 * bits F.K_ro + 20 * bits (avlHeightCap F.K_cap) := by
    have hw : ∀ {a : Ty pqAtomicSig} {m : Comp pqAtomicOps pqAuthPrimIface
        [a, cpaSHT, (authCodec S).Q] (.prod (authCodec S).R cpaSHT)} {k : ℕ},
        m.size ≤ k →
        (Comp.bind m (.ret (.inl .v0)) :
          Comp pqAtomicOps pqAuthPrimIface [a, cpaSHT, (authCodec S).Q]
            (.sum (.prod (authCodec S).R cpaSHT)
              (.prod (.prod (PB authMaxAdLen) (.prod (PB authMaxMsgLen) (PB authMaxMsgLen)))
                (.prod (embedTy cpaPayloadTy) cpaSHT)))).size ≤ k + 4 :=
      fun h => by rw [cpaWrapInl_size S]; exact Nat.add_le_add_right h 4
    unfold cpaKindHandlePreC; dsimp only
    refine le_trans (dispatchAuthQ_size_le _ _ _ _ _ _ _ _ _ _ _ _ _) ?_
    exact le_trans (Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (Nat.le_of_eq hqE) (hw hB1)) (hw hB2)) (hw hB3)) (hw hB4))
      (cpaSendPreArm_size_le S F true)) (cpaSendPreArm_size_le S F false))
      (hw hRcvT)) (hw hRcvF)) (hw hRoA)) (hw hRoRA)) (hw hChP)) (hw hB12)) 21) (by omega)
  have hB : reductionSizeBudget = 2 ^ 24 := rfl
  unfold aeadCpa1KeyKindProgH TwoStageCostedReduction.size
  dsimp only [F] at *; rw [hB]; omega

end CpaBounds

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostCpaH
