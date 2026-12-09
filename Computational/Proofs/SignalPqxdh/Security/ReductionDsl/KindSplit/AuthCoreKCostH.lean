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
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKBranchCostHmH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfHoistCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBaseClampedFixed
import Computational.Proofs.SignalPqxdh.AtomicLift
import Computational.Proofs.ReductionDsl.KindedCost
import Computational.Proofs.ReductionDsl.KindedDispatch
import Computational.Proofs.ReductionDsl.Size
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfHmacProofs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapHCost

/-!
# Per-Reduction `pqAtomicOps` PRF Bounds and Fuel Fold Lemmas (`H` Hoisted Programs)

Delegates all budget-fuel, init, finish, base-arm, RO-arm, and shared size bounds to
`AuthCoreKCost`, retaining only the shadow-wrapped hoisted send/recv/post proofs for
`prfCk1KeyKindProgH`, `prfMsgKeys1KeyKindProgH`, and `prfHmac1KeyKindProgH`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostH

open _root_.ReductionDsl (Ty Comp Expr pqAtomicSig pqAtomicOps PB bits reductionSizeBudget)
open _root_.SignalPqxdh (Setup QueryBudget AuthQuery)
open _root_.SignalPqxdh.Costed (authCodec pqAuthPrimIface pqPrfMkIface pqPrfHmacIface)
open _root_.SignalPqxdh.Security
  (stepCostBudget authQueryKind authPrimIfacePrimQueryWeight authChalIfacePrimQueryWeight
   samplerZeroQueryWeight)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift
  (embedTy tlAuthPrim tlPrfMk tlPrfHmac aiAuthPrim aiPrfMk aiPrfHmac sampR64W r64W)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (prfCkStTy prfMkStTy)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac (hmStTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK
  (AuthKindFuels roBothAvlTy aNoneAtomicE fixedRoCacheE fixedRootRoCacheE
   syncFixedShadowRespC syncRoBothC authSendQAtomicTy authRecvQAtomicTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (prfCkKindInitC prfCkKindHandleC prfCkKindFinishC prfCk1KeyKindProgH
   ckRebuildE ckBaseArmC liftAuthPrim1
   prfMkKindInitC prfMkKindHandleC prfMkKindFinishC prfMsgKeys1KeyKindProgH
   mkRebuildE mkBaseArmC liftPrfMk1 mkPostRunC
   prfHmacKindInitC prfHmacKindHandleC prfHmacKindFinishC prfHmac1KeyKindProgH
   hmRebuildE hmBaseArmC liftPrfHmac1 hmPostRunC
   authCkSendKB authCkRecvKB authMkSendPreKB authMkRecvPreKB hmSendKC hmRecvKC shA)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH
  (shadowArmC shadowFstC shadowInitC shadowBindC shadowBind2C
   shadowArmC_cost shadowArmC_size shadowArmC_queries shadowFstC_size shadowInitC_size
   shadowBindC_cost shadowBindC_size shadowBindC_queries
   shadowBind2C_cost shadowBind2C_size shadowBind2C_queries)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKBranchCostPrfH
  (authCkSendKB_cost_le authCkSendKB_r64_le authCkSendKB_queries_prim_le
   authCkSendKB_size_le authCkSendKB_litSize_le
   authCkRecvKB_cost_le authCkRecvKB_r64_le authCkRecvKB_queries_prim_le
   authCkRecvKB_size_le authCkRecvKB_litSize_le
   authMkSendPreKB_cost_le authMkSendPreKB_r64_le authMkSendPreKB_queries_prim_le
   authMkSendPreKB_size_le authMkSendPreKB_litSize_le
   authMkRecvPreKB_cost_le authMkRecvPreKB_r64_le authMkRecvPreKB_queries_prim_le
   authMkRecvPreKB_size_tight_le authMkRecvPreKB_litSize_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKBranchCostHmH
  (hmSendKC_cost_le hmSendKC_r64_le hmSendKC_queries_prim_le
   hmSendKC_size_le hmSendKC_litSize_le
   hmRecvKC_cost_le hmRecvKC_r64_le hmRecvKC_queries_prim_le
   hmRecvKC_size_le hmRecvKC_litSize_le)

/-! ## `AuthKindFuels.ofBudget` Cap and Fuel Bounds (delegated) -/

section BudgetFuels

theorem ofBudget_K_cap_le (S : Setup) (b : QueryBudget) :
    (AuthKindFuels.ofBudget S b).K_cap ≤ 3 * b.q_total + 1 :=
  AuthCoreKCost.ofBudget_K_cap_le S b

theorem ofBudget_bits_K_cap_le_bits (S : Setup) (b : QueryBudget) :
    bits (AuthKindFuels.ofBudget S b).K_cap ≤ bits b.q_total + 2 :=
  AuthCoreKCost.ofBudget_bits_K_cap_le_bits S b

theorem ofBudget_bits_K_cap_le (S : Setup) (b : QueryBudget) :
    bits (AuthKindFuels.ofBudget S b).K_cap ≤ b.q_total + 3 :=
  AuthCoreKCost.ofBudget_bits_K_cap_le S b

theorem ofBudget_K_on_le (S : Setup) (b : QueryBudget) :
    (AuthKindFuels.ofBudget S b).K_on ≤ b.q_total :=
  AuthCoreKCost.ofBudget_K_on_le S b

theorem ofBudget_K_on1_le (S : Setup) (b : QueryBudget) :
    (AuthKindFuels.ofBudget S b).K_on1 ≤ b.q_total :=
  AuthCoreKCost.ofBudget_K_on1_le S b

theorem ofBudget_M_dh_le_M_on (S : Setup) (b : QueryBudget) :
    (AuthKindFuels.ofBudget S b).M_dh ≤ (AuthKindFuels.ofBudget S b).M_on :=
  AuthCoreKCost.ofBudget_M_dh_le_M_on S b

theorem ofBudget_M_sess_le_M_on (S : Setup) (b : QueryBudget) :
    (AuthKindFuels.ofBudget S b).M_sess ≤ (AuthKindFuels.ofBudget S b).M_on :=
  AuthCoreKCost.ofBudget_M_sess_le_M_on S b

theorem min_K_on_N_dh_le_K_on (S : Setup) (F : AuthKindFuels) :
    min F.K_on S.N_dh ≤ F.K_on :=
  AuthCoreKCost.min_K_on_N_dh_le_K_on S F

end BudgetFuels

/-! ## Definitional Equalities for Shared Plain/Hoisted Arm Builders -/

private theorem liftAuthPrim1_eq : @liftAuthPrim1 = @AuthCoreKArms.liftAuthPrim1 := rfl
private theorem liftPrfMk1_eq : @liftPrfMk1 = @AuthCoreKArms.liftPrfMk1 := rfl
private theorem liftPrfHmac1_eq : @liftPrfHmac1 = @AuthCoreKArms.liftPrfHmac1 := rfl
private theorem ckRebuildE_eq : @ckRebuildE = @AuthCoreKArms.ckRebuildE := rfl
private theorem ckBaseArmC_eq : @ckBaseArmC = @AuthCoreKArms.ckBaseArmC := rfl
private theorem prfCkKindInitC_eq : @prfCkKindInitC = @AuthCoreKArms.prfCkKindInitC := rfl
private theorem prfCkKindFinishC_eq : @prfCkKindFinishC = @AuthCoreKArms.prfCkKindFinishC := rfl
private theorem mkRebuildE_eq : @mkRebuildE = @AuthCoreKArms.mkRebuildE := rfl
private theorem mkBaseArmC_eq : @mkBaseArmC = @AuthCoreKArms.mkBaseArmC := rfl
private theorem prfMkKindInitC_eq : @prfMkKindInitC = @AuthCoreKArms.prfMkKindInitC := rfl
private theorem prfMkKindFinishC_eq : @prfMkKindFinishC = @AuthCoreKArms.prfMkKindFinishC := rfl
private theorem hmRebuildE_eq : @hmRebuildE = @AuthCoreKArms.hmRebuildE := rfl
private theorem hmBaseArmC_eq : @hmBaseArmC = @AuthCoreKArms.hmBaseArmC := rfl
private theorem prfHmacKindInitC_eq : @prfHmacKindInitC = @AuthCoreKArms.prfHmacKindInitC := rfl
private theorem prfHmacKindFinishC_eq : @prfHmacKindFinishC = @AuthCoreKArms.prfHmacKindFinishC := rfl

private theorem shArm_cost_le' {ι : Type} {T : _root_.OracleSpec ι}
    {I : _root_.ReductionDsl.Iface pqAtomicSig T} {a σR r : Ty pqAtomicSig}
    {Γ : List (Ty pqAtomicSig)} {m : Comp pqAtomicOps I (a :: σR :: Γ) (.prod r σR)}
    {B : ℕ} (hm : m.cost ≤ B) :
    (shadowArmC (sh := shA) m).cost ≤ B + 14 := by
  rw [shadowArmC_cost]; omega

private theorem shArm_queries_le' {ι : Type} {T : _root_.OracleSpec ι}
    {I : _root_.ReductionDsl.Iface pqAtomicSig T} {a σR r : Ty pqAtomicSig}
    {Γ : List (Ty pqAtomicSig)} {m : Comp pqAtomicOps I (a :: σR :: Γ) (.prod r σR)}
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    {Q : ℕ} (hm : m.queries w ws ≤ Q) :
    (shadowArmC (sh := shA) m).queries w ws ≤ Q := by
  rw [shadowArmC_queries]; exact hm

private theorem shArm_size_le' {ι : Type} {T : _root_.OracleSpec ι}
    {I : _root_.ReductionDsl.Iface pqAtomicSig T} {a σR r : Ty pqAtomicSig}
    {Γ : List (Ty pqAtomicSig)} {m : Comp pqAtomicOps I (a :: σR :: Γ) (.prod r σR)}
    {k : ℕ} (hm : m.size ≤ k) :
    (shadowArmC (sh := shA) m).size ≤ k + 14 := by
  rw [shadowArmC_size]; omega

/-! ## `prfCk1KeyKindProgH` and `prfMsgKeys1KeyKindProgH` Bounds -/

section PrfCkMkBounds

open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf
  (cost_letC v bindV letV liftPrimComp queries_letC)

theorem prfCkKindInitC_cost_le (S : Setup) (b : QueryBudget) :
    (prfCkKindInitC S b).cost ≤ 1000 + 2 * Nat.log 2 S.N_sess_tot :=
  AuthCoreKCost.prfCkKindInitC_cost_le S b

local notation "ckSRT" => (Ty.prod (embedTy prfCkStTy) roBothAvlTy : Ty pqAtomicSig)
local notation "ckSHT" => (Ty.prod (Ty.prod (embedTy prfCkStTy) roBothAvlTy) shA : Ty pqAtomicSig)

theorem prfCkKindHandleC_costAt_kind1_le (S : Setup) (F : AuthKindFuels)
    (s : (Ty.prod (Ty.prod (embedTy prfCkStTy) roBothAvlTy) shA).denote) (q : AuthQuery S)
    (hk : authQueryKind q = 1) :
    (prfCkKindHandleC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      4420 * bits F.K_cap + 1664 := by
  unfold prfCkKindHandleC
  dsimp only
  rw [ckRebuildE_eq]
  exact le_trans (AuthCoreKCostBase.dispatchAuthQ_v1_costAt_kind1_le
    _ _ _ _ _ _ _ _ _ _ _ _ s q .nil (B₁ := 4420 * bits F.K_cap + 1630 + 14) hk
    (shArm_cost_le' (AuthCoreKCost.ckRoArm_cost_tight S F))
    (shArm_cost_le' (AuthCoreKCost.ckRoRootArm_cost_tight S F)))
    (by omega)

local notation "ckSendI0" => (Ty.prod (Ty.prod prfCkStTy
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sendQTy)
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy :
  Ty _root_.SignalPqxdh.LegacyCosted.pqSig)
local notation "ckRecvI0" => (Ty.prod (Ty.prod prfCkStTy
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvQTy)
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy :
  Ty _root_.SignalPqxdh.LegacyCosted.pqSig)

private abbrev ckSendInner (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface
      [ckSendI0]
      (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.RSF
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy) :=
  letV (.fst (.fst (.var .zero))) fun s =>
  letV (.snd (.fst (.var (.succ .zero)))) fun x =>
  letV (.snd (.var (.succ (.succ .zero)))) fun sh =>
  letV (.fst (.snd (v s))) fun idx =>
  letV (.fst (.snd (.snd (v s)))) fun chalP =>
  letV (.snd (.snd (.snd (v s)))) fun fhst =>
  authCkSendKB S F.K_on F.K_ro opk idx chalP fhst x sh

private abbrev ckRecvInner (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface
      [ckRecvI0]
      (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.RSF
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy) :=
  letV (.fst (.fst (.var .zero))) fun s =>
  letV (.snd (.fst (.var (.succ .zero)))) fun x =>
  letV (.snd (.var (.succ (.succ .zero)))) fun sh =>
  letV (.fst (.snd (v s))) fun idx =>
  letV (.fst (.snd (.snd (v s)))) fun chalP =>
  letV (.snd (.snd (.snd (v s)))) fun fhst =>
  bindV (authCkRecvKB S F.K_on F.K_ro opk idx chalP fhst x sh) fun r =>
  .ret (.pair (v r) (v sh))

private abbrev ckSendArmH (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp pqAtomicOps pqAuthPrimIface [authSendQAtomicTy, ckSHT, (authCodec S).Q]
      (.prod (authCodec S).R ckSHT) :=
  shadowBind2C (t := embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.RSF)
    (liftAuthPrim1 (ckSendInner S F opk) (.pair (.pair (.fst .v1) .v0) .v2))
    (syncFixedShadowRespC F.K_cap .v0 (.snd .v2))
    (.ret (.pair (.fst .v0) (ckRebuildE (.fst .v2) (.snd .v0))))

private abbrev ckRecvArmH (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp pqAtomicOps pqAuthPrimIface [authRecvQAtomicTy, ckSHT, (authCodec S).Q]
      (.prod (authCodec S).R ckSHT) :=
  shadowBind2C (t := embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.RSF)
    (liftAuthPrim1 (ckRecvInner S F opk) (.pair (.pair (.fst .v1) .v0) .v2))
    (syncFixedShadowRespC F.K_cap .v0 (.snd .v2))
    (.ret (.pair (.fst .v0) (ckRebuildE (.fst .v2) (.snd .v0))))

private theorem ckSendArmH_cost_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (ckSendArmH S F opk).cost ≤
      125000 + 20300 * F.K_on + 42000 * min F.K_on S.N_dh + 797 * F.K_ro +
        (8500 * bits F.K_cap + 2140) := by
  unfold ckSendArmH
  rw [shadowBind2C_cost, liftAuthPrim1_eq]
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (AuthCoreKCost.liftAuthPrim1_cost_le _ _
      (B := 83025 + 13469 * F.K_on + 16000 * min F.K_on S.N_dh + 531 * F.K_ro)
      (R := 2)
      (M := 124618 + 20204 * F.K_on + 42000 * min F.K_on S.N_dh + 797 * F.K_ro)
      ?_ ?_ (by omega)) _) _) _) ?_
  · dsimp only [ckSendInner, letV]
    refine le_trans (AuthCoreKCost.letC_cost_step _ _ (AuthCoreKCost.letC_cost_step _ _
      (AuthCoreKCost.letC_cost_step _ _ (AuthCoreKCost.letC_cost_step _ _
        (AuthCoreKCost.letC_cost_step _ _ (AuthCoreKCost.letC_cost_step _ _
          (authCkSendKB_cost_le S F.K_on F.K_ro opk _ _ _ _ _))))))) ?_
    simp only [v, Expr.cost]; omega
  · simp only [ckSendInner, letV, queries_letC]
    exact authCkSendKB_r64_le S F.K_on F.K_ro opk _ _ _ _ _
  · refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left
      (AuthCoreKCostBase.syncFixedShadowRespC_cost_le (I := pqAuthPrimIface) F.K_cap _ _) _) _) _) ?_
    simp only [Comp.cost, ckRebuildE, Expr.cost, Expr.v0, Expr.v1, Expr.v2]
    omega

private theorem ckRecvArmH_cost_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (ckRecvArmH S F opk).cost ≤
      125000 + 20300 * F.K_on + 42000 * min F.K_on S.N_dh + 797 * F.K_ro +
        (8500 * bits F.K_cap + 2140) := by
  unfold ckRecvArmH
  rw [shadowBind2C_cost, liftAuthPrim1_eq]
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (AuthCoreKCost.liftAuthPrim1_cost_le _ _
      (B := 67425 + 13469 * F.K_on + 28000 * min F.K_on S.N_dh + 531 * F.K_ro)
      (R := 2)
      (M := 124618 + 20204 * F.K_on + 42000 * min F.K_on S.N_dh + 797 * F.K_ro)
      ?_ ?_ (by omega)) _) _) _) ?_
  · dsimp only [ckRecvInner, letV, bindV]
    refine le_trans (AuthCoreKCost.letC_cost_step _ _ (AuthCoreKCost.letC_cost_step _ _
      (AuthCoreKCost.letC_cost_step _ _ (AuthCoreKCost.letC_cost_step _ _
        (AuthCoreKCost.letC_cost_step _ _ (AuthCoreKCost.letC_cost_step _ _
          (B := 67385 + 13469 * F.K_on + 28000 * min F.K_on S.N_dh + 531 * F.K_ro) ?_)))))) ?_
    · simp only [Comp.cost]
      refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
        (authCkRecvKB_cost_le S F.K_on F.K_ro opk _ _ _ _ _) _) _) ?_
      simp only [v, Expr.cost]; omega
    · simp only [v, Expr.cost]; omega
  · simp only [ckRecvInner, letV, bindV, v, queries_letC, Comp.queries, Nat.add_zero]
    exact authCkRecvKB_r64_le S F.K_on F.K_ro opk _ _ _ _ _
  · refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left
      (AuthCoreKCostBase.syncFixedShadowRespC_cost_le (I := pqAuthPrimIface) F.K_cap _ _) _) _) _) ?_
    simp only [Comp.cost, ckRebuildE, Expr.cost, Expr.v0, Expr.v1, Expr.v2]
    omega

private theorem prfCkKindHandleC_cost_le_aux (S : Setup) (F : AuthKindFuels) :
    (prfCkKindHandleC S F).cost ≤
      125000 + 20300 * F.K_on + 42000 * min F.K_on S.N_dh + 797 * F.K_ro +
        (8500 * bits F.K_cap + 2162) := by
  unfold prfCkKindHandleC
  dsimp only
  rw [ckBaseArmC_eq, ckRebuildE_eq]
  refine le_trans (AuthCoreKCostBase.dispatchAuthQ_cost_le
    _ _ _ _ _ _ _ _ _ _ _ _ _
    (B := 125000 + 20300 * F.K_on + 42000 * min F.K_on S.N_dh + 797 * F.K_ro +
      (8500 * bits F.K_cap + 2140))
    ?_ ?_ ?_ ?_
    (by rw [← ckRebuildE_eq]; exact ckSendArmH_cost_le S F true)
    (by rw [← ckRebuildE_eq]; exact ckSendArmH_cost_le S F false)
    (by rw [← ckRebuildE_eq]; exact ckRecvArmH_cost_le S F true)
    (by rw [← ckRebuildE_eq]; exact ckRecvArmH_cost_le S F false)
    ?_ ?_ ?_ ?_) ?_
  · exact le_trans (shArm_cost_le' (AuthCoreKCost.ckBaseArmC_cost_le S F _
      (le_trans (AuthCoreKCostBaseClampedFixed.initPrin1KeyFixedKB_cost_le F _ _) (by omega))
      (by rw [AuthCoreKCostBaseClampedFixed.initPrin1KeyFixedKB_r64_le]; omega))) (by omega)
  · exact le_trans (shArm_cost_le' (AuthCoreKCost.ckBaseArmC_cost_le S F _
      (le_trans (AuthCoreKCostBaseClampedFixed.corruptFixedKB_cost_le F _ _) (by omega))
      (by rw [AuthCoreKCostBaseClampedFixed.corruptFixedKB_r64_le]; omega))) (by omega)
  · exact le_trans (shArm_cost_le' (AuthCoreKCost.ckBaseArmC_cost_le S F _
      (le_trans (AuthCoreKCostBaseClampedFixed.genSpkFixedKB_cost_le F _ _) (by omega))
      (le_trans (AuthCoreKCostBaseClampedFixed.genSpkFixedKB_r64_le F _ _) (by decide)))) (by omega)
  · exact le_trans (shArm_cost_le' (AuthCoreKCost.ckBaseArmC_cost_le S F _
      (le_trans (AuthCoreKCostBaseClampedFixed.genOpkFixedKB_cost_le F _ _) (by omega))
      (by rw [AuthCoreKCostBaseClampedFixed.genOpkFixedKB_r64_le]; omega))) (by omega)
  · exact le_trans (shArm_cost_le' (AuthCoreKCost.ckRoArm_cost_tight S F)) (by omega)
  · exact le_trans (shArm_cost_le' (AuthCoreKCost.ckRoRootArm_cost_tight S F)) (by omega)
  · exact le_trans (shArm_cost_le' (B := 40)
      (by simp only [Comp.cost, aNoneAtomicE, Expr.cost, Expr.v1]; omega)) (by omega)
  · exact le_trans (shArm_cost_le' (AuthCoreKCost.ckBaseArmC_cost_le S F _
      (le_trans (AuthCoreKCostBaseClampedFixed.registerFixedKB_cost_le _ _) (by omega))
      (by rw [AuthCoreKCostBaseClampedFixed.registerFixedKB_r64_le]; omega))) (by omega)
  · simp only [Expr.cost]; omega

theorem prfCkKindHandleC_costAt_kind0_le (S : Setup) (F : AuthKindFuels)
    (s : (Ty.prod (Ty.prod (embedTy prfCkStTy) roBothAvlTy) shA).denote) (q : AuthQuery S)
    (_hk : authQueryKind q = 0) :
    (prfCkKindHandleC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      125000 + 20300 * F.K_on + 42000 * min F.K_on S.N_dh + 797 * F.K_ro +
        (8500 * bits F.K_cap + 2162) :=
  (Comp.costAt_le_cost _ _).trans (prfCkKindHandleC_cost_le_aux S F)

theorem prfCkKindHandleC_cost_le (S : Setup) (F : AuthKindFuels) :
    (prfCkKindHandleC S F).cost ≤
      125000 + 20300 * F.K_on + 42000 * min F.K_on S.N_dh + 797 * F.K_ro +
        (8500 * bits F.K_cap + 2162) :=
  prfCkKindHandleC_cost_le_aux S F

theorem prfCkKindFinishC_cost_le (S : Setup) (F : AuthKindFuels) :
    (prfCkKindFinishC S F).cost ≤
      200 + 620 * min F.K_on S.N_dh + 1632 * (min F.K_on S.N_dh) ^ 2 +
        150 * F.K_on + 14267 * F.K_on ^ 2 :=
  AuthCoreKCost.prfCkKindFinishC_cost_le S F

theorem prfCkKindInitC_queries_prim_le (S : Setup) (b : QueryBudget) :
    (prfCkKindInitC S b).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight = 0 :=
  AuthCoreKCost.prfCkKindInitC_queries_prim_le S b

theorem prfCkKindHandleC_queries_prim_le (S : Setup) (F : AuthKindFuels) :
    (prfCkKindHandleC S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      40 + 30 * S.N_dh := by
  have hmin : min F.K_on S.N_dh ≤ S.N_dh := Nat.min_le_right _ _
  have hSend : ∀ opk : Bool,
      (ckSendArmH S F opk).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
        40 + 30 * S.N_dh := fun opk => by
    unfold ckSendArmH
    rw [shadowBind2C_queries, liftAuthPrim1_eq]
    simp only [Comp.queries, Nat.add_zero]
    rw [AuthCoreKCostBase.syncFixedShadowRespC_queries_zero, Nat.add_zero]
    refine le_trans (AuthCoreKCost.liftAuthPrim1_queries_le _ _ (Q := 32 + 26 * min F.K_on S.N_dh) ?_) (by omega)
    simp only [ckSendInner, letV, queries_letC]
    exact authCkSendKB_queries_prim_le S F.K_on F.K_ro opk _ _ _ _ _
  have hRecv : ∀ opk : Bool,
      (ckRecvArmH S F opk).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
        40 + 30 * S.N_dh := fun opk => by
    unfold ckRecvArmH
    rw [shadowBind2C_queries, liftAuthPrim1_eq]
    simp only [Comp.queries, Nat.add_zero]
    rw [AuthCoreKCostBase.syncFixedShadowRespC_queries_zero, Nat.add_zero]
    refine le_trans (AuthCoreKCost.liftAuthPrim1_queries_le _ _ (Q := 20 + 26 * min F.K_on S.N_dh) ?_) (by omega)
    simp only [ckRecvInner, letV, bindV, queries_letC, Comp.queries, Nat.add_zero]
    exact authCkRecvKB_queries_prim_le S F.K_on F.K_ro opk _ _ _ _ _
  unfold prfCkKindHandleC
  dsimp only
  rw [ckBaseArmC_eq]
  refine AuthCoreKCostBase.dispatchAuthQ_queries_le
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ?_ ?_ ?_ ?_ (hSend true) (hSend false) (hRecv true) (hRecv false) ?_ ?_ ?_ ?_
  · exact shArm_queries_le' _ _ (le_trans (AuthCoreKCost.ckBaseArmC_queries_le S _ (AuthCoreKCostBaseClampedFixed.initPrin1KeyFixedKB_queries_prim_le F _ _)) (by omega))
  · exact shArm_queries_le' _ _ (le_trans (AuthCoreKCost.ckBaseArmC_queries_le S _ (by rw [AuthCoreKCostBaseClampedFixed.corruptFixedKB_queries_prim_le])) (by omega))
  · exact shArm_queries_le' _ _ (le_trans (AuthCoreKCost.ckBaseArmC_queries_le S _ (AuthCoreKCostBaseClampedFixed.genSpkFixedKB_queries_prim_le F _ _)) (by omega))
  · exact shArm_queries_le' _ _ (le_trans (AuthCoreKCost.ckBaseArmC_queries_le S _ (AuthCoreKCostBaseClampedFixed.genOpkFixedKB_queries_prim_le F _ _)) (by omega))
  · refine shArm_queries_le' _ _ ?_
    simp only [Comp.queries]
    exact le_trans (Nat.add_le_add_right
      (le_of_eq (AuthCoreKCostBase.roFixedShadowArmC_queries_zero aiAuthPrim authPrimIfacePrimQueryWeight F.K_cap _ _)) 0)
      (by omega)
  · refine shArm_queries_le' _ _ ?_
    simp only [Comp.queries]
    exact le_trans (Nat.add_le_add_right
      (le_of_eq (AuthCoreKCostBase.roRootFixedShadowArmC_queries_zero aiAuthPrim authPrimIfacePrimQueryWeight F.K_cap _ _)) 0)
      (by omega)
  · refine shArm_queries_le' _ _ ?_
    simp only [Comp.queries]; omega
  · exact shArm_queries_le' _ _ (le_trans (AuthCoreKCost.ckBaseArmC_queries_le S _ (AuthCoreKCostBaseClampedFixed.registerFixedKB_queries_prim_le _ _)) (by omega))

theorem prfCkKindFinishC_queries_prim_le (S : Setup) (F : AuthKindFuels) :
    (prfCkKindFinishC S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      20 + 20 * S.N_dh :=
  AuthCoreKCost.prfCkKindFinishC_queries_prim_le S F

section CkSizeHelpers

open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (compLitSize exprLitSize)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (RSF authHybridStateFixedTy)

private theorem ckSendArmH_size_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (ckSendArmH S F opk).size ≤
      209500 + 640 * bits F.K_on + 100 * bits F.K_ro + 4 * bits (avlHeightCap F.K_cap) := by
  let Δ := [authHybridStateFixedTy, .prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32), .nat,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sendQTy, prfCkStTy, ckSendI0]
  have hz := authCkSendKB_size_le S F.K_on F.K_ro opk
      (.zero : _root_.ReductionDsl.Var [.nat, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sendQTy, prfCkStTy, ckSendI0] _)
      (.zero : _root_.ReductionDsl.Var [.prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32), .nat, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sendQTy, prfCkStTy, ckSendI0] _)
      (.zero : _root_.ReductionDsl.Var Δ _)
      (.zero : _root_.ReductionDsl.Var [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sendQTy, prfCkStTy, ckSendI0] _)
      (.zero : _root_.ReductionDsl.Var [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sendQTy, prfCkStTy, ckSendI0] _)
      (Δ := Δ)
  have hzl := authCkSendKB_litSize_le S F.K_on F.K_ro opk
      (.zero : _root_.ReductionDsl.Var [.nat, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sendQTy, prfCkStTy, ckSendI0] _)
      (.zero : _root_.ReductionDsl.Var [.prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32), .nat, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sendQTy, prfCkStTy, ckSendI0] _)
      (.zero : _root_.ReductionDsl.Var Δ _)
      (.zero : _root_.ReductionDsl.Var [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sendQTy, prfCkStTy, ckSendI0] _)
      (.zero : _root_.ReductionDsl.Var [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sendQTy, prfCkStTy, ckSendI0] _)
      (Δ := Δ)
  have hs := AuthCoreKCostBase.syncFixedShadowRespC_size_le (I := pqAuthPrimIface) F.K_cap
    (.v0 : Expr pqAtomicOps [embedTy RSF, authSendQAtomicTy, ckSRT, (authCodec S).Q] _) (.snd .v2)
  unfold ckSendArmH
  rw [shadowBind2C_size, liftAuthPrim1_eq]
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (AuthCoreKCost.liftAuthPrim1_size_le _ _ (S0 := 12100 + 64 * bits F.K_on + 10 * bits F.K_ro) (L0 := 4000)
      ?_ ?_) _) _) _) ?_
  · simp only [ckSendInner, letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      v, Comp.size, Expr.size] at hz ⊢; omega
  · simp only [ckSendInner, letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      v, compLitSize, exprLitSize] at hzl ⊢; omega
  · simp only [ckRebuildE, Comp.size, Expr.size, Expr.v0, Expr.v1, Expr.v2] at hs ⊢; omega

private theorem ckRecvArmH_size_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (ckRecvArmH S F opk).size ≤
      209500 + 640 * bits F.K_on + 100 * bits F.K_ro + 4 * bits (avlHeightCap F.K_cap) := by
  let Δ := [authHybridStateFixedTy, .prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32), .nat,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvQTy, prfCkStTy, ckRecvI0]
  have hz := authCkRecvKB_size_le S F.K_on F.K_ro opk
      (.zero : _root_.ReductionDsl.Var [.nat, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvQTy, prfCkStTy, ckRecvI0] _)
      (.zero : _root_.ReductionDsl.Var [.prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32), .nat, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvQTy, prfCkStTy, ckRecvI0] _)
      (.zero : _root_.ReductionDsl.Var Δ _)
      (.zero : _root_.ReductionDsl.Var [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvQTy, prfCkStTy, ckRecvI0] _)
      (.zero : _root_.ReductionDsl.Var [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvQTy, prfCkStTy, ckRecvI0] _)
      (Δ := Δ)
  have hzl := authCkRecvKB_litSize_le S F.K_on F.K_ro opk
      (.zero : _root_.ReductionDsl.Var [.nat, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvQTy, prfCkStTy, ckRecvI0] _)
      (.zero : _root_.ReductionDsl.Var [.prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32), .nat, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvQTy, prfCkStTy, ckRecvI0] _)
      (.zero : _root_.ReductionDsl.Var Δ _)
      (.zero : _root_.ReductionDsl.Var [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvQTy, prfCkStTy, ckRecvI0] _)
      (.zero : _root_.ReductionDsl.Var [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvQTy, prfCkStTy, ckRecvI0] _)
      (Δ := Δ)
  have hs := AuthCoreKCostBase.syncFixedShadowRespC_size_le (I := pqAuthPrimIface) F.K_cap
    (.v0 : Expr pqAtomicOps [embedTy RSF, authRecvQAtomicTy, ckSRT, (authCodec S).Q] _) (.snd .v2)
  unfold ckRecvArmH
  rw [shadowBind2C_size, liftAuthPrim1_eq]
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (AuthCoreKCost.liftAuthPrim1_size_le _ _ (S0 := 20100 + 64 * bits F.K_on + 10 * bits F.K_ro) (L0 := 4000)
      ?_ ?_) _) _) _) ?_
  · simp only [ckRecvInner, letV, bindV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      v, Comp.size, Expr.size] at hz ⊢; omega
  · simp only [ckRecvInner, letV, bindV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      v, compLitSize, exprLitSize] at hzl ⊢; omega
  · simp only [ckRebuildE, Comp.size, Expr.size, Expr.v0, Expr.v1, Expr.v2] at hs ⊢; omega

end CkSizeHelpers

theorem prfCk1KeyKindProgH_size_le (S : Setup) (b : QueryBudget) :
    (prfCk1KeyKindProgH S b).size ≤
      reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) := by
  rcases AuthCoreKCost.ofBudget_size_bits S b with ⟨hkon, hkro, hsess, _hrecv, hmdh, h4mdh, havl⟩
  let F := AuthKindFuels.ofBudget S b
  obtain ⟨hInit, hFin, hB1_0, hB2_0, hB3_0, hB4_0, hB12_0, hRo_0, hRoR_0⟩ :=
    AuthCoreKCost.ckShared_size_le S b F
  have hNone := shArm_size_le' (k := 25) (m := (Comp.ret (.pair aNoneAtomicE .v1) :
      Comp pqAtomicOps pqAuthPrimIface [.unit, ckSRT, (authCodec S).Q] (.prod (authCodec S).R ckSRT)))
    (by simp only [Comp.size, aNoneAtomicE, Expr.size, Expr.v1]; decide)
  have hHandle : (prfCkKindHandleC S F).size ≤
      880000 + 2660 * bits F.K_on + 400 * bits F.K_ro +
        20 * bits (_root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlHeightCap F.K_cap) := by
    unfold prfCkKindHandleC
    dsimp only
    rw [ckBaseArmC_eq, ckRebuildE_eq]
    have hST := ckSendArmH_size_le S F true; unfold ckSendArmH at hST; rw [ckRebuildE_eq] at hST
    have hSF := ckSendArmH_size_le S F false; unfold ckSendArmH at hSF; rw [ckRebuildE_eq] at hSF
    have hRT := ckRecvArmH_size_le S F true; unfold ckRecvArmH at hRT; rw [ckRebuildE_eq] at hRT
    have hRF := ckRecvArmH_size_le S F false; unfold ckRecvArmH at hRF; rw [ckRebuildE_eq] at hRF
    exact AuthCoreKCost.dispatchAuthQ_size_of_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ (b0 := 1) (by rfl)
      (shArm_size_le' hB1_0) (shArm_size_le' hB2_0) (shArm_size_le' hB3_0) (shArm_size_le' hB4_0)
      hST hSF hRT hRF
      (shArm_size_le' hRo_0) (shArm_size_le' hRoR_0) hNone (shArm_size_le' hB12_0) (by omega)
  have hB : reductionSizeBudget = 2 ^ 24 := rfl
  rw [hB]
  change (shadowInitC (sh := shA) (prfCkKindInitC S b) .nil).size + (prfCkKindHandleC S F).size +
      (shadowFstC (sh := shA) (prfCkKindFinishC S F)).size ≤
    2 ^ 24 + 2 ^ 12 * bits (stepCostBudget S b)
  rw [shadowInitC_size, shadowFstC_size, prfCkKindInitC_eq, prfCkKindFinishC_eq]
  simp only [Expr.size]
  dsimp only [F] at hFin hHandle ⊢
  omega

theorem prfMkKindInitC_cost_le (S : Setup) (b : QueryBudget) :
    (prfMkKindInitC S b).cost ≤ 1000 + 4 * Nat.log 2 S.N_sess_tot :=
  AuthCoreKCost.prfMkKindInitC_cost_le S b

local notation "mkSRT" => (Ty.prod (embedTy prfMkStTy) roBothAvlTy : Ty pqAtomicSig)
local notation "mkSHT" => (Ty.prod (Ty.prod (embedTy prfMkStTy) roBothAvlTy) shA : Ty pqAtomicSig)

theorem prfMkKindHandleC_costAt_kind1_le (S : Setup) (F : AuthKindFuels)
    (s : (Ty.prod (Ty.prod (embedTy prfMkStTy) roBothAvlTy) shA).denote) (q : AuthQuery S)
    (hk : authQueryKind q = 1) :
    (prfMkKindHandleC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      4420 * bits F.K_cap + 1664 := by
  unfold prfMkKindHandleC
  dsimp only
  rw [mkRebuildE_eq]
  exact le_trans (AuthCoreKCostBase.dispatchAuthQ_v1_costAt_kind1_le
    _ _ _ _ _ _ _ _ _ _ _ _ s q .nil (B₁ := 4420 * bits F.K_cap + 1630 + 14) hk
    (shArm_cost_le' (AuthCoreKCost.mkRoArm_cost_tight S F))
    (shArm_cost_le' (AuthCoreKCost.mkRoRootArm_cost_tight S F)))
    (by omega)

section MkCostHelpers

open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf
  (Ext PT idealShadowTy finishAuthSendMkHC_cost prfMkCoreTy prfMkStepPreTy prfMkChalContTy msgKeysTy
   authRespTy sendQTy recvQTy prfMkStepPostHC finishAuthSendMkHC finishAuthRecvMkC
   finishAuthHybridSendHC recvFinishTagRunC checkBundleProvenanceExactHC checkBundleSpkHonIdealHC
   findHonestC findHonestHC matchSentOPKC matchSentNoOPKC caseOptV caseSumV findMV anyMV
   consumeFirstMV eCaseOpt natEq aNone queryDeriveMk cost_liftPrimComp cost_queryDeriveMk cost_litB
   ahsfHybrid ahsfUpdSlots ahsfMkSlots ahsfRecvCount ahsfMkSaltCache mkcMk bits_0 bits_1
   samplePrim queryPrim)

private theorem prfMkStepPostHC_cost_le_aux (S : Setup) (K : Nat) {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (cont : _root_.ReductionDsl.Var Γ₁ prfMkChalContTy)
    (mk : _root_.ReductionDsl.Var Γ₂ msgKeysTy)
    (sh : _root_.ReductionDsl.Var Γ₃ idealShadowTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (prfMkStepPostHC S K (Δ := Δ) cont mk sh).cost ≤
      56700 + K * 4000 + min K S.N_dh * 21000 := by
  simp only [prfMkStepPostHC, finishAuthSendMkHC_cost, AuthCoreKCost.finishAuthRecvMkC_cost_tight_aux,
    bindV, letV, caseSumV, eCaseOpt, mkcMk, ahsfUpdSlots, ahsfMkSlots,
    ahsfHybrid, ahsfRecvCount, ahsfMkSaltCache, cost_letC, cost_litB,
    v, Comp.cost, Expr.cost, PNat.val_ofNat, List.length_nil]
  repeat' first
    | simp (discharger := clear *- ; omega) only [Nat.max_eq_right]
    | simp (discharger := clear *- ; omega) only [Nat.max_eq_left]
  omega

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 200000 in
private theorem prfMkStepPostHC_r64_eq (S : Setup) (K : Nat) {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (cont : _root_.ReductionDsl.Var Γ₁ prfMkChalContTy)
    (mk : _root_.ReductionDsl.Var Γ₂ msgKeysTy)
    (sh : _root_.ReductionDsl.Var Γ₃ idealShadowTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (prfMkStepPostHC S K (Δ := Δ) cont mk sh).queries
      (fun _ => 0) (sampR64W tlAuthPrim.hsmp) = 0 := by
  simp only [prfMkStepPostHC, finishAuthSendMkHC, finishAuthRecvMkC,
    finishAuthHybridSendHC, recvFinishTagRunC,
    checkBundleProvenanceExactHC, checkBundleSpkHonIdealHC, findHonestC, findHonestHC,
    matchSentOPKC, matchSentNoOPKC,
    bindV, letV, caseOptV, caseSumV, findMV, anyMV, consumeFirstMV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    _root_.ReductionDsl.Comp.letC, Comp.iteC, Comp.caseOptC, Comp.caseSumC,
    Comp.findBoundedM, Comp.anyBoundedM,
    queryPrim, samplePrim, AuthCoreKCost.sampR64W_bool, AuthCoreKCost.sampR64W_index, r64W,
    Comp.queries, Nat.max_self, Nat.add_zero, Nat.mul_zero]

private theorem mkPostRunC_cost_le (S : Setup) (K_on : ℕ) {Δ : List PT}
    (bud : _root_.ReductionDsl.Var Δ .nat)
    (core : _root_.ReductionDsl.Var Δ prfMkCoreTy)
    (pre : _root_.ReductionDsl.Var Δ prfMkStepPreTy)
    (sh : _root_.ReductionDsl.Var Δ idealShadowTy) :
    (mkPostRunC S K_on bud core pre sh).cost ≤
      56900 + 4000 * K_on + 21000 * min K_on S.N_dh := by
  unfold mkPostRunC
  have hPost := prfMkStepPostHC_cost_le_aux S K_on
    (Δ := msgKeysTy :: prfMkChalContTy :: .opt (_root_.SignalPqxdh.LegacyCosted.B 32) ::
      (.prod (.opt (_root_.SignalPqxdh.LegacyCosted.B 32)) prfMkChalContTy) :: Δ)
    (.zero : _root_.ReductionDsl.Var (prfMkChalContTy ::
      .opt (_root_.SignalPqxdh.LegacyCosted.B 32) ::
      (.prod (.opt (_root_.SignalPqxdh.LegacyCosted.B 32)) prfMkChalContTy) :: Δ) prfMkChalContTy)
    (.zero : _root_.ReductionDsl.Var (msgKeysTy :: prfMkChalContTy ::
      .opt (_root_.SignalPqxdh.LegacyCosted.B 32) ::
      (.prod (.opt (_root_.SignalPqxdh.LegacyCosted.B 32)) prfMkChalContTy) :: Δ) msgKeysTy)
    sh
  simp only [bindV, letV, caseSumV, natEq, aNone,
    cost_liftPrimComp, cost_letC, cost_queryDeriveMk,
    v, Comp.cost, Expr.cost, bits_0, bits_1]
  omega

private theorem mkPostRunC_r64_eq (S : Setup) (K_on : ℕ) {Δ : List PT}
    (bud : _root_.ReductionDsl.Var Δ .nat)
    (core : _root_.ReductionDsl.Var Δ prfMkCoreTy)
    (pre : _root_.ReductionDsl.Var Δ prfMkStepPreTy)
    (sh : _root_.ReductionDsl.Var Δ idealShadowTy) :
    (mkPostRunC S K_on bud core pre sh).queries (fun _ => 0) (sampR64W tlPrfMk.hsmp) = 0 := by
  unfold mkPostRunC
  dsimp only [caseSumV, bindV, letV]
  simp only [Comp.queries, queries_letC, queryDeriveMk, AuthCoreKCost.queries_liftPrimComp_r64,
    prfMkStepPostHC_r64_eq, Nat.add_zero, Nat.max_self]

private abbrev mkSendInner (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface
      [.prod (.prod prfMkStTy sendQTy) idealShadowTy]
      (.prod (.prod authRespTy prfMkStTy) idealShadowTy) :=
  letV (.fst (.fst (.var .zero))) fun s =>
  letV (.snd (.fst (.var (.succ .zero)))) fun x =>
  letV (.snd (.var (.succ (.succ .zero)))) fun sh =>
  letV (.fst (v s)) fun _bud =>
  letV (.snd (v s)) fun core =>
  bindV (liftPrimComp (authMkSendPreKB S F.K_on F.K_ro opk core x sh)) fun preSh =>
  letV (.fst (v preSh)) fun _pre =>
  letV (.snd (v preSh)) fun _sh1 =>
  mkPostRunC S F.K_on (.succ (.succ (.succ (.succ .zero)))) (.succ (.succ (.succ .zero)))
    (.succ .zero) .zero

private abbrev mkRecvInner (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface
      [.prod (.prod prfMkStTy recvQTy) idealShadowTy]
      (.prod (.prod authRespTy prfMkStTy) idealShadowTy) :=
  letV (.fst (.fst (.var .zero))) fun s =>
  letV (.snd (.fst (.var (.succ .zero)))) fun x =>
  letV (.snd (.var (.succ (.succ .zero)))) fun sh =>
  letV (.fst (v s)) fun _bud =>
  letV (.snd (v s)) fun core =>
  bindV (liftPrimComp (bindV (authMkRecvPreKB S F.K_on F.K_ro opk core x sh) fun r =>
      .ret (.pair (v r) (v sh)))) fun preSh =>
  letV (.fst (v preSh)) fun _pre =>
  letV (.snd (v preSh)) fun _sh1 =>
  mkPostRunC S F.K_on (.succ (.succ (.succ (.succ .zero)))) (.succ (.succ (.succ .zero)))
    (.succ .zero) .zero

private abbrev mkArmH (S : Setup) (F : AuthKindFuels) {arg : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (inner : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
      _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface
      [.prod (.prod prfMkStTy arg) idealShadowTy]
      (.prod (.prod authRespTy prfMkStTy) idealShadowTy)) :
    Comp pqAtomicOps pqPrfMkIface [embedTy arg, mkSHT, (authCodec S).Q]
      (.prod (authCodec S).R mkSHT) :=
  shadowBindC (t := embedTy (.prod authRespTy prfMkStTy))
    (liftPrfMk1 inner (.pair (.pair (.fst .v1) .v0) .v2))
    (.bind (syncRoBothC F.K_cap
        (fixedRoCacheE (.snd (.snd (.snd (.snd (.snd .v0))))))
        (fixedRootRoCacheE (.snd (.snd (.snd (.snd (.snd .v0))))))
        (.snd .v2))
      (.ret (.pair (.fst .v1) (.pair (.snd .v1) .v0))))

private theorem mkSyncPost_cost_le (S : Setup) (F : AuthKindFuels)
    {arg : Ty _root_.SignalPqxdh.LegacyCosted.pqSig} :
    ((.bind (syncRoBothC F.K_cap
        (fixedRoCacheE (.snd (.snd (.snd (.snd (.snd .v0))))))
        (fixedRootRoCacheE (.snd (.snd (.snd (.snd (.snd .v0))))))
        (.snd .v2))
      (.ret (.pair (.fst .v1) (.pair (.snd .v1) .v0)))) :
      Comp pqAtomicOps pqPrfMkIface
        [embedTy (.prod authRespTy prfMkStTy), embedTy arg, mkSRT, (authCodec S).Q]
        (.prod (authCodec S).R mkSRT)).cost ≤ 8500 * bits F.K_cap + 1940 := by
  simp only [Comp.cost]
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (AuthCoreKCost.syncRoBoth_fixed_cost_le F.K_cap _ _) _) _) ?_
  simp only [Expr.cost, Expr.v0, Expr.v1, Expr.v2]
  omega

private theorem mkArmH_cost_le (S : Setup) (F : AuthKindFuels)
    {arg : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (inner : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
      _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface
      [.prod (.prod prfMkStTy arg) idealShadowTy]
      (.prod (.prod authRespTy prfMkStTy) idealShadowTy))
    {B M : ℕ} (hc : inner.cost ≤ B)
    (hr : inner.queries (fun _ => 0) (sampR64W tlPrfMk.hsmp) ≤ 2)
    (hM : 3 * B + 78 * 2 ≤ 2 * M) :
    (mkArmH S F inner).cost ≤ M + 8500 * bits F.K_cap + 1975 := by
  unfold mkArmH
  rw [shadowBindC_cost, liftPrfMk1_eq]
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add
    (AuthCoreKCost.liftPrfMk1_cost_le _ _ hc hr hM) (mkSyncPost_cost_le S F)) 23) ?_
  simp only [Expr.cost, Expr.v0, Expr.v1, Expr.v2]
  omega

private theorem mkSendInner_cost_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (mkSendInner S F opk).cost ≤
      139800 + 13469 * F.K_on + 49000 * min F.K_on S.N_dh + 531 * F.K_ro := by
  dsimp only [mkSendInner, letV, bindV]
  refine le_trans (AuthCoreKCost.letC_cost_step _ _ (AuthCoreKCost.letC_cost_step _ _
    (AuthCoreKCost.letC_cost_step _ _ (AuthCoreKCost.letC_cost_step _ _
      (AuthCoreKCost.letC_cost_step _ _
        (B := (82800 + 9469 * F.K_on + 16000 * min F.K_on S.N_dh + 531 * F.K_ro) +
          (56900 + 4000 * F.K_on + 21000 * min F.K_on S.N_dh + 20) + 1) ?_))))) ?_
  · simp only [Comp.cost, cost_liftPrimComp]
    refine Nat.add_le_add_right (Nat.add_le_add
      (authMkSendPreKB_cost_le S F.K_on F.K_ro opk _ _ _) ?_) 1
    refine le_trans (AuthCoreKCost.letC_cost_step _ _ (AuthCoreKCost.letC_cost_step _ _
      (mkPostRunC_cost_le S F.K_on _ _ _ _))) ?_
    simp only [v, Expr.cost]; omega
  · simp only [v, Expr.cost]; omega

private theorem mkRecvInner_cost_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (mkRecvInner S F opk).cost ≤
      138800 + 13469 * F.K_on + 49000 * min F.K_on S.N_dh + 531 * F.K_ro := by
  dsimp only [mkRecvInner, letV, bindV]
  refine le_trans (AuthCoreKCost.letC_cost_step _ _ (AuthCoreKCost.letC_cost_step _ _
    (AuthCoreKCost.letC_cost_step _ _ (AuthCoreKCost.letC_cost_step _ _
      (AuthCoreKCost.letC_cost_step _ _
        (B := (67400 + 9469 * F.K_on + 28000 * min F.K_on S.N_dh + 531 * F.K_ro + 20) +
          (56900 + 4000 * F.K_on + 21000 * min F.K_on S.N_dh + 20) + 1) ?_))))) ?_
  · simp only [Comp.cost, cost_liftPrimComp]
    refine Nat.add_le_add_right (Nat.add_le_add ?_ ?_) 1
    · refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
        (authMkRecvPreKB_cost_le S F.K_on F.K_ro opk _ _ _) _) _) ?_
      simp only [v, Expr.cost]; omega
    · refine le_trans (AuthCoreKCost.letC_cost_step _ _ (AuthCoreKCost.letC_cost_step _ _
        (mkPostRunC_cost_le S F.K_on _ _ _ _))) ?_
      simp only [v, Expr.cost]; omega
  · simp only [v, Expr.cost]; omega

private theorem mkSendInner_r64_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (mkSendInner S F opk).queries (fun _ => 0) (sampR64W tlPrfMk.hsmp) ≤ 2 := by
  simp only [mkSendInner, letV, bindV, queries_letC, Comp.queries,
    AuthCoreKCost.queries_liftPrimComp_r64, mkPostRunC_r64_eq, Nat.add_zero]
  exact authMkSendPreKB_r64_le S F.K_on F.K_ro opk _ _ _

private theorem mkRecvInner_r64_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (mkRecvInner S F opk).queries (fun _ => 0) (sampR64W tlPrfMk.hsmp) ≤ 2 := by
  simp only [mkRecvInner, letV, bindV, v, queries_letC, Comp.queries,
    AuthCoreKCost.queries_liftPrimComp_r64, mkPostRunC_r64_eq, Nat.add_zero]
  exact authMkRecvPreKB_r64_le S F.K_on F.K_ro opk _ _ _

private theorem mkSendArmH_cost_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (mkArmH S F (mkSendInner S F opk)).cost ≤
      209500 + 20300 * F.K_on + 73500 * min F.K_on S.N_dh + 797 * F.K_ro +
        (8500 * bits F.K_cap + 2353) :=
  le_trans (mkArmH_cost_le S F _ (mkSendInner_cost_le S F opk) (mkSendInner_r64_le S F opk)
    (M := 209800 + 20204 * F.K_on + 73500 * min F.K_on S.N_dh + 797 * F.K_ro) (by omega))
    (by omega)

private theorem mkRecvArmH_cost_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (mkArmH S F (mkRecvInner S F opk)).cost ≤
      209500 + 20300 * F.K_on + 73500 * min F.K_on S.N_dh + 797 * F.K_ro +
        (8500 * bits F.K_cap + 2353) :=
  le_trans (mkArmH_cost_le S F _ (mkRecvInner_cost_le S F opk) (mkRecvInner_r64_le S F opk)
    (M := 209800 + 20204 * F.K_on + 73500 * min F.K_on S.N_dh + 797 * F.K_ro) (by omega))
    (by omega)

private theorem prfMkKindHandleC_cost_le_aux (S : Setup) (F : AuthKindFuels) :
    (prfMkKindHandleC S F).cost ≤
      209500 + 20300 * F.K_on + 73500 * min F.K_on S.N_dh + 797 * F.K_ro +
        (8500 * bits F.K_cap + 2375) := by
  unfold prfMkKindHandleC
  dsimp only
  rw [mkBaseArmC_eq, mkRebuildE_eq]
  refine le_trans (AuthCoreKCostBase.dispatchAuthQ_cost_le
    _ _ _ _ _ _ _ _ _ _ _ _ _
    (B := 209500 + 20300 * F.K_on + 73500 * min F.K_on S.N_dh + 797 * F.K_ro +
      (8500 * bits F.K_cap + 2353))
    ?_ ?_ ?_ ?_
    (mkSendArmH_cost_le S F true) (mkSendArmH_cost_le S F false)
    (mkRecvArmH_cost_le S F true) (mkRecvArmH_cost_le S F false)
    ?_ ?_ ?_ ?_) ?_
  · exact le_trans (shArm_cost_le' (AuthCoreKCost.mkBaseArmC_cost_le S F _
      (le_trans (AuthCoreKCostBaseClampedFixed.initPrin1KeyFixedKB_cost_le F _ _) (by omega))
      (by rw [AuthCoreKCostBaseClampedFixed.initPrin1KeyFixedKB_r64_le]; omega))) (by omega)
  · exact le_trans (shArm_cost_le' (AuthCoreKCost.mkBaseArmC_cost_le S F _
      (le_trans (AuthCoreKCostBaseClampedFixed.corruptFixedKB_cost_le F _ _) (by omega))
      (by rw [AuthCoreKCostBaseClampedFixed.corruptFixedKB_r64_le]; omega))) (by omega)
  · exact le_trans (shArm_cost_le' (AuthCoreKCost.mkBaseArmC_cost_le S F _
      (le_trans (AuthCoreKCostBaseClampedFixed.genSpkFixedKB_cost_le F _ _) (by omega))
      (le_trans (AuthCoreKCostBaseClampedFixed.genSpkFixedKB_r64_le F _ _) (by decide)))) (by omega)
  · exact le_trans (shArm_cost_le' (AuthCoreKCost.mkBaseArmC_cost_le S F _
      (le_trans (AuthCoreKCostBaseClampedFixed.genOpkFixedKB_cost_le F _ _) (by omega))
      (by rw [AuthCoreKCostBaseClampedFixed.genOpkFixedKB_r64_le]; omega))) (by omega)
  · exact le_trans (shArm_cost_le' (AuthCoreKCost.mkRoArm_cost_tight S F)) (by omega)
  · exact le_trans (shArm_cost_le' (AuthCoreKCost.mkRoRootArm_cost_tight S F)) (by omega)
  · exact le_trans (shArm_cost_le' (B := 40)
      (by simp only [Comp.cost, aNoneAtomicE, Expr.cost, Expr.v1]; omega)) (by omega)
  · exact le_trans (shArm_cost_le' (AuthCoreKCost.mkBaseArmC_cost_le S F _
      (le_trans (AuthCoreKCostBaseClampedFixed.registerFixedKB_cost_le _ _) (by omega))
      (by rw [AuthCoreKCostBaseClampedFixed.registerFixedKB_r64_le]; omega))) (by omega)
  · simp only [Expr.cost]; omega

end MkCostHelpers

theorem prfMkKindHandleC_costAt_kind0_le (S : Setup) (F : AuthKindFuels)
    (s : (Ty.prod (Ty.prod (embedTy prfMkStTy) roBothAvlTy) shA).denote) (q : AuthQuery S)
    (_hk : authQueryKind q = 0) :
    (prfMkKindHandleC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      209500 + 20300 * F.K_on + 73500 * min F.K_on S.N_dh + 797 * F.K_ro +
        (8500 * bits F.K_cap + 2375) :=
  (Comp.costAt_le_cost _ _).trans (prfMkKindHandleC_cost_le_aux S F)

theorem prfMkKindHandleC_cost_le (S : Setup) (F : AuthKindFuels) :
    (prfMkKindHandleC S F).cost ≤
      209500 + 20300 * F.K_on + 73500 * min F.K_on S.N_dh + 797 * F.K_ro +
        (8500 * bits F.K_cap + 2375) :=
  prfMkKindHandleC_cost_le_aux S F

theorem prfMkKindFinishC_cost_le (S : Setup) (F : AuthKindFuels) :
    (prfMkKindFinishC S F).cost ≤
      200 + 620 * min F.K_on S.N_dh + 1632 * (min F.K_on S.N_dh) ^ 2 +
        150 * F.K_on + 14267 * F.K_on ^ 2 :=
  AuthCoreKCost.prfMkKindFinishC_cost_le S F

theorem prfMkKindInitC_queries_prim_le (S : Setup) (b : QueryBudget) :
    (prfMkKindInitC S b).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight = 0 :=
  AuthCoreKCost.prfMkKindInitC_queries_prim_le S b

private theorem prfMkStepPostHC_queries_le_aux (S : Setup) (K : Nat)
    {Γ₁ Γ₂ Γ₃ Δ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (cont : _root_.ReductionDsl.Var Γ₁
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.prfMkChalContTy)
    (mk : _root_.ReductionDsl.Var Γ₂
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.msgKeysTy)
    (sh : _root_.ReductionDsl.Var Γ₃
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy)
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₃ Δ] :
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.prfMkStepPostHC S K (Δ := Δ) cont mk sh).queries
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.primW
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.primWS ≤
      8 + S.N_dh * 12 := by
  have hmin : min K S.N_dh ≤ S.N_dh := Nat.min_le_right K S.N_dh
  simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.prfMkStepPostHC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.finishAuthSendMkHC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.finishAuthRecvMkC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.finishAuthHybridSendHC_queries,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvFinishTagRunC_queries,
    bindV, letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseSumV,
    queries_letC, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.primW, Comp.queries]
  omega

private theorem mkPostRunC_queries_le (S : Setup) (K_on : ℕ)
    {Δ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (bud : _root_.ReductionDsl.Var Δ .nat)
    (core : _root_.ReductionDsl.Var Δ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.prfMkCoreTy)
    (pre : _root_.ReductionDsl.Var Δ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.prfMkStepPreTy)
    (sh : _root_.ReductionDsl.Var Δ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy) :
    (mkPostRunC S K_on bud core pre sh).queries
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.mkPrimW
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.mkWS ≤
      8 + S.N_dh * 12 := by
  unfold mkPostRunC
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseSumV, bindV, letV]
  simp only [Comp.queries, queries_letC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryDeriveMk,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.mkPrimW,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queries_liftPrimComp_mkPrim,
    Nat.zero_add, Nat.add_zero]
  exact Nat.max_le.mpr ⟨Nat.zero_le _,
    Nat.max_le.mpr ⟨Nat.zero_le _, prfMkStepPostHC_queries_le_aux S K_on _ _ _⟩⟩

private theorem mkArmH_queries_le (S : Setup) (F : AuthKindFuels)
    {arg : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (inner : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
      _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface
      [.prod (.prod prfMkStTy arg) _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy]
      (.prod (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authRespTy prfMkStTy)
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy))
    {Q : ℕ}
    (hq : inner.queries _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.mkPrimW
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.mkWS ≤ Q) :
    (mkArmH S F inner).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q := by
  unfold mkArmH
  rw [shadowBindC_queries, liftPrfMk1_eq]
  simp only [Comp.queries, Nat.add_zero]
  rw [AuthCoreKCostBase.syncRoBothC_queries_zero, Nat.add_zero]
  exact AuthCoreKCost.liftPrfMk1_queries_le _ _
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.mkPrimW
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.mkWS
    (fun g => by cases g <;> exact le_rfl) (fun _ => rfl) hq

theorem prfMkKindHandleC_queries_prim_le (S : Setup) (F : AuthKindFuels) :
    (prfMkKindHandleC S F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      40 + 40 * S.N_dh := by
  have hmin : min F.K_on S.N_dh ≤ S.N_dh := Nat.min_le_right _ _
  have hSend : ∀ opk : Bool,
      (mkArmH S F (mkSendInner S F opk)).queries
        authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 40 + 40 * S.N_dh := fun opk => by
    refine le_trans (mkArmH_queries_le S F _
      (Q := (32 + 26 * min F.K_on S.N_dh) + (8 + S.N_dh * 12)) ?_) (by omega)
    simp only [mkSendInner, letV, bindV, queries_letC, Comp.queries,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queries_liftPrimComp_mkPrim]
    exact Nat.add_le_add (authMkSendPreKB_queries_prim_le S F.K_on F.K_ro opk _ _ _)
      (mkPostRunC_queries_le S F.K_on _ _ _ _)
  have hRecv : ∀ opk : Bool,
      (mkArmH S F (mkRecvInner S F opk)).queries
        authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 40 + 40 * S.N_dh := fun opk => by
    refine le_trans (mkArmH_queries_le S F _
      (Q := (20 + 26 * min F.K_on S.N_dh) + (8 + S.N_dh * 12)) ?_) (by omega)
    simp only [mkRecvInner, letV, bindV, v, queries_letC, Comp.queries, Nat.add_zero,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queries_liftPrimComp_mkPrim]
    exact Nat.add_le_add (authMkRecvPreKB_queries_prim_le S F.K_on F.K_ro opk _ _ _)
      (mkPostRunC_queries_le S F.K_on _ _ _ _)
  unfold prfMkKindHandleC
  dsimp only
  rw [mkBaseArmC_eq]
  refine AuthCoreKCostBase.dispatchAuthQ_queries_le
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ?_ ?_ ?_ ?_ (hSend true) (hSend false) (hRecv true) (hRecv false) ?_ ?_ ?_ ?_
  · exact shArm_queries_le' _ _ (le_trans (AuthCoreKCost.mkBaseArmC_queries_le S _
      (AuthCoreKCostBaseClampedFixed.initPrin1KeyFixedKB_queries_prim_le F _ _)) (by omega))
  · exact shArm_queries_le' _ _ (le_trans (AuthCoreKCost.mkBaseArmC_queries_le S _
      (by rw [AuthCoreKCostBaseClampedFixed.corruptFixedKB_queries_prim_le])) (by omega))
  · exact shArm_queries_le' _ _ (le_trans (AuthCoreKCost.mkBaseArmC_queries_le S _
      (AuthCoreKCostBaseClampedFixed.genSpkFixedKB_queries_prim_le F _ _)) (by omega))
  · exact shArm_queries_le' _ _ (le_trans (AuthCoreKCost.mkBaseArmC_queries_le S _
      (AuthCoreKCostBaseClampedFixed.genOpkFixedKB_queries_prim_le F _ _)) (by omega))
  · refine shArm_queries_le' _ _ ?_
    simp only [Comp.queries]
    exact le_trans (Nat.add_le_add_right
      (le_of_eq (AuthCoreKCostBase.roFixedShadowArmC_queries_zero aiPrfMk
        authChalIfacePrimQueryWeight F.K_cap _ _)) 0) (by omega)
  · refine shArm_queries_le' _ _ ?_
    simp only [Comp.queries]
    exact le_trans (Nat.add_le_add_right
      (le_of_eq (AuthCoreKCostBase.roRootFixedShadowArmC_queries_zero aiPrfMk
        authChalIfacePrimQueryWeight F.K_cap _ _)) 0) (by omega)
  · refine shArm_queries_le' _ _ ?_
    simp only [Comp.queries]; omega
  · exact shArm_queries_le' _ _ (le_trans (AuthCoreKCost.mkBaseArmC_queries_le S _
      (AuthCoreKCostBaseClampedFixed.registerFixedKB_queries_prim_le _ _)) (by omega))

theorem prfMkKindFinishC_queries_prim_le (S : Setup) (F : AuthKindFuels) :
    (prfMkKindFinishC S F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      20 + 20 * S.N_dh :=
  AuthCoreKCost.prfMkKindFinishC_queries_prim_le S F

section MkSizeHelpers

open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (compLitSize exprLitSize pqOpLitSize)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqBytesOps pqU32Ops)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf
  (Ext PT prfMkCoreTy prfMkStepPreTy prfMkChalContTy msgKeysTy authRespTy
   authHybridStateTy finishSendArgsTy prfMkStepPostHC finishAuthSendMkHC finishAuthRecvMkC
   finishAuthHybridSendHC checkBundleProvenanceExactHC checkBundleSpkHonIdealHC
   findHonestC findHonestHC isAdvRegC isGameSpkHC isGameOpkHC koskBundleOkHC koskSenderOkC
   resolveSigPkHC hkdfRoC rootRoC caseOptV caseSumV findMV anyMV consumeFirstMV
   eLet eLet2 eCaseOpt eCaseSum eFind eAny eMap
   litB catB bytesCons widenB takeKB bytesLen bytesBeq bytesVarint u32OfNat u32Beq
   encEC encKEM boolOr boolBeq F_X25519_length
   firstMsgADE buildSecretsE sidEq optU32Eq saltBytesE sameSaltKeyE kyberEq kyberCheckE sendGuardE
   mkcSecb mkcIdx mkcSentChal mkcFhst mkcMk
   parKEntry parSecrets parDhRatchet parIsUncorrSender parMatchedSess? parSameEph parHstDec
   parFinishTag fhstSetBase peSecIKA0 peIkAPk peSecIKAsign peIkSignPk peCorrupted
   sbSpkSk sbSpkPk sbPqspkSk sbPqspkPk oeOpkSk oeOpkPk oeConsumed
   pkbIkB pkbSpkId pkbSpkB pkbSpkSig pkbOpkB? pkbPqspkId pkbPqspkB pkbPqspkSig
   hdrIkAPk hdrEkAPk hdrSpkId hdrOpkId? hdrPqspkId hdrKemCt
   pkmHdr pkmEphAPk pkmPqRatchetMsg pkmAeadCt
   aseSpkHonest asePqspkHonest aseEkASk aseFresh aseChallenged
   ikrPqspkPk ikrKemCt ikrKemSs rkrPqspkPk rkrKemCt rkrKemSs
   iasSid iasIkAPk iasPeerIkPk iasPeerSpkPk iasPeerOpkPk? iasEkAPk iasPeerPqspkPk iasKemCt
   iasEphAPk iasSpqrSalt? iasDrKey iasRk1 iasMkSeed iasCk1_1 iasMsgKeys
   asSecb asHasWonAuth asPrincipals asSpkBundles asOpkEntries asSessions
   asUsedSendSessions asUsedRecvOPK asUsedRecvNoOPK asUsedKyberTriples
   asSentOPKEvents asSentNoOPKEvents asRecvdOPKEvents asRecvdNoOPKEvents
   asAdvKeys asRoCache asRootRoCache ahsBase ahsInitKemRecs ahsRecvKemRecs ahsIdealSessions
   ahsfHybrid ahsfRecvCount ahsfMkSaltCache ahsfSlots
   assNext assSendOpk assSendNoOpk assRecv assMk emptyAuthSlotStE
   lookupSendSlotE lookupSendSlotOrZeroE allocSendSlotE
   lookupRecvSlotE lookupRecvSlotOrZeroE allocRecvSlotE ahsfMkSlots ahsfUpdSlots
   natEq natLt nat2Eq nat3Eq bytes2Eq isSomeE optFst optSnd sessionSlotIndexE
   peMk peUpd sbMk oeMk oeUpd buMk hdMk pmMk seMk iasMk soMk snoMk roMk rnoMk
   ikrMk rkrMk stMk stUpd ahsMk ahsUpd ahsfMk ahsfUpd
   aNone aInitPrin aPk aCorr aBundle aSendFresh aSendUnfresh aRecvHonest aRecvUnfresh
   aDrKey aRootKdf queryDeriveMk samplePrim queryPrim)

@[local simp] private theorem v_litSize {Γ Δ : List PT} {τ : PT} [Ext Γ Δ]
    (x : _root_.ReductionDsl.Var Γ τ) : exprLitSize (v (Δ := Δ) x) = 0 := rfl

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 200000 in
set_option synthInstance.maxSize 65536 in
set_option synthInstance.maxHeartbeats 200000 in
@[local simp] private theorem finishAuthHybridSendHC_size_aux (S : Setup) (K : Nat) {Γ₁ Δ : List PT}
    (hst : _root_.ReductionDsl.Var Γ₁ authHybridStateTy)
    (args : Expr pqxdhOps Δ finishSendArgsTy) [Ext Γ₁ Δ]
    {Γsh : List (Ty pqSig)}
    (sh : _root_.ReductionDsl.Var Γsh _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy)
    [Ext Γsh Δ] :
    (finishAuthHybridSendHC S K hst sh args).size =
      args.size + 4 * bits (min K S.N_dh) + 2 * bits K + 1138 := by
  simp only [finishAuthHybridSendHC, checkBundleProvenanceExactHC, checkBundleSpkHonIdealHC,
    findHonestC, findHonestHC, natEq, isSomeE, boolOr, optFst, optSnd, hdMk, pmMk, seMk, iasMk, soMk, snoMk,
    ikrMk, stMk, stUpd, ahsMk, ahsUpd, aSendFresh, aSendUnfresh, peIkAPk, peCorrupted, sbSpkPk,
    sbPqspkPk, oeOpkPk, pkbIkB, pkbSpkId, pkbSpkB, pkbOpkB?, pkbPqspkId, pkbPqspkB, asSecb,
    asHasWonAuth, asPrincipals, asSpkBundles, asOpkEntries, asSessions, asUsedSendSessions,
    asUsedRecvOPK, asUsedRecvNoOPK, asUsedKyberTriples, asSentOPKEvents, asSentNoOPKEvents,
    asRecvdOPKEvents, asRecvdNoOPKEvents, asAdvKeys, ahsBase, ahsInitKemRecs, ahsRecvKemRecs,
    ahsIdealSessions, Expr.litUnit, Expr.litBool, Expr.litNat, Expr.noneE, Expr.someE,
    Expr.boolNot, Expr.boolAnd, Expr.boolOr, Expr.listNil, Expr.listCons, Expr.findBounded,
    Expr.anyBounded, Expr.mapBounded, Comp.iteC, Comp.caseOptC, Comp.caseSumC, Comp.findBoundedM,
    Comp.anyBoundedM, Comp.mapBoundedM, v,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, _root_.ReductionDsl.Comp.letC,
    bindV, letV, caseOptV, findMV, anyMV, eCaseOpt, eAny, bytesBeq, queryPrim, Comp.size, Expr.size]
  dsimp only [pqxdhOps, _root_.ReductionDsl.Ops.sum, pqBytesOps, pqU32Ops, Sum.elim]; omega

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 200000 in
@[local simp] private theorem finishAuthHybridSendHC_litSize_aux (S : Setup) (K : Nat)
    {Γ₁ Δ : List PT} (hst : _root_.ReductionDsl.Var Γ₁ authHybridStateTy)
    (args : Expr pqxdhOps Δ finishSendArgsTy) [Ext Γ₁ Δ]
    {Γsh : List (Ty pqSig)}
    (sh : _root_.ReductionDsl.Var Γsh _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy)
    [Ext Γsh Δ] :
    compLitSize (finishAuthHybridSendHC S K hst sh args) = exprLitSize args := by
  simp (config := { maxSteps := 1000000 }) only [finishAuthHybridSendHC,
    checkBundleProvenanceExactHC, checkBundleSpkHonIdealHC, findHonestC, findHonestHC, natEq, isSomeE, boolOr,
    optFst, optSnd, hdMk, pmMk, seMk, iasMk, soMk, snoMk, ikrMk, stMk, stUpd, ahsMk, ahsUpd,
    aSendFresh, aSendUnfresh, peIkAPk, peCorrupted, sbSpkPk, sbPqspkPk, oeOpkPk, pkbIkB, pkbSpkId,
    pkbSpkB, pkbOpkB?, pkbPqspkId, pkbPqspkB, asSecb, asHasWonAuth, asPrincipals, asSpkBundles,
    asOpkEntries, asSessions, asUsedSendSessions, asUsedRecvOPK, asUsedRecvNoOPK,
    asUsedKyberTriples, asSentOPKEvents, asSentNoOPKEvents, asRecvdOPKEvents, asRecvdNoOPKEvents,
    asAdvKeys, ahsBase, ahsInitKemRecs, ahsRecvKemRecs, ahsIdealSessions, Expr.litUnit,
    Expr.litBool, Expr.litNat, Expr.noneE, Expr.someE, Expr.boolNot, Expr.boolAnd, Expr.boolOr,
    Expr.listNil, Expr.listCons, Expr.findBounded, Expr.anyBounded, Expr.mapBounded, Comp.iteC,
    Comp.caseOptC, Comp.caseSumC, Comp.findBoundedM, Comp.anyBoundedM, Comp.mapBoundedM, v_litSize,
    v, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, _root_.ReductionDsl.Comp.letC,
    bindV, letV, caseOptV, findMV, anyMV, eCaseOpt, eAny, bytesBeq, Expr.bytesBeq, queryPrim,
    compLitSize, exprLitSize, pqOpLitSize, Nat.add_zero, Nat.zero_add]

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxSize 65536 in
set_option synthInstance.maxHeartbeats 200000 in
private theorem prfMkStepPostHC_size_le_aux (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT}
    (cont : _root_.ReductionDsl.Var Γ₁ prfMkChalContTy)
    (mk : _root_.ReductionDsl.Var Γ₂ msgKeysTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    {Γ₃ : List PT}
    (sh : _root_.ReductionDsl.Var Γ₃ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy)
    [Ext Γ₃ Δ] :
    (prfMkStepPostHC S K (Δ := Δ) cont mk sh).size ≤ 12 * bits K + 12200 := by
  simp only [prfMkStepPostHC, finishAuthSendMkHC, finishAuthRecvMkC, mkcSecb, mkcIdx, mkcSentChal,
    mkcFhst, mkcMk, AuthCoreKCost.recvFinishTagRunC_size_aux, finishAuthHybridSendHC_size_aux,
    findHonestC, findHonestHC, isAdvRegC, isGameSpkHC, isGameOpkHC, koskBundleOkHC, koskSenderOkC, resolveSigPkHC,
    hkdfRoC, rootRoC, checkBundleProvenanceExactHC, checkBundleSpkHonIdealHC, parKEntry, parSecrets,
    parDhRatchet, parIsUncorrSender, parMatchedSess?, parSameEph, parHstDec, parFinishTag,
    fhstSetBase, peSecIKA0, peIkAPk, peSecIKAsign, peIkSignPk, peCorrupted, sbSpkSk, sbSpkPk,
    sbPqspkSk, sbPqspkPk, oeOpkSk, oeOpkPk, oeConsumed, pkbIkB, pkbSpkId, pkbSpkB, pkbSpkSig,
    pkbOpkB?, pkbPqspkId, pkbPqspkB, pkbPqspkSig, hdrIkAPk, hdrEkAPk, hdrSpkId, hdrOpkId?,
    hdrPqspkId, hdrKemCt, pkmHdr, pkmEphAPk, pkmPqRatchetMsg, pkmAeadCt, aseSpkHonest,
    asePqspkHonest, aseEkASk, aseFresh, aseChallenged, ikrPqspkPk, ikrKemCt, ikrKemSs, rkrPqspkPk,
    rkrKemCt, rkrKemSs, iasSid, iasIkAPk, iasPeerIkPk, iasPeerSpkPk, iasPeerOpkPk?, iasEkAPk,
    iasPeerPqspkPk, iasKemCt, iasEphAPk, iasSpqrSalt?, iasDrKey, iasRk1, iasMkSeed, iasCk1_1,
    iasMsgKeys, asSecb, asHasWonAuth, asPrincipals, asSpkBundles, asOpkEntries, asSessions,
    asUsedSendSessions, asUsedRecvOPK, asUsedRecvNoOPK, asUsedKyberTriples, asSentOPKEvents,
    asSentNoOPKEvents, asRecvdOPKEvents, asRecvdNoOPKEvents, asAdvKeys, asRoCache, asRootRoCache,
    ahsBase, ahsInitKemRecs, ahsRecvKemRecs, ahsIdealSessions, ahsfHybrid, ahsfRecvCount,
    ahsfMkSaltCache, ahsfSlots, assNext, assSendOpk, assSendNoOpk, assRecv, assMk, emptyAuthSlotStE,
    lookupSendSlotE, lookupSendSlotOrZeroE, allocSendSlotE, lookupRecvSlotE, lookupRecvSlotOrZeroE,
    allocRecvSlotE, ahsfMkSlots, ahsfUpdSlots, natEq, natLt, nat2Eq, nat3Eq, bytes2Eq, optU32Eq,
    sidEq, saltBytesE, sameSaltKeyE, kyberEq, isSomeE, optFst, optSnd, firstMsgADE, buildSecretsE,
    kyberCheckE, sessionSlotIndexE, peMk, peUpd, sbMk, oeMk, oeUpd, buMk, hdMk, pmMk, seMk, iasMk,
    soMk, snoMk, roMk, rnoMk, ikrMk, rkrMk, stMk, stUpd, ahsMk, ahsUpd, ahsfMk, ahsfUpd, aNone,
    aInitPrin, aPk, aCorr, aBundle, aSendFresh, aSendUnfresh, aRecvHonest, aRecvUnfresh, aDrKey,
    aRootKdf, sendGuardE, boolOr, boolBeq, eLet2, Expr.litUnit, Expr.litBool, Expr.litNat,
    Expr.noneE, Expr.someE, Expr.boolNot, Expr.boolAnd, Expr.boolOr, Expr.listNil, Expr.listCons,
    Expr.findBounded, Expr.anyBounded, Expr.mapBounded, Comp.iteC, Comp.caseOptC, Comp.caseSumC,
    Comp.findBoundedM, Comp.anyBoundedM, Comp.mapBoundedM, Comp.foldBoundedM, v,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, _root_.ReductionDsl.Comp.letC,
    bindV, letV, caseOptV, caseSumV, findMV, anyMV, consumeFirstMV, eLet, eCaseOpt, eCaseSum,
    eFind, eAny, eMap, litB, catB, bytesCons, widenB, takeKB, bytesLen, bytesBeq, bytesVarint,
    u32OfNat, u32Beq, samplePrim, queryPrim, encEC, encKEM, Comp.size, Expr.size, ↓reduceIte,
    Bool.false_eq_true, Bool.true_eq_false, Bool.not_true, Bool.not_false, id_eq]
  dsimp only [pqxdhOps, _root_.ReductionDsl.Ops.sum, pqBytesOps, pqU32Ops, Sum.elim]
  have hb0 : bits 0 = 1 := by decide
  have hb1 : bits 1 = 1 := by decide
  have hb32 : bits 32 = 6 := by decide
  have hb64 : bits 64 = 7 := by decide
  have hb96 : bits 96 = 7 := by decide
  have hb128 : bits 128 = 8 := by decide
  have hb160 : bits 160 = 8 := by decide
  have hb192 : bits 192 = 8 := by decide
  have hmdh : bits (min K S.N_dh) ≤ bits K := _root_.ReductionDsl.bits_mono (Nat.min_le_left _ _)
  omega

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1600000 in
private theorem prfMkStepPostHC_litSize_le_aux (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT}
    (cont : _root_.ReductionDsl.Var Γ₁ prfMkChalContTy)
    (mk : _root_.ReductionDsl.Var Γ₂ msgKeysTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    {Γ₃ : List PT}
    (sh : _root_.ReductionDsl.Var Γ₃ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy)
    [Ext Γ₃ Δ] :
    compLitSize (prfMkStepPostHC S K (Δ := Δ) cont mk sh) ≤ 2000 := by
  simp (config := { maxSteps := 1000000 }) only [prfMkStepPostHC, finishAuthSendMkHC,
    finishAuthRecvMkC, AuthCoreKCost.recvFinishTagRunC_litSize_aux, finishAuthHybridSendHC_litSize_aux,
    mkcSecb, mkcIdx, mkcSentChal, mkcFhst, mkcMk, findHonestC, findHonestHC, isAdvRegC, isGameSpkHC, isGameOpkHC,
    koskBundleOkHC, koskSenderOkC, resolveSigPkHC, hkdfRoC, rootRoC, checkBundleProvenanceExactHC,
    checkBundleSpkHonIdealHC, parKEntry, parSecrets, parDhRatchet, parIsUncorrSender,
    parMatchedSess?, parSameEph, parHstDec, parFinishTag, fhstSetBase, peSecIKA0, peIkAPk,
    peSecIKAsign, peIkSignPk, peCorrupted, sbSpkSk, sbSpkPk, sbPqspkSk, sbPqspkPk, oeOpkSk,
    oeOpkPk, oeConsumed, pkbIkB, pkbSpkId, pkbSpkB, pkbSpkSig, pkbOpkB?, pkbPqspkId, pkbPqspkB,
    pkbPqspkSig, hdrIkAPk, hdrEkAPk, hdrSpkId, hdrOpkId?, hdrPqspkId, hdrKemCt, pkmHdr, pkmEphAPk,
    pkmPqRatchetMsg, pkmAeadCt, aseSpkHonest, asePqspkHonest, aseEkASk, aseFresh, aseChallenged,
    ikrPqspkPk, ikrKemCt, ikrKemSs, rkrPqspkPk, rkrKemCt, rkrKemSs, iasSid, iasIkAPk, iasPeerIkPk,
    iasPeerSpkPk, iasPeerOpkPk?, iasEkAPk, iasPeerPqspkPk, iasKemCt, iasEphAPk, iasSpqrSalt?,
    iasDrKey, iasRk1, iasMkSeed, iasCk1_1, iasMsgKeys, asSecb, asHasWonAuth, asPrincipals,
    asSpkBundles, asOpkEntries, asSessions, asUsedSendSessions, asUsedRecvOPK, asUsedRecvNoOPK,
    asUsedKyberTriples, asSentOPKEvents, asSentNoOPKEvents, asRecvdOPKEvents, asRecvdNoOPKEvents,
    asAdvKeys, asRoCache, asRootRoCache, ahsBase, ahsInitKemRecs, ahsRecvKemRecs, ahsIdealSessions,
    ahsfHybrid, ahsfRecvCount, ahsfMkSaltCache, ahsfSlots, assNext, assSendOpk, assSendNoOpk,
    assRecv, assMk, emptyAuthSlotStE, lookupSendSlotE, lookupSendSlotOrZeroE, allocSendSlotE,
    lookupRecvSlotE, lookupRecvSlotOrZeroE, allocRecvSlotE, ahsfMkSlots, ahsfUpdSlots, natEq,
    natLt, nat2Eq, nat3Eq, bytes2Eq, optU32Eq, sidEq, saltBytesE, sameSaltKeyE, kyberEq, isSomeE,
    optFst, optSnd, firstMsgADE, buildSecretsE, kyberCheckE, sessionSlotIndexE, peMk, peUpd, sbMk,
    oeMk, oeUpd, buMk, hdMk, pmMk, seMk, iasMk, soMk, snoMk, roMk, rnoMk, ikrMk, rkrMk, stMk,
    stUpd, ahsMk, ahsUpd, ahsfMk, ahsfUpd, aNone, aInitPrin, aPk, aCorr, aBundle, aSendFresh,
    aSendUnfresh, aRecvHonest, aRecvUnfresh, aDrKey, aRootKdf, sendGuardE, boolOr, boolBeq, eLet2,
    Expr.litUnit, Expr.litBool, Expr.litNat, Expr.noneE, Expr.someE, Expr.boolNot, Expr.boolAnd,
    Expr.boolOr, Expr.listNil, Expr.listCons, Expr.findBounded, Expr.anyBounded, Expr.mapBounded,
    Comp.iteC, Comp.caseOptC, Comp.caseSumC, Comp.findBoundedM, Comp.anyBoundedM, Comp.mapBoundedM,
    Comp.foldBoundedM, v_litSize, v, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    _root_.ReductionDsl.Comp.letC, bindV, letV, caseOptV, caseSumV, findMV, anyMV, consumeFirstMV,
    eLet, eCaseOpt, eCaseSum, eFind, eAny, eMap, litB, catB, bytesCons, widenB, takeKB, bytesLen,
    bytesBeq, bytesVarint, u32OfNat, u32Beq, Expr.litBytes, Expr.bytesAppend, Expr.bytesCons,
    Expr.bytesWiden, Expr.bytesTakeK, Expr.bytesDrop, Expr.bytesLen, Expr.bytesBeq,
    Expr.bytesVarint, Expr.u32OfNat, Expr.u32Beq, samplePrim, queryPrim, encEC, encKEM,
    compLitSize, exprLitSize, pqOpLitSize, List.length_nil, List.length_cons,
    List.length_replicate, F_X25519_length, Nat.add_zero, Nat.zero_add,
    ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, Bool.not_true, Bool.not_false, id_eq]
  omega

private theorem mkPostRunC_size_le (S : Setup) (K_on : ℕ) {Δ : List PT}
    (bud : _root_.ReductionDsl.Var Δ .nat)
    (core : _root_.ReductionDsl.Var Δ prfMkCoreTy)
    (pre : _root_.ReductionDsl.Var Δ prfMkStepPreTy)
    (sh : _root_.ReductionDsl.Var Δ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy) :
    (mkPostRunC S K_on bud core pre sh).size ≤ 12400 + 12 * bits K_on := by
  unfold mkPostRunC
  have hp := prfMkStepPostHC_size_le_aux S K_on
    (Δ := msgKeysTy :: prfMkChalContTy :: .opt (_root_.SignalPqxdh.LegacyCosted.B 32) ::
      (.prod (.opt (_root_.SignalPqxdh.LegacyCosted.B 32)) prfMkChalContTy) :: Δ)
    (.zero : _root_.ReductionDsl.Var (prfMkChalContTy ::
      .opt (_root_.SignalPqxdh.LegacyCosted.B 32) ::
      (.prod (.opt (_root_.SignalPqxdh.LegacyCosted.B 32)) prfMkChalContTy) :: Δ) prfMkChalContTy)
    (.zero : _root_.ReductionDsl.Var (msgKeysTy :: prfMkChalContTy ::
      .opt (_root_.SignalPqxdh.LegacyCosted.B 32) ::
      (.prod (.opt (_root_.SignalPqxdh.LegacyCosted.B 32)) prfMkChalContTy) :: Δ) msgKeysTy) sh
  simp only [caseSumV, letV, bindV, natEq, aNone, queryDeriveMk, AuthCoreKCost.size_liftPrimComp,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, v, Comp.size, Expr.size]
  have hb0 : bits 0 = 1 := by decide
  have hb1 : bits 1 = 1 := by decide
  omega

private theorem mkPostRunC_litSize_le (S : Setup) (K_on : ℕ) {Δ : List PT}
    (bud : _root_.ReductionDsl.Var Δ .nat)
    (core : _root_.ReductionDsl.Var Δ prfMkCoreTy)
    (pre : _root_.ReductionDsl.Var Δ prfMkStepPreTy)
    (sh : _root_.ReductionDsl.Var Δ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy) :
    compLitSize (mkPostRunC S K_on bud core pre sh) ≤ 2100 := by
  unfold mkPostRunC
  have hp := prfMkStepPostHC_litSize_le_aux S K_on
    (Δ := msgKeysTy :: prfMkChalContTy :: .opt (_root_.SignalPqxdh.LegacyCosted.B 32) ::
      (.prod (.opt (_root_.SignalPqxdh.LegacyCosted.B 32)) prfMkChalContTy) :: Δ)
    (.zero : _root_.ReductionDsl.Var (prfMkChalContTy ::
      .opt (_root_.SignalPqxdh.LegacyCosted.B 32) ::
      (.prod (.opt (_root_.SignalPqxdh.LegacyCosted.B 32)) prfMkChalContTy) :: Δ) prfMkChalContTy)
    (.zero : _root_.ReductionDsl.Var (msgKeysTy :: prfMkChalContTy ::
      .opt (_root_.SignalPqxdh.LegacyCosted.B 32) ::
      (.prod (.opt (_root_.SignalPqxdh.LegacyCosted.B 32)) prfMkChalContTy) :: Δ) msgKeysTy) sh
  simp only [caseSumV, letV, bindV, natEq, aNone, queryDeriveMk, AuthCoreKCost.litSize_liftPrimComp,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    v, compLitSize, exprLitSize, Nat.add_zero]
  omega

private theorem mkArmH_size_le (S : Setup) (F : AuthKindFuels) {arg : Ty pqSig}
    (inner : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface
      [.prod (.prod prfMkStTy arg) _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy]
      (.prod (.prod authRespTy prfMkStTy) _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy))
    {S0 L0 : ℕ} (hs : inner.size ≤ S0) (hl : compLitSize inner ≤ L0) :
    (mkArmH S F inner).size ≤ 10 * S0 + L0 + 3900 + 4 * bits (avlHeightCap F.K_cap) := by
  unfold mkArmH
  rw [shadowBindC_size, liftPrfMk1_eq]
  simp only [Comp.size]
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add
    (AuthCoreKCost.liftPrfMk1_size_le _ _ hs hl)
    (Nat.add_le_add_right (Nat.add_le_add_right
      (AuthCoreKCost.syncRoBoth_fixed_size_le F.K_cap _ _) _) 1)) 23) ?_
  simp only [Expr.size, Expr.v0, Expr.v1, Expr.v2]; omega

private theorem mkSendInner_size_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (mkSendInner S F opk).size ≤ 24600 + 62 * bits F.K_on + 10 * bits F.K_ro := by
  dsimp only [mkSendInner, letV, bindV]
  refine le_trans (AuthCoreKCost.letC_size_step _ _ (AuthCoreKCost.letC_size_step _ _
    (AuthCoreKCost.letC_size_step _ _ (AuthCoreKCost.letC_size_step _ _
      (AuthCoreKCost.letC_size_step _ _
        (B := (12000 + 50 * bits F.K_on + 10 * bits F.K_ro) +
          (12400 + 12 * bits F.K_on + 40) + 1) ?_))))) ?_
  · simp only [Comp.size, AuthCoreKCost.size_liftPrimComp]
    refine Nat.add_le_add_right (Nat.add_le_add
      (authMkSendPreKB_size_le S F.K_on F.K_ro opk _ _ _) ?_) 1
    refine le_trans (AuthCoreKCost.letC_size_step _ _ (AuthCoreKCost.letC_size_step _ _
      (mkPostRunC_size_le S F.K_on _ _ _ _))) ?_
    simp only [v, Expr.size]; omega
  · simp only [v, Expr.size]; omega

private theorem mkSendInner_litSize_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    compLitSize (mkSendInner S F opk) ≤ 6100 := by
  dsimp only [mkSendInner, letV, bindV]
  refine le_trans (AuthCoreKCost.letC_litSize_step _ _ (AuthCoreKCost.letC_litSize_step _ _
    (AuthCoreKCost.letC_litSize_step _ _ (AuthCoreKCost.letC_litSize_step _ _
      (AuthCoreKCost.letC_litSize_step _ _ (B := 4000 + 2100) ?_))))) ?_
  · simp only [compLitSize, AuthCoreKCost.litSize_liftPrimComp]
    refine Nat.add_le_add (authMkSendPreKB_litSize_le S F.K_on F.K_ro opk _ _ _) ?_
    refine le_trans (AuthCoreKCost.letC_litSize_step _ _ (AuthCoreKCost.letC_litSize_step _ _
      (mkPostRunC_litSize_le S F.K_on _ _ _ _))) ?_
    simp only [v_litSize, exprLitSize]; omega
  · simp only [v_litSize, exprLitSize]; omega

private theorem mkRecvInner_size_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (mkRecvInner S F opk).size ≤ 51300 + 108 * bits F.K_on + 2 * bits F.K_ro := by
  dsimp only [mkRecvInner, letV, bindV]
  refine le_trans (AuthCoreKCost.letC_size_step _ _ (AuthCoreKCost.letC_size_step _ _
    (AuthCoreKCost.letC_size_step _ _ (AuthCoreKCost.letC_size_step _ _
      (AuthCoreKCost.letC_size_step _ _
        (B := (38600 + 96 * bits F.K_on + 2 * bits F.K_ro + 20) +
          (12400 + 12 * bits F.K_on + 40) + 1) ?_))))) ?_
  · simp only [Comp.size, AuthCoreKCost.size_liftPrimComp]
    refine Nat.add_le_add_right (Nat.add_le_add ?_ ?_) 1
    · refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
        (authMkRecvPreKB_size_tight_le S F.K_on F.K_ro opk _ _ _) _) _) ?_
      simp only [v, Expr.size]; omega
    · refine le_trans (AuthCoreKCost.letC_size_step _ _ (AuthCoreKCost.letC_size_step _ _
        (mkPostRunC_size_le S F.K_on _ _ _ _))) ?_
      simp only [v, Expr.size]; omega
  · simp only [v, Expr.size]; omega

private theorem mkRecvInner_litSize_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    compLitSize (mkRecvInner S F opk) ≤ 6100 := by
  dsimp only [mkRecvInner, letV, bindV]
  refine le_trans (AuthCoreKCost.letC_litSize_step _ _ (AuthCoreKCost.letC_litSize_step _ _
    (AuthCoreKCost.letC_litSize_step _ _ (AuthCoreKCost.letC_litSize_step _ _
      (AuthCoreKCost.letC_litSize_step _ _ (B := 4000 + 2100) ?_))))) ?_
  · simp only [compLitSize, AuthCoreKCost.litSize_liftPrimComp]
    refine Nat.add_le_add ?_ ?_
    · refine le_trans (Nat.add_le_add_right
        (authMkRecvPreKB_litSize_le S F.K_on F.K_ro opk _ _ _) _) ?_
      simp only [v_litSize, exprLitSize]; omega
    · refine le_trans (AuthCoreKCost.letC_litSize_step _ _ (AuthCoreKCost.letC_litSize_step _ _
        (mkPostRunC_litSize_le S F.K_on _ _ _ _))) ?_
      simp only [v_litSize, exprLitSize]; omega
  · simp only [v_litSize, exprLitSize]; omega

private theorem mkSendArmH_size_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (mkArmH S F (mkSendInner S F opk)).size ≤
      256000 + 620 * bits F.K_on + 100 * bits F.K_ro + 4 * bits (avlHeightCap F.K_cap) :=
  le_trans (mkArmH_size_le S F _ (mkSendInner_size_le S F opk) (mkSendInner_litSize_le S F opk))
    (by omega)

private theorem mkRecvArmH_size_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (mkArmH S F (mkRecvInner S F opk)).size ≤
      523000 + 1080 * bits F.K_on + 20 * bits F.K_ro + 4 * bits (avlHeightCap F.K_cap) :=
  le_trans (mkArmH_size_le S F _ (mkRecvInner_size_le S F opk) (mkRecvInner_litSize_le S F opk))
    (by omega)

theorem prfMsgKeys1KeyKindProgH_size_le (S : Setup) (b : QueryBudget) :
    (prfMsgKeys1KeyKindProgH S b).size ≤
      reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) := by
  rcases AuthCoreKCost.ofBudget_size_bits S b with ⟨hkon, hkro, hsess, hrecv, hmdh, h4mdh, havl⟩
  let F := AuthKindFuels.ofBudget S b
  obtain ⟨hInit, hFin, hB1_0, hB2_0, hB3_0, hB4_0, hB12_0, hRo_0, hRoR_0⟩ :=
    AuthCoreKCost.mkShared_size_le S b F
  have hNone := shArm_size_le' (k := 25) (m := (Comp.ret (.pair aNoneAtomicE .v1) :
      Comp pqAtomicOps pqPrfMkIface [.unit, mkSRT, (authCodec S).Q] (.prod (authCodec S).R mkSRT)))
    (by simp only [Comp.size, aNoneAtomicE, Expr.size, Expr.v1]; decide)
  have hHandle : (prfMkKindHandleC S F).size ≤
      1700000 + 3500 * bits F.K_on + 240 * bits F.K_ro + 20 * bits (avlHeightCap F.K_cap) := by
    unfold prfMkKindHandleC
    dsimp only
    rw [mkBaseArmC_eq, mkRebuildE_eq]
    exact AuthCoreKCost.dispatchAuthQ_size_of_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ (b0 := 1) (by rfl)
      (shArm_size_le' hB1_0) (shArm_size_le' hB2_0) (shArm_size_le' hB3_0) (shArm_size_le' hB4_0)
      (mkSendArmH_size_le S F true) (mkSendArmH_size_le S F false)
      (mkRecvArmH_size_le S F true) (mkRecvArmH_size_le S F false)
      (shArm_size_le' hRo_0) (shArm_size_le' hRoR_0) hNone (shArm_size_le' hB12_0) (by omega)
  have hB : reductionSizeBudget = 2 ^ 24 := rfl
  rw [hB]
  change (shadowInitC (sh := shA) (prfMkKindInitC S b) .nil).size + (prfMkKindHandleC S F).size +
      (shadowFstC (sh := shA) (prfMkKindFinishC S F)).size ≤
    2 ^ 24 + 2 ^ 12 * bits (stepCostBudget S b)
  rw [shadowInitC_size, shadowFstC_size, prfMkKindInitC_eq, prfMkKindFinishC_eq]
  simp only [Expr.size]
  dsimp only [F] at hFin hHandle ⊢
  omega

end MkSizeHelpers

end PrfCkMkBounds

/-! ## `prfHmac1KeyKindProgH` Bounds -/

section PrfHmacBounds

open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (chalPrimW)

theorem prfHmacKindInitC_cost_le (S : Setup) (b : QueryBudget) :
    (prfHmacKindInitC S b).cost ≤ 1000 + 4 * Nat.log 2 S.N_sess_tot :=
  AuthCoreKCost.prfHmacKindInitC_cost_le S b

local notation "hmSRT" => (Ty.prod (embedTy hmStTy) roBothAvlTy : Ty pqAtomicSig)
local notation "hmSHT" => (Ty.prod (Ty.prod (embedTy hmStTy) roBothAvlTy) shA : Ty pqAtomicSig)

theorem prfHmacKindHandleC_costAt_kind1_le (S : Setup) (F : AuthKindFuels)
    (s : (Ty.prod (Ty.prod (embedTy hmStTy) roBothAvlTy) shA).denote) (q : AuthQuery S)
    (hk : authQueryKind q = 1) :
    (prfHmacKindHandleC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      4420 * bits F.K_cap + 1664 := by
  unfold prfHmacKindHandleC
  dsimp only
  rw [hmRebuildE_eq]
  exact le_trans (AuthCoreKCostBase.dispatchAuthQ_v1_costAt_kind1_le
    _ _ _ _ _ _ _ _ _ _ _ _ s q .nil (B₁ := 4420 * bits F.K_cap + 1630 + 14) hk
    (shArm_cost_le' (AuthCoreKCost.hmRoArm_cost_tight S F))
    (shArm_cost_le' (AuthCoreKCost.hmRoRootArm_cost_tight S F)))
    (by omega)

private theorem hmPostRunC_cost_le (K_on : ℕ)
    {Δ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (jt : _root_.ReductionDsl.Var Δ .nat)
    (pre : _root_.ReductionDsl.Var Δ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmPreHTy)
    (sh : _root_.ReductionDsl.Var Δ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy) :
    (hmPostRunC K_on jt pre sh).cost ≤ 308105 + 99502 * K_on := by
  unfold hmPostRunC
  simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseSumV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.cost_queryHmacEval,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmContX0E_cost,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.cost_liftPrimComp,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmPostHC_cost, Comp.cost, Expr.cost]
  omega

set_option linter.unusedSimpArgs false in
private theorem hmPostHC_r64 (K_on : ℕ) {Γ₁ Δ' : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (sh : _root_.ReductionDsl.Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy)
    (a : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Δ'
      (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmSendContTy
        (_root_.SignalPqxdh.LegacyCosted.B 32)))
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ'] :
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmPostHC K_on sh a).queries
      (fun _ => 0) (sampR64W tlAuthPrim.hsmp) = 0 := by
  simp [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmPostHC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.encPostC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.finishIntHC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV, Comp.queries]

private theorem hmPostRunC_r64 (K_on : ℕ)
    {Δ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (jt : _root_.ReductionDsl.Var Δ .nat)
    (pre : _root_.ReductionDsl.Var Δ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmPreHTy)
    (sh : _root_.ReductionDsl.Var Δ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy) :
    (hmPostRunC K_on jt pre sh).queries (fun _ => 0) (sampR64W tlPrfHmac.hsmp) = 0 := by
  unfold hmPostRunC
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseSumV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV]
  simp only [Comp.queries, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.queryHmacEval,
    AuthCoreKCost.queries_liftPrimComp_hm_r64, hmPostHC_r64]; omega

section HmCostHelpers

open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf
  (letV bindV v liftPrimComp idealShadowTy authRespTy sendQTy recvQTy)

private abbrev hmSendInner (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface
      [.prod (.prod hmStTy sendQTy) idealShadowTy]
      (.prod (.prod authRespTy hmStTy) idealShadowTy) :=
  letV (.fst (.fst (.var .zero))) fun s =>
  letV (.snd (.fst (.var (.succ .zero)))) fun x =>
  letV (.snd (.var (.succ (.succ .zero)))) fun sh =>
  letV (.fst (v s)) fun jt =>
  letV (.fst (.snd (v s))) fun fhst =>
  letV (.snd (.snd (v s))) fun mst =>
  bindV (liftPrimComp (hmSendKC S F.K_on F.K_ro opk jt fhst mst x sh)) fun _pre =>
  hmPostRunC F.K_on (.succ (.succ (.succ .zero))) .zero (.succ (.succ (.succ (.succ .zero))))

private abbrev hmRecvInner (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface
      [.prod (.prod hmStTy recvQTy) idealShadowTy]
      (.prod (.prod authRespTy hmStTy) idealShadowTy) :=
  letV (.fst (.fst (.var .zero))) fun s =>
  letV (.snd (.fst (.var (.succ .zero)))) fun x =>
  letV (.snd (.var (.succ (.succ .zero)))) fun sh =>
  letV (.fst (v s)) fun jt =>
  letV (.fst (.snd (v s))) fun fhst =>
  letV (.snd (.snd (v s))) fun mst =>
  bindV (liftPrimComp (hmRecvKC S F.K_on F.K_ro opk jt fhst mst x sh)) fun _pre =>
  hmPostRunC F.K_on (.succ (.succ (.succ .zero))) .zero (.succ (.succ (.succ (.succ .zero))))

private abbrev hmArmH (S : Setup) (F : AuthKindFuels) {arg : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (inner : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
      _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface
      [.prod (.prod hmStTy arg) idealShadowTy]
      (.prod (.prod authRespTy hmStTy) idealShadowTy)) :
    Comp pqAtomicOps pqPrfHmacIface [embedTy arg, hmSHT, (authCodec S).Q]
      (.prod (authCodec S).R hmSHT) :=
  shadowBindC (t := embedTy (.prod authRespTy hmStTy))
    (liftPrfHmac1 inner (.pair (.pair (.fst .v1) .v0) .v2))
    (.bind (syncRoBothC F.K_cap
        (fixedRoCacheE (.fst (.snd (.snd .v0))))
        (fixedRootRoCacheE (.fst (.snd (.snd .v0))))
        (.snd .v2))
      (.ret (.pair (.fst .v1) (.pair (.snd .v1) .v0))))

private theorem hmSyncPost_cost_le (S : Setup) (F : AuthKindFuels)
    {arg : Ty _root_.SignalPqxdh.LegacyCosted.pqSig} :
    ((.bind (syncRoBothC F.K_cap
        (fixedRoCacheE (.fst (.snd (.snd .v0))))
        (fixedRootRoCacheE (.fst (.snd (.snd .v0))))
        (.snd .v2))
      (.ret (.pair (.fst .v1) (.pair (.snd .v1) .v0)))) :
      Comp pqAtomicOps pqPrfHmacIface
        [embedTy (.prod authRespTy hmStTy), embedTy arg, hmSRT, (authCodec S).Q]
        (.prod (authCodec S).R hmSRT)).cost ≤ 8500 * bits F.K_cap + 1940 := by
  have hs := AuthCoreKCostBase.syncRoBothC_cost_le (I := pqPrfHmacIface) F.K_cap
    (fixedRoCacheE (.fst (.snd (.snd (.v0 : Expr pqAtomicOps
      [embedTy (.prod authRespTy hmStTy), embedTy arg, hmSRT, (authCodec S).Q] _)))))
    (fixedRootRoCacheE (.fst (.snd (.snd (.v0 : Expr pqAtomicOps _ _))))) (.snd .v2)
  have hr1 : (fixedRoCacheE (.fst (.snd (.snd (.v0 : Expr pqAtomicOps
      [embedTy (.prod authRespTy hmStTy), embedTy arg, hmSRT, (authCodec S).Q] _))))).cost ≤ 30 :=
    (by decide : (fixedRoCacheE (.fst (.snd (.snd (.v0 : Expr pqAtomicOps
      [embedTy (.prod authRespTy hmStTy)] _))))).cost ≤ 30)
  have hr2 : (fixedRootRoCacheE (.fst (.snd (.snd (.v0 : Expr pqAtomicOps
      [embedTy (.prod authRespTy hmStTy), embedTy arg, hmSRT, (authCodec S).Q] _))))).cost ≤ 30 :=
    (by decide : (fixedRootRoCacheE (.fst (.snd (.snd (.v0 : Expr pqAtomicOps
      [embedTy (.prod authRespTy hmStTy)] _))))).cost ≤ 30)
  simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2] at hs hr1 hr2 ⊢; omega

private theorem hmArmH_cost_le (S : Setup) (F : AuthKindFuels)
    {arg : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (inner : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
      _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface
      [.prod (.prod hmStTy arg) idealShadowTy]
      (.prod (.prod authRespTy hmStTy) idealShadowTy))
    {B M : ℕ} (hc : inner.cost ≤ B)
    (hr : inner.queries (fun _ => 0) (sampR64W tlPrfHmac.hsmp) ≤ 2)
    (hM : 3 * B + 78 * 2 ≤ 2 * M) :
    (hmArmH S F inner).cost ≤ M + 8500 * bits F.K_cap + 1975 := by
  unfold hmArmH
  rw [shadowBindC_cost, liftPrfHmac1_eq]
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add
    (AuthCoreKCost.liftPrfHmac1_cost_le _ _ hc hr hM) (hmSyncPost_cost_le S F)) 23) ?_
  simp only [Expr.cost, Expr.v0, Expr.v1, Expr.v2]
  omega

private theorem hmSendInner_cost_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (hmSendInner S F opk).cost ≤
      415575 + 104821 * F.K_on + 1540 * min F.K_on S.N_dh + 531 * F.K_ro := by
  dsimp only [hmSendInner, letV, bindV]
  refine le_trans (AuthCoreKCost.letC_cost_step _ _ (AuthCoreKCost.letC_cost_step _ _
    (AuthCoreKCost.letC_cost_step _ _ (AuthCoreKCost.letC_cost_step _ _
      (AuthCoreKCost.letC_cost_step _ _ (AuthCoreKCost.letC_cost_step _ _
        (by simp only [Comp.cost, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.cost_liftPrimComp]
            exact Nat.add_le_add_right (Nat.add_le_add
              (hmSendKC_cost_le S F.K_on F.K_ro opk _ _ _ _ _) (hmPostRunC_cost_le F.K_on _ _ _)) 1))))))) ?_
  simp only [v, Expr.cost]; omega

private theorem hmRecvInner_cost_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (hmRecvInner S F opk).cost ≤
      676700 + 100971 * F.K_on + 630 * min F.K_on S.N_dh + 7350 * min F.K_on S.N_sess_tot +
        531 * F.K_ro := by
  dsimp only [hmRecvInner, letV, bindV]
  refine le_trans (AuthCoreKCost.letC_cost_step _ _ (AuthCoreKCost.letC_cost_step _ _
    (AuthCoreKCost.letC_cost_step _ _ (AuthCoreKCost.letC_cost_step _ _
      (AuthCoreKCost.letC_cost_step _ _ (AuthCoreKCost.letC_cost_step _ _
        (by simp only [Comp.cost, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.cost_liftPrimComp]
            exact Nat.add_le_add_right (Nat.add_le_add
              (hmRecvKC_cost_le S F.K_on F.K_ro opk _ _ _ _ _) (hmPostRunC_cost_le F.K_on _ _ _)) 1))))))) ?_
  simp only [v, Expr.cost]; omega

private theorem hmSendInner_r64_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (hmSendInner S F opk).queries (fun _ => 0) (sampR64W tlPrfHmac.hsmp) ≤ 2 := by
  dsimp only [hmSendInner, letV, bindV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC]
  simp only [Comp.queries, AuthCoreKCost.queries_liftPrimComp_hm_r64, hmPostRunC_r64,
    Nat.zero_add, Nat.add_zero]
  exact hmSendKC_r64_le S F.K_on F.K_ro opk _ _ _ _ _

private theorem hmRecvInner_r64_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (hmRecvInner S F opk).queries (fun _ => 0) (sampR64W tlPrfHmac.hsmp) ≤ 2 := by
  dsimp only [hmRecvInner, letV, bindV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC]
  simp only [Comp.queries, AuthCoreKCost.queries_liftPrimComp_hm_r64, hmPostRunC_r64,
    Nat.zero_add, Nat.add_zero]
  exact hmRecvKC_r64_le S F.K_on F.K_ro opk _ _ _ _ _

private theorem hmSendArmH_cost_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (hmArmH S F (hmSendInner S F opk)).cost ≤
      1024000 + 162000 * F.K_on + 3300 * min F.K_on S.N_dh + 15500 * min F.K_on S.N_sess_tot +
        1111 * F.K_ro + (8500 * bits F.K_cap + 2058) :=
  le_trans (hmArmH_cost_le S F _ (hmSendInner_cost_le S F opk) (hmSendInner_r64_le S F opk)
    (M := 623500 + 157232 * F.K_on + 2310 * min F.K_on S.N_dh + 797 * F.K_ro) (by omega))
    (by omega)

private theorem hmRecvArmH_cost_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (hmArmH S F (hmRecvInner S F opk)).cost ≤
      1024000 + 162000 * F.K_on + 3300 * min F.K_on S.N_dh + 15500 * min F.K_on S.N_sess_tot +
        1111 * F.K_ro + (8500 * bits F.K_cap + 2058) :=
  le_trans (hmArmH_cost_le S F _ (hmRecvInner_cost_le S F opk) (hmRecvInner_r64_le S F opk)
    (M := 1015200 + 151457 * F.K_on + 950 * min F.K_on S.N_dh + 11025 * min F.K_on S.N_sess_tot +
      797 * F.K_ro) (by omega))
    (by omega)

private theorem prfHmacKindHandleC_cost_le_aux (S : Setup) (F : AuthKindFuels) :
    (prfHmacKindHandleC S F).cost ≤
      1024000 + 162000 * F.K_on + 3300 * min F.K_on S.N_dh + 15500 * min F.K_on S.N_sess_tot +
        1111 * F.K_ro + (8500 * bits F.K_cap + 2080) := by
  unfold prfHmacKindHandleC; dsimp only
  rw [hmBaseArmC_eq, hmRebuildE_eq]
  refine le_trans (AuthCoreKCostBase.dispatchAuthQ_cost_le _ _ _ _ _ _ _ _ _ _ _ _ _
    (B := 1024000 + 162000 * F.K_on + 3300 * min F.K_on S.N_dh + 15500 * min F.K_on S.N_sess_tot +
      1111 * F.K_ro + (8500 * bits F.K_cap + 2058))
    ?_ ?_ ?_ ?_ (hmSendArmH_cost_le S F true) (hmSendArmH_cost_le S F false)
    (hmRecvArmH_cost_le S F true) (hmRecvArmH_cost_le S F false) ?_ ?_ ?_ ?_) ?_
  · refine le_trans (shArm_cost_le' (AuthCoreKCost.hmBaseArmC_cost_le S F _ ?_)) (by omega)
    exact le_trans (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.initPrin1KeyFixedB_cost_le F.K_on _ _)
      (le_trans (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.initPrinFixedB_cost_le F.K_on _ _) (by omega))
  · refine le_trans (shArm_cost_le' (AuthCoreKCost.hmBaseArmC_cost_le S F _ ?_)) (by omega)
    exact le_trans (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.corruptFixedB_cost_le F.K_on _ _) (by omega)
  · refine le_trans (shArm_cost_le' (AuthCoreKCost.hmBaseArmC_cost_le S F _ ?_)) (by omega)
    exact le_trans (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.genSpkFixedB_cost_le F.K_on _ _) (by omega)
  · refine le_trans (shArm_cost_le' (AuthCoreKCost.hmBaseArmC_cost_le S F _ ?_)) (by omega)
    exact le_trans (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.genOpkFixedB_cost_le F.K_on _ _) (by omega)
  · exact le_trans (shArm_cost_le' (AuthCoreKCost.hmRoArm_cost_tight S F)) (by omega)
  · exact le_trans (shArm_cost_le' (AuthCoreKCost.hmRoRootArm_cost_tight S F)) (by omega)
  · exact le_trans (shArm_cost_le' (B := 40)
      (by simp only [Comp.cost, aNoneAtomicE, Expr.cost, Expr.v1]; omega)) (by omega)
  · refine le_trans (shArm_cost_le' (AuthCoreKCost.hmBaseArmC_cost_le S F _ ?_)) (by omega)
    exact le_trans (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.registerFixedB_cost_le _ _) (by omega)
  · simp only [Expr.cost]; omega

end HmCostHelpers

theorem prfHmacKindHandleC_costAt_kind0_le (S : Setup) (F : AuthKindFuels)
    (s : (Ty.prod (Ty.prod (embedTy hmStTy) roBothAvlTy) shA).denote) (q : AuthQuery S)
    (hk : authQueryKind q = 0) :
    (prfHmacKindHandleC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      1024000 + 162000 * F.K_on + 3300 * min F.K_on S.N_dh + 15500 * min F.K_on S.N_sess_tot +
        1111 * F.K_ro + (8500 * bits F.K_cap + 2080) := by
  let _ := hk; exact (Comp.costAt_le_cost _ _).trans (prfHmacKindHandleC_cost_le_aux S F)

theorem prfHmacKindHandleC_cost_le (S : Setup) (F : AuthKindFuels) :
    (prfHmacKindHandleC S F).cost ≤
      1024000 + 162000 * F.K_on + 3300 * min F.K_on S.N_dh + 15500 * min F.K_on S.N_sess_tot +
        1111 * F.K_ro + (8500 * bits F.K_cap + 2080) :=
  prfHmacKindHandleC_cost_le_aux S F

theorem prfHmacKindFinishC_cost_le (F : AuthKindFuels) :
    (prfHmacKindFinishC F).cost ≤
      100 + 52090 * F.K_on + 208035 * F.K_on ^ 2 :=
  AuthCoreKCost.prfHmacKindFinishC_cost_le F

theorem prfHmacKindInitC_queries_prim_le (S : Setup) (b : QueryBudget) :
    (prfHmacKindInitC S b).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight = 0 :=
  AuthCoreKCost.prfHmacKindInitC_queries_prim_le S b

private theorem hmPostRunC_queries (K_on : ℕ)
    {Δ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (jt : _root_.ReductionDsl.Var Δ .nat)
    (pre : _root_.ReductionDsl.Var Δ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmPreHTy)
    (sh : _root_.ReductionDsl.Var Δ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy) :
    (hmPostRunC K_on jt pre sh).queries
      _root_.SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight (fun _ => 0) ≤ 3 := by
  change (hmPostRunC K_on jt pre sh).queries chalPrimW
      _root_.SignalPqxdh.LegacyCosted.samplerZeroQueryWeight ≤ 3
  unfold hmPostRunC
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseSumV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV]
  simp only [Comp.queries, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.queryHmacEval,
    chalPrimW,
    AuthCoreKCost.queries_liftPrimComp_chalPrim
      chalPrimW
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.primW
      _root_.SignalPqxdh.LegacyCosted.samplerZeroQueryWeight
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.primWS
      (fun _ => rfl) (fun _ => rfl),
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmPostHC_queries]
  omega

private theorem hmArmH_queries_le (S : Setup) (F : AuthKindFuels)
    {arg : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (inner : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
      _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface
      [.prod (.prod hmStTy arg) _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy]
      (.prod (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authRespTy hmStTy)
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy))
    {Q : ℕ}
    (hq : inner.queries _root_.SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight (fun _ => 0) ≤ Q) :
    (hmArmH S F inner).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q := by
  unfold hmArmH
  rw [shadowBindC_queries, liftPrfHmac1_eq]
  simp only [Comp.queries, Nat.add_zero]
  rw [AuthCoreKCostBase.syncRoBothC_queries_zero, Nat.add_zero]
  exact AuthCoreKCost.liftPrfHmac1_queries_le _ _
    _root_.SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight (fun _ => 0)
    (fun _ => le_rfl) (fun _ => rfl) hq

theorem prfHmacKindHandleC_queries_prim_le (S : Setup) (F : AuthKindFuels) :
    (prfHmacKindHandleC S F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      40 + 30 * S.N_dh + 12 * S.N_sess_tot := by
  have hmin1 : min F.K_on S.N_dh ≤ S.N_dh := Nat.min_le_right _ _
  have hmin2 : min F.K_on S.N_sess_tot ≤ S.N_sess_tot := Nat.min_le_right _ _
  have hSend : ∀ opk : Bool,
      (hmArmH S F (hmSendInner S F opk)).queries
        authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 40 + 30 * S.N_dh + 12 * S.N_sess_tot := fun opk => by
    refine le_trans (hmArmH_queries_le S F _ (Q := (30 + 20 * min F.K_on S.N_dh) + 3) ?_) (by omega)
    dsimp only [hmSendInner, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV]
    simp only [Comp.queries,
      AuthCoreKCost.queries_liftPrimComp_chalPrim
        _root_.SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.primW
        (fun _ => 0) _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.primWS
        (fun _ => rfl) (fun _ => rfl),
      Nat.zero_add]
    exact Nat.add_le_add (hmSendKC_queries_prim_le S F.K_on F.K_ro opk _ _ _ _ _)
      (hmPostRunC_queries F.K_on _ _ _)
  have hRecv : ∀ opk : Bool,
      (hmArmH S F (hmRecvInner S F opk)).queries
        authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 40 + 30 * S.N_dh + 12 * S.N_sess_tot := fun opk => by
    refine le_trans (hmArmH_queries_le S F _
      (Q := (30 + 10 * min F.K_on S.N_dh + 10 * min F.K_on S.N_sess_tot) + 3) ?_) (by omega)
    dsimp only [hmRecvInner, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV]
    simp only [Comp.queries,
      AuthCoreKCost.queries_liftPrimComp_chalPrim
        _root_.SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.primW
        (fun _ => 0) _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.primWS
        (fun _ => rfl) (fun _ => rfl),
      Nat.zero_add]
    exact Nat.add_le_add (hmRecvKC_queries_prim_le S F.K_on F.K_ro opk _ _ _ _ _)
      (hmPostRunC_queries F.K_on _ _ _)
  unfold prfHmacKindHandleC; dsimp only
  rw [hmBaseArmC_eq]
  refine AuthCoreKCostBase.dispatchAuthQ_queries_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ?_ ?_ ?_ ?_ (hSend true) (hSend false) (hRecv true) (hRecv false) ?_ ?_ ?_ ?_
  · refine shArm_queries_le' _ _ (le_trans (AuthCoreKCost.hmBaseArmC_queries_le S _ (Q := 2) ?_) (by omega))
    exact le_trans (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.initPrin1KeyFixedB_queries_le F.K_on _ _ _ _)
      (le_of_eq (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.initPrinFixedB_queries F.K_on _ _))
  · exact shArm_queries_le' _ _ (le_trans (AuthCoreKCost.hmBaseArmC_queries_le S _ (Q := 0) (le_of_eq (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.corruptFixedB_queries F.K_on _ _))) (by omega))
  · exact shArm_queries_le' _ _ (le_trans (AuthCoreKCost.hmBaseArmC_queries_le S _ (Q := 4) (le_of_eq (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.genSpkFixedB_queries F.K_on _ _))) (by omega))
  · exact shArm_queries_le' _ _ (le_trans (AuthCoreKCost.hmBaseArmC_queries_le S _ (Q := 1) (le_of_eq (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.genOpkFixedB_queries F.K_on _ _))) (by omega))
  · refine shArm_queries_le' _ _ ?_
    simp only [Comp.queries, Nat.add_zero]
    exact (AuthCoreKCostBase.roFixedShadowArmC_queries_zero aiPrfHmac authChalIfacePrimQueryWeight F.K_cap _ _).le.trans (Nat.zero_le _)
  · refine shArm_queries_le' _ _ ?_
    simp only [Comp.queries, Nat.add_zero]
    exact (AuthCoreKCostBase.roRootFixedShadowArmC_queries_zero aiPrfHmac authChalIfacePrimQueryWeight F.K_cap _ _).le.trans (Nat.zero_le _)
  · refine shArm_queries_le' _ _ ?_
    simp only [Comp.queries]; omega
  · exact shArm_queries_le' _ _ (le_trans (AuthCoreKCost.hmBaseArmC_queries_le S _ (Q := 2) (le_of_eq (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.registerFixedB_queries _ _))) (by omega))

theorem prfHmacKindFinishC_queries_prim_le (F : AuthKindFuels) :
    (prfHmacKindFinishC F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight = 0 :=
  AuthCoreKCost.prfHmacKindFinishC_queries_prim_le F

section HmSize

open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf
  (fhstSetBase buMk u32OfNat emptyAuthHybridStFixedE emptyAuthHybridStE emptyAuthStE emptyAuthSlotStE
   ahsfHybrid ahsfRecvCount ahsfMkSaltCache ahsfSlots ahsfMk ahsfMkSlots ahsfUpd assMk
   ahsBase ahsInitKemRecs ahsRecvKemRecs ahsIdealSessions ahsMk ahsUpd
   asSecb asHasWonAuth asPrincipals asSpkBundles asOpkEntries asSessions
   asUsedSendSessions asUsedRecvOPK asUsedRecvNoOPK asUsedKyberTriples
   asSentOPKEvents asSentNoOPKEvents asRecvdOPKEvents asRecvdNoOPKEvents
   asRoCache asRootRoCache asAdvKeys stMk stUpd
   peSecIKA0 peIkAPk peSecIKAsign peIkSignPk peCorrupted peMk peUpd
   sbSpkSk sbSpkPk sbPqspkSk sbPqspkPk sbMk oeOpkSk oeOpkPk oeConsumed oeMk oeUpd
   pkbIkB pkbSpkId pkbSpkB pkbOpkB? pkbPqspkId pkbPqspkB hdMk pmMk seMk ikrMk iasMk
   aNone aInitPrin aPk aCorr aBundle aSendFresh aSendUnfresh encEC encKEM
   natEq natLt nat2Eq nat3Eq boolOr isSomeE optFst optSnd eLet2 v
   bindV letV caseOptV caseSumV eLet eCaseOpt eCaseSum eFind eAny eMap
   litB catB bytesCons widenB takeKB bytesLen bytesBeq bytesVarint
   samplePrim sampleChal queryPrim authRespTy)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac
  (hmPostHC encPostC finishIntHC hmContX0E
   macInputE etmBodyE etmBody24E pendFilterE pendHitE dedupE
   emptyMuE queryHmacEval muKeys muChal muPend muBad muMk muKeyIdEq natLe bytesTake bytesDrop
   ipUEntry ipPeer ipFim ipFresh ipIdeal ipMsgPlain ipT3 ipKeys6 ipDrKey
   ipRks4 ipSalt ipPqMsg ipAd ipProv ipRoC ipRootC mapMV bits_firstMsgHdrLen)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthAead
  (getDBytes defaultMsgKeysE defaultMsgKeys_cipherKey_length
   defaultMsgKeys_macKey_length defaultMsgKeys_iv_length)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)

set_option linter.unusedSimpArgs false in
local macro "hm_post_sz" : tactic => `(tactic| (
  simp (config := { maxSteps := 500000 }) only [
    hmPostRunC, hmPostHC, encPostC, finishIntHC, hmContX0E,
    macInputE, etmBodyE, etmBody24E, pendFilterE, pendHitE, dedupE, defaultMsgKeysE,
    emptyMuE, queryHmacEval, muKeys, muChal, muPend, muBad, muMk, muKeyIdEq, natLe,
    bytesTake, bytesDrop, getDBytes,
    fhstSetBase, buMk, u32OfNat, emptyAuthHybridStFixedE, emptyAuthHybridStE, emptyAuthStE, emptyAuthSlotStE,
    ahsfHybrid, ahsfRecvCount, ahsfMkSaltCache, ahsfSlots, ahsfMk, ahsfMkSlots, ahsfUpd, assMk,
    ahsBase, ahsInitKemRecs, ahsRecvKemRecs, ahsIdealSessions, ahsMk, ahsUpd,
    asSecb, asHasWonAuth, asPrincipals, asSpkBundles, asOpkEntries, asSessions,
    asUsedSendSessions, asUsedRecvOPK, asUsedRecvNoOPK, asUsedKyberTriples,
    asSentOPKEvents, asSentNoOPKEvents, asRecvdOPKEvents, asRecvdNoOPKEvents,
    asRoCache, asRootRoCache, asAdvKeys, stMk, stUpd,
    peSecIKA0, peIkAPk, peSecIKAsign, peIkSignPk, peCorrupted, peMk, peUpd,
    sbSpkSk, sbSpkPk, sbPqspkSk, sbPqspkPk, sbMk, oeOpkSk, oeOpkPk, oeConsumed, oeMk, oeUpd,
    pkbIkB, pkbSpkId, pkbSpkB, pkbOpkB?, pkbPqspkId, pkbPqspkB,
    ipUEntry, ipPeer, ipFim, ipFresh, ipIdeal, ipMsgPlain, ipT3, ipKeys6, ipDrKey,
    ipRks4, ipSalt, ipPqMsg, ipAd, ipProv, ipRoC, ipRootC, hdMk, pmMk, seMk, ikrMk, iasMk,
    aNone, aInitPrin, aPk, aCorr, aBundle, aSendFresh, aSendUnfresh, encEC, encKEM,
    natEq, natLt, nat2Eq, nat3Eq, boolOr, isSomeE, optFst, optSnd, eLet2, v,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, _root_.ReductionDsl.Comp.letC,
    bindV, letV, caseOptV, caseSumV, mapMV, eLet, eCaseOpt, eCaseSum, eFind, eAny, eMap,
    litB, catB, bytesCons, widenB, takeKB, bytesLen, bytesBeq, bytesVarint,
    samplePrim, sampleChal, queryPrim,
    Expr.litUnit, Expr.litBool, Expr.litNat, Expr.noneE, Expr.someE, Expr.boolNot, Expr.boolAnd,
    Expr.boolOr, Expr.listNil, Expr.listCons, Expr.findBounded, Expr.anyBounded, Expr.mapBounded,
    Comp.iteC, Comp.caseOptC, Comp.caseSumC, Comp.mapBoundedM,
    AuthCoreKCost.size_liftPrimComp_hm, AuthCoreKCost.litSize_liftPrimComp_hm,
    Comp.size, Expr.size, AtomicLift.compLitSize, AtomicLift.exprLitSize, AtomicLift.pqOpLitSize,
    bits_firstMsgHdrLen,
    defaultMsgKeys_cipherKey_length, defaultMsgKeys_macKey_length, defaultMsgKeys_iv_length,
    List.length_nil, List.length_cons, List.length_replicate,
    Nat.add_zero, Nat.zero_add, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
  try dsimp only [_root_.SignalPqxdh.LegacyCosted.pqxdhOps, _root_.ReductionDsl.Ops.sum,
    _root_.SignalPqxdh.LegacyCosted.pqBytesOps, _root_.SignalPqxdh.LegacyCosted.pqU32Ops, Sum.elim]
  have : bits 0 = 1 := by decide
  have : bits 1 = 1 := by decide
  have : bits 8 = 4 := by decide
  have : bits 24 = 5 := by decide
  have : bits 32 = 6 := by decide
  have : bits 158 = 8 := by decide
  omega))

set_option linter.unusedSimpArgs false in
private theorem hmPostRunC_sizes (F : AuthKindFuels)
    {Δ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (jt : _root_.ReductionDsl.Var Δ .nat)
    (pre : _root_.ReductionDsl.Var Δ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmPreHTy)
    (sh : _root_.ReductionDsl.Var Δ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy) :
    (hmPostRunC F.K_on jt pre sh).size ≤ 2400 + 10 * bits F.K_on ∧
    AtomicLift.compLitSize (hmPostRunC F.K_on jt pre sh) ≤ 1000 :=
  ⟨by hm_post_sz, by hm_post_sz⟩

private theorem hmArmH_size_le (S : Setup) (F : AuthKindFuels)
    {arg : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (inner : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
      _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface
      [.prod (.prod hmStTy arg) _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy]
      (.prod (.prod authRespTy hmStTy) _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy))
    {S0 L0 : ℕ} (hs : inner.size ≤ S0) (hl : AtomicLift.compLitSize inner ≤ L0) :
    (hmArmH S F inner).size ≤ 10 * S0 + L0 + 4000 + 4 * bits (avlHeightCap F.K_cap) := by
  have hr1 : (fixedRoCacheE (.fst (.snd (.snd (.v0 : Expr pqAtomicOps
      [embedTy (.prod authRespTy hmStTy), embedTy arg, hmSRT, (authCodec S).Q] _))))).size ≤ 30 :=
    (by decide : (fixedRoCacheE (.fst (.snd (.snd (.v0 : Expr pqAtomicOps [embedTy (.prod authRespTy hmStTy)] _))))).size ≤ 30)
  have hr2 : (fixedRootRoCacheE (.fst (.snd (.snd (.v0 : Expr pqAtomicOps
      [embedTy (.prod authRespTy hmStTy), embedTy arg, hmSRT, (authCodec S).Q] _))))).size ≤ 30 :=
    (by decide : (fixedRootRoCacheE (.fst (.snd (.snd (.v0 : Expr pqAtomicOps [embedTy (.prod authRespTy hmStTy)] _))))).size ≤ 30)
  unfold hmArmH
  rw [shadowBindC_size, liftPrfHmac1_eq]
  simp only [Comp.size]
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add (AuthCoreKCost.liftPrfHmac1_size_le inner _)
    (Nat.add_le_add_right (Nat.add_le_add_right
      (AuthCoreKCostBase.syncRoBothC_size_le F.K_cap _ _ _) _) 1)) 23) ?_
  simp only [Expr.size, Expr.v0, Expr.v1, Expr.v2] at hr1 hr2 ⊢; omega

private theorem hmSendInner_size_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (hmSendInner S F opk).size ≤ 17600 + 50 * bits F.K_on + 10 * bits F.K_ro := by
  dsimp only [hmSendInner, letV, bindV]
  refine le_trans (AuthCoreKCost.letC_size_step _ _ (AuthCoreKCost.letC_size_step _ _
    (AuthCoreKCost.letC_size_step _ _ (AuthCoreKCost.letC_size_step _ _
      (AuthCoreKCost.letC_size_step _ _ (AuthCoreKCost.letC_size_step _ _
        (by simp only [Comp.size, AuthCoreKCost.size_liftPrimComp_hm]
            exact Nat.add_le_add_right (Nat.add_le_add
              (hmSendKC_size_le S F.K_on F.K_ro opk _ _ _ _ _) (hmPostRunC_sizes F _ _ _).1) 1))))))) ?_
  simp only [v, Expr.size]; omega

private theorem hmRecvInner_size_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (hmRecvInner S F opk).size ≤ 18600 + 50 * bits F.K_on + 10 * bits F.K_ro := by
  dsimp only [hmRecvInner, letV, bindV]
  refine le_trans (AuthCoreKCost.letC_size_step _ _ (AuthCoreKCost.letC_size_step _ _
    (AuthCoreKCost.letC_size_step _ _ (AuthCoreKCost.letC_size_step _ _
      (AuthCoreKCost.letC_size_step _ _ (AuthCoreKCost.letC_size_step _ _
        (by simp only [Comp.size, AuthCoreKCost.size_liftPrimComp_hm]
            exact Nat.add_le_add_right (Nat.add_le_add
              (hmRecvKC_size_le S F.K_on F.K_ro opk _ _ _ _ _) (hmPostRunC_sizes F _ _ _).1) 1))))))) ?_
  simp only [v, Expr.size]; omega

private theorem hmSendInner_litSize_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    AtomicLift.compLitSize (hmSendInner S F opk) ≤ 6100 := by
  dsimp only [hmSendInner, letV, bindV]
  refine le_trans (AuthCoreKCost.letC_litSize_step _ _ (AuthCoreKCost.letC_litSize_step _ _
    (AuthCoreKCost.letC_litSize_step _ _ (AuthCoreKCost.letC_litSize_step _ _
      (AuthCoreKCost.letC_litSize_step _ _ (AuthCoreKCost.letC_litSize_step _ _
        (by simp only [AtomicLift.compLitSize, AuthCoreKCost.litSize_liftPrimComp_hm]
            exact Nat.add_le_add (hmSendKC_litSize_le S F.K_on F.K_ro opk _ _ _ _ _)
              (hmPostRunC_sizes F _ _ _).2))))))) ?_
  simp only [v, AtomicLift.exprLitSize]; omega

private theorem hmRecvInner_litSize_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    AtomicLift.compLitSize (hmRecvInner S F opk) ≤ 6100 := by
  dsimp only [hmRecvInner, letV, bindV]
  refine le_trans (AuthCoreKCost.letC_litSize_step _ _ (AuthCoreKCost.letC_litSize_step _ _
    (AuthCoreKCost.letC_litSize_step _ _ (AuthCoreKCost.letC_litSize_step _ _
      (AuthCoreKCost.letC_litSize_step _ _ (AuthCoreKCost.letC_litSize_step _ _
        (by simp only [AtomicLift.compLitSize, AuthCoreKCost.litSize_liftPrimComp_hm]
            exact Nat.add_le_add (hmRecvKC_litSize_le S F.K_on F.K_ro opk _ _ _ _ _)
              (hmPostRunC_sizes F _ _ _).2))))))) ?_
  simp only [v, AtomicLift.exprLitSize]; omega

private theorem hmSendArmH_size_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (hmArmH S F (hmSendInner S F opk)).size ≤
      200000 + 500 * bits F.K_on + 100 * bits F.K_ro + 4 * bits (avlHeightCap F.K_cap) :=
  le_trans (hmArmH_size_le S F _ (hmSendInner_size_le S F opk) (hmSendInner_litSize_le S F opk))
    (by omega)

private theorem hmRecvArmH_size_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (hmArmH S F (hmRecvInner S F opk)).size ≤
      200000 + 500 * bits F.K_on + 100 * bits F.K_ro + 4 * bits (avlHeightCap F.K_cap) :=
  le_trans (hmArmH_size_le S F _ (hmRecvInner_size_le S F opk) (hmRecvInner_litSize_le S F opk))
    (by omega)

theorem prfHmac1KeyKindProgH_size_le (S : Setup) (b : QueryBudget) :
    (prfHmac1KeyKindProgH S b).size ≤
      reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) := by
  let F := AuthKindFuels.ofBudget S b
  rcases AuthCoreKCost.ofBudget_size_bits S b with ⟨hbOn, hbRo, _, _, _, _, hbAvl⟩
  obtain ⟨hInit, hFin, hB1_0, hB2_0, hB3_0, hB4_0, hB12_0, hRo_0, hRoR_0⟩ :=
    AuthCoreKCost.hmShared_size_le S b F
  have haSz : (aNoneAtomicE (Γ := [.unit, hmSRT, (authCodec S).Q])).size ≤ 30 :=
    (by decide : (aNoneAtomicE (Γ := [])).size ≤ 30)
  have hNone := shArm_size_le' (k := 40) (m := (Comp.ret (.pair aNoneAtomicE .v1) :
      Comp pqAtomicOps pqPrfHmacIface [.unit, hmSRT, (authCodec S).Q] (.prod (authCodec S).R hmSRT)))
    (by simp only [Comp.size]
        refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add haSz (le_refl _)) 1) 1) ?_
        simp only [Expr.size, Expr.v1]; omega)
  have hHandle : (prfHmacKindHandleC S F).size ≤
      920000 + 2500 * bits F.K_on + 400 * bits F.K_ro + 20 * bits (avlHeightCap F.K_cap) := by
    unfold prfHmacKindHandleC; dsimp only
    rw [hmBaseArmC_eq, hmRebuildE_eq]
    exact AuthCoreKCost.dispatchAuthQ_size_of_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ (b0 := 1) (by rfl)
      (shArm_size_le' hB1_0) (shArm_size_le' hB2_0) (shArm_size_le' hB3_0) (shArm_size_le' hB4_0)
      (hmSendArmH_size_le S F true) (hmSendArmH_size_le S F false)
      (hmRecvArmH_size_le S F true) (hmRecvArmH_size_le S F false)
      (shArm_size_le' hRo_0) (shArm_size_le' hRoR_0) hNone (shArm_size_le' hB12_0) (by omega)
  have hB : reductionSizeBudget = 2 ^ 24 := rfl
  unfold prfHmac1KeyKindProgH _root_.ReductionDsl.CostedReduction.size
  dsimp only [F] at hFin hHandle ⊢
  rw [hB, shadowInitC_size, shadowFstC_size, prfHmacKindInitC_eq, prfHmacKindFinishC_eq]
  simp only [Expr.size]; omega

end HmSize

end PrfHmacBounds

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostH
