/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendH -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendCost -- proof-setup: allow-public-import
public import Computational.Specifications.Pqxdh.Security.BoundsNative -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseHCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapHCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfCost
import Computational.Proofs.SignalPqxdh.AtomicLift

/-!
# Cost, Query, and Size Bounds for Hoisted `ckSend` and `mkSend` (`AuthM5KSendHCost`)

Exports step-cost, `stepCostBudgetRAM`, `primQueryBudget`, and `reductionSizeBudget` bounds for
both hoisted send-side PRF reductions `prfCkSend1KeyKindProgH` and `prfMkSend1KeyKindProgH`,
plus the per-arm RO cost bounds consumed by `SplitCost1Cert` and `PqMFAuthM5Prf*`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendHCost

open _root_.SignalPqxdh (Setup QueryBudget authMaxMsgLen authMaxWireLen)
open _root_.SignalPqxdh.Costed (authCodec pqAuthPrimIface pqPrfMkIface)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface msgKeyPrfOracle PTag PSamp B
  chalIfacePrimQueryWeight)
open _root_.SignalPqxdh.Security (
  stepCostBudget stepCostBudgetRAM primQueryBudget
  authPrimIfacePrimQueryWeight authChalIfacePrimQueryWeight samplerZeroQueryWeight)
open _root_.ReductionDsl (Ty Var Expr Comp Iface CostedReduction pqAtomicSig pqAtomicOps PB bits
  bits_mono reductionSizeBudget)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  AtomicIface embedTy mapExpr mapComp tlAuthPrim tlPrfMk aiAuthPrim aiPrfMk
  tlAuthPrim_primW tlPrfMk_primW tlAuthPrim_sizeLe tlPrfMk_sizeLe
  mapComp_cost_two_mul_le mapComp_queries_le mapComp_size_le
  exprLitSize compLitSize pqOpLitSize
  atomicSize_le_budget sampR64W r64W)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (
  avlHeightCap)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels roBothAvlTy emptyRoBothAvlE aNoneAtomicE
  authQueryAtomicTy authSendQAtomicTy authRecvQAtomicTy authRespAtomicTy)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase (
  dispatchAuthQ_cost_le dispatchAuthQ_queries_le dispatchAuthQ_size_le
  syncRoBothC_cost_le syncRoBothC_queries_zero syncRoBothC_size_le)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCost (
  ofBudget_bits_K_cap_le)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapHCost (
  shadowArmC_cost shadowArmC_size shadowArmC_queries
  shadowFstC_cost shadowFstC_size shadowFstC_queries
  shadowInitC_cost shadowInitC_size shadowInitC_queries
  shadowBindC_cost shadowBindC_size shadowBindC_queries)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (
  PT Ext v bindV letV caseOptV eLet eCaseOpt eCaseSum eFind
  litB bytesBeq natEq nat2Eq natLt isSomeE sameSaltKeyE saltBytesE takeKB catB
  samplePrim sampleChal queryPrim queryDeriveMk liftPrimComp primW primWS mkPrimW
  sessionIdTy msgKeysTy authRespTy idealAuthSessionTy preKeyBundleTy sendQTy recvQTy idealShadowTy
  peIkAPk pkbIkB pkbOpkB? pkmPqRatchetMsg pkmAeadCt
  iasSid iasSpqrSalt? iasDrKey iasRk1 iasCk1_1 iasMkSeed iasMsgKeys
  asRoCache asRootRoCache ahsBase ahsMk emptyAuthHybridStE emptyAuthStE stMk aNone
  firstMsgADE bits_0 bits_1 authMaxMsgLen_val authMaxWireLen_val
  cost_samplePrim cost_sampleChal cost_queryPrim cost_queryDeriveMk cost_letC cost_liftPrimComp
  firstMsgADE_cost sidEq_cost sameSaltKeyE_cost saltBytesE_cost queries_letC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (
  authM5StateTy RSM5 m5Hyb m5Base m5Irc m5Mkc m5Upd emptyAuthM5StateE
  preparedM5SendTy pmsSid pmsUEntry pmsIsIdeal pmsBundle pmsEphAPk pmsSpqrCoins
  pmsDrKey pmsCk1_0 pmsMsgPlain
  preparedM5RecvTy m5RecvSchedResTy pmrAd pmrMsg pmrMatched? pmrSameEph pmrHstDec pmrTag
  m5RoCacheE m5RootRoCacheE liftM5Comp1 liftM5PrimChal1
  m5InitPrin1KeyB m5CorruptB m5GenSpkB m5GenOpkB m5RegisterB
  finishAuthM5RecvKC evalRecvScheduleG3_7KC finalizeAuthM5ClosedKC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseCost (
  liftPrimComp_size liftPrimComp_litSize liftPrimComp_queries
  liftM5Comp1_cost_two_mul_le liftM5Comp1_size_le liftM5Comp1_queries_le
  liftM5PrimChal1_cost_two_mul_le liftM5PrimChal1_size_le liftM5PrimChal1_queries_le
  m5RoCacheE_cost m5RootRoCacheE_cost m5RoCacheE_size m5RootRoCacheE_size
  roM5ShadowArmC_queries_zero roM5ShadowArmC_cost_le roM5ShadowArmC_size_le
  roRootM5ShadowArmC_queries_zero roRootM5ShadowArmC_cost_le roRootM5ShadowArmC_size_le
  syncM5ShadowRespC_queries_zero syncM5ShadowRespC_cost_le syncM5ShadowRespC_size_le
  m5InitPrin1KeyB_cost_le m5InitPrin1KeyB_r64_eq m5InitPrin1KeyB_prim_le m5InitPrin1KeyB_size_le
  m5CorruptB_cost_le m5CorruptB_r64_eq m5CorruptB_prim_eq m5CorruptB_size_le
  m5GenSpkB_cost_le m5GenSpkB_r64_le m5GenSpkB_prim_le m5GenSpkB_size_le
  m5GenOpkB_cost_le m5GenOpkB_r64_eq m5GenOpkB_prim_le m5GenOpkB_size_le
  m5RegisterB_cost_le m5RegisterB_r64_eq m5RegisterB_prim_le m5RegisterB_size_le
  m5PersistPreparedSendE_cost m5PersistPreparedSendE_size_le
  evalMkSaltCacheKC_cost_le evalMkSaltCacheKC_r64_eq evalMkSaltCacheKC_prim_eq evalMkSaltCacheKC_size_le
  evalRecvScheduleG3_7KC_cost_le evalRecvScheduleG3_7KC_r64_eq evalRecvScheduleG3_7KC_prim_le
  evalRecvScheduleG3_7KC_size_le
  finishAuthM5RecvKC_cost_le finishAuthM5RecvKC_r64_eq finishAuthM5RecvKC_prim_le
  finishAuthM5RecvKC_size_le
  finalizeAuthM5ClosedKC_cost_le finalizeAuthM5ClosedKC_r64_eq finalizeAuthM5ClosedKC_prim_le
  finalizeAuthM5ClosedKC_size_le)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH (shA)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseHCost (
  prepareAuthM5SendHC_cost_le prepareAuthM5SendHC_r64_eq prepareAuthM5SendHC_prim_le
  prepareAuthM5SendHC_size_le
  finishAuthM5SendNoPHC_cost_le finishAuthM5SendNoPHC_r64_eq finishAuthM5SendNoPHC_prim_le
  finishAuthM5SendNoPHC_size_le
  prepareAuthM5RecvHC_cost_le prepareAuthM5RecvHC_r64_eq prepareAuthM5RecvHC_prim_le
  prepareAuthM5RecvHC_size_le)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend (
  ckSendStTy ckSendShadowStTy ckStMk ckStSecb ckStIdx ckStCount ckStChal ckStMst
  ckAtomMstE ckAtomRebuildShadowE
  sampleCkSendKC ckSendInitDslK ckSendKindInitC syncCkSendShadowRespC ckSendBaseArmC
  ckSendArm_roQuery ckSendArm_roRootQuery ckSendKindFinishC
  slotOfSidTy mkSendStTy mkSendShadowStTy mkStMk mkStSecb mkStIdx mkStCount mkStSlots mkStMst
  mkAtomMstE mkAtomRebuildShadowE
  sampleCkG3_7KC sampleMkSendChalKC evalTypeAMkChalKC evalTypeARecvMkChalKC
  evalRecvScheduleMkChalKC mkSendInitDslK mkSendKindInitC syncMkSendShadowRespC mkSendBaseArmC
  mkSendArm_roQuery mkSendArm_roRootQuery mkSendKindFinishC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendCost (
  emptyRoBothAvlE_size_le emptyRoBothAvlE_cost_le aNoneAtomicE_cost_le aNoneAtomicE_size_le
  bits_le_bits_stepCostBudget ofBudget_size_bits_m5 stepCostBudget_ge_lead bits_min_send_le_log_sess
  firstMsgADE_size_le
  sampleCkSendKC_cost_le sampleCkSendKC_r64_eq sampleCkSendKC_prim_le sampleCkSendKC_size_le
  ckSendKindInitC_bounds syncCkSendShadowRespC_bounds ckSendArm_ro_bounds ckSendKindFinishC_bounds
  mapComp_tlPrfMk_cost_le mapComp_tlPrfMk_queries_le mapComp_tlPrfMk_size_le
  liftM5Comp1_tlPrfMk_cost_le liftM5Comp1_tlPrfMk_queries_le liftM5Comp1_tlPrfMk_size_le
  liftM5PrimChal1_tlPrfMk_cost_le liftM5PrimChal1_tlPrfMk_queries_le liftM5PrimChal1_tlPrfMk_size_le
  sampleCkG3_7KC_bounds sampleMkSendChalKC_bounds
  evalTypeAMkChalKC_bounds evalRecvScheduleMkChalKC_bounds
  mkSendKindInitC_bounds syncMkSendShadowRespC_bounds mkSendArm_ro_bounds mkSendKindFinishC_bounds)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendH (
  ckSendShadowStHTy finishPreparedSendCkHC ckSendLegSendHC ckSendLegRecvHC
  ckSendArm_sendH ckSendArm_recvH ckSendKindInitCH ckSendKindHandleCH ckSendKindFinishCH
  prfCkSend1KeyKindProgH
  mkSendShadowStHTy finishPreparedSendMkChalHC mkSendLegSendHC mkSendLegRecvHC
  mkSendArm_sendH mkSendArm_recvH mkSendKindInitCH mkSendKindHandleCH mkSendKindFinishCH
  prfMkSend1KeyKindProgH)

/-! ## Section 0: Shared Helper Lemmas -/

private theorem shadowArmC_cost_le_of {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {arg s0 sh out : Ty pqAtomicSig} {Γ₀ : List (Ty pqAtomicSig)}
    (a : Comp pqAtomicOps I (arg :: s0 :: Γ₀) (.prod out s0)) {B : ℕ} (ha : a.cost ≤ B) :
    (AuthShadowWrapH.shadowArmC (sh := sh) a).cost ≤ B + 20 := by
  rw [shadowArmC_cost]; omega

private theorem shadowArmC_queries_le_of {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {arg s0 sh out : Ty pqAtomicSig} {Γ₀ : List (Ty pqAtomicSig)}
    (a : Comp pqAtomicOps I (arg :: s0 :: Γ₀) (.prod out s0))
    (wq : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) {Q : ℕ} (ha : a.queries wq ws ≤ Q) :
    (AuthShadowWrapH.shadowArmC (sh := sh) a).queries wq ws ≤ Q := by
  rw [shadowArmC_queries]; exact ha

private theorem shadowArmC_size_le_of {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {arg s0 sh out : Ty pqAtomicSig} {Γ₀ : List (Ty pqAtomicSig)}
    (a : Comp pqAtomicOps I (arg :: s0 :: Γ₀) (.prod out s0)) {Sz : ℕ} (ha : a.size ≤ Sz) :
    (AuthShadowWrapH.shadowArmC (sh := sh) a).size ≤ Sz + 20 := by
  rw [shadowArmC_size]; omega

private theorem shadowBindC_cost_le_of {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {arg s0 sh out mid : Ty pqAtomicSig} {Γ₀ : List (Ty pqAtomicSig)}
    (c1 : Comp pqAtomicOps I (arg :: s0 :: sh :: Γ₀) (.prod mid sh))
    (c2 : Comp pqAtomicOps I (mid :: arg :: s0 :: Γ₀) (.prod out s0))
    {B1 B2 : ℕ} (h1 : c1.cost ≤ B1) (h2 : c2.cost ≤ B2) :
    (AuthShadowWrapH.shadowBindC c1 c2).cost ≤ B1 + B2 + 24 := by
  rw [shadowBindC_cost]; omega

private theorem shadowBindC_queries_le_of {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {arg s0 sh out mid : Ty pqAtomicSig} {Γ₀ : List (Ty pqAtomicSig)}
    (c1 : Comp pqAtomicOps I (arg :: s0 :: sh :: Γ₀) (.prod mid sh))
    (c2 : Comp pqAtomicOps I (mid :: arg :: s0 :: Γ₀) (.prod out s0))
    (wq : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) {Q1 Q2 : ℕ}
    (h1 : c1.queries wq ws ≤ Q1) (h2 : c2.queries wq ws ≤ Q2) :
    (AuthShadowWrapH.shadowBindC c1 c2).queries wq ws ≤ Q1 + Q2 := by
  rw [shadowBindC_queries]; omega

private theorem shadowBindC_size_le_of {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {arg s0 sh out mid : Ty pqAtomicSig} {Γ₀ : List (Ty pqAtomicSig)}
    (c1 : Comp pqAtomicOps I (arg :: s0 :: sh :: Γ₀) (.prod mid sh))
    (c2 : Comp pqAtomicOps I (mid :: arg :: s0 :: Γ₀) (.prod out s0))
    {S1 S2 : ℕ} (h1 : c1.size ≤ S1) (h2 : c2.size ≤ S2) :
    (AuthShadowWrapH.shadowBindC c1 c2).size ≤ S1 + S2 + 24 := by
  rw [shadowBindC_size]; omega

private theorem dispatchAuthQ_size_le_of_arms {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {out : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (qE : Expr pqAtomicOps Γ AuthCoreK.authQueryAtomicTy)
    (a1 a2 : Comp pqAtomicOps I (.nat :: Γ) out)
    (a3 : Comp pqAtomicOps I (.prod .nat .nat :: Γ) out)
    (a4 : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: Γ) out)
    (a5 a6 : Comp pqAtomicOps I (AuthCoreK.authSendQAtomicTy :: Γ) out)
    (a7 a8 : Comp pqAtomicOps I (AuthCoreK.authRecvQAtomicTy :: Γ) out)
    (a9 : Comp pqAtomicOps I (PB 192 :: Γ) out)
    (a10 : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: Γ) out)
    (a11 : Comp pqAtomicOps I (.unit :: Γ) out)
    (a12 : Comp pqAtomicOps I (PB 32 :: Γ) out)
    {b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 : ℕ}
    (h1 : a1.size ≤ b1) (h2 : a2.size ≤ b2) (h3 : a3.size ≤ b3) (h4 : a4.size ≤ b4)
    (h5 : a5.size ≤ b5) (h6 : a6.size ≤ b6) (h7 : a7.size ≤ b7) (h8 : a8.size ≤ b8)
    (h9 : a9.size ≤ b9) (h10 : a10.size ≤ b10) (h11 : a11.size ≤ b11) (h12 : a12.size ≤ b12) :
    (AuthCoreK.dispatchAuthQ qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12).size ≤
      qE.size + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9 + b10 + b11 + b12 + 21 := by
  have hd := dispatchAuthQ_size_le qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  omega

private theorem mkPrimW_eq : mkPrimW = chalIfacePrimQueryWeight := by
  funext g; cases g <;> rfl
private theorem queries_mkPrimW_eq {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Γ t) :
    c.queries chalIfacePrimQueryWeight (fun _ => 0) = c.queries mkPrimW primWS := by
  rw [← mkPrimW_eq]; rfl

private theorem liftPrimComp_queries_r64_mk {Γ : List PT} {τ : PT}
    (c : Comp pqxdhOps pqPrimIface Γ τ) :
    @Comp.queries _ _ _ _ _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface
      (fun _ => 0) (sampR64W (I := _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface) rfl) Γ τ
      (liftPrimComp (C := _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle) c) =
    c.queries (fun _ => 0) (sampR64W rfl) :=
  liftPrimComp_queries (C := _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle) _ _ c

private theorem liftPrimComp_queries_mkPrim_mk {Γ : List PT} {τ : PT}
    (c : Comp pqxdhOps pqPrimIface Γ τ) :
    @Comp.queries _ _ _ _ _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface
      mkPrimW primWS Γ τ
      (liftPrimComp (C := _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle) c) =
    c.queries primW primWS :=
  liftPrimComp_queries (C := _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle) _ _ c

private theorem liftPrimComp_size_mk {Γ : List PT} {τ : PT}
    (c : Comp pqxdhOps pqPrimIface Γ τ) :
    @Comp.size _ _ _ _ _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Γ τ
      (liftPrimComp (C := _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle) c) =
    c.size :=
  liftPrimComp_size (C := _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle) c

private theorem liftPrimComp_litSize_mk {Γ : List PT} {τ : PT}
    (c : Comp pqxdhOps pqPrimIface Γ τ) :
    @compLitSize _ _ _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Γ τ
      (liftPrimComp (C := _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle) c) =
    compLitSize c :=
  liftPrimComp_litSize (C := _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle) c

/-! ## Section 1: Hoisted `ckSend` (`prfCkSend1KeyKindProgH`) Bounds -/

section CkSendHBounds

private theorem sampleCkSendKC_bounds {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (idx : Var Γ₁ .nat) (sc : Var Γ₂ .nat) (chalP : Var Γ₃ (.prod (B 32) (B 32)))
    (p : Var Γ₄ preparedM5SendTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (sampleCkSendKC idx sc chalP p (Δ := Δ)).cost ≤ 600 ∧
    (sampleCkSendKC idx sc chalP p (Δ := Δ)).queries (fun _ => 0) (sampR64W rfl) = 0 ∧
    (sampleCkSendKC idx sc chalP p (Δ := Δ)).queries primW primWS ≤ 2 ∧
    (sampleCkSendKC idx sc chalP p (Δ := Δ)).size ≤ 120 ∧
    compLitSize (sampleCkSendKC idx sc chalP p (Δ := Δ)) = 0 :=
  ⟨sampleCkSendKC_cost_le idx sc chalP p, sampleCkSendKC_r64_eq idx sc chalP p,
    sampleCkSendKC_prim_le idx sc chalP p, (sampleCkSendKC_size_le idx sc chalP p).1,
    (sampleCkSendKC_size_le idx sc chalP p).2⟩

private theorem finishPreparedSendCkHC_bounds {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (ckPair : Var Γ₂ (.prod (B 32) (B 32)))
    (mst : Var Γ₃ authM5StateTy) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (finishPreparedSendCkHC p ckPair mst sh (Δ := Δ)).cost ≤ 79500 ∧
    (finishPreparedSendCkHC p ckPair mst sh (Δ := Δ)).queries (fun _ => 0) (sampR64W rfl) = 0 ∧
    (finishPreparedSendCkHC p ckPair mst sh (Δ := Δ)).queries primW primWS ≤ 6 ∧
    (finishPreparedSendCkHC p ckPair mst sh (Δ := Δ)).size ≤ 3300 ∧
    compLitSize (finishPreparedSendCkHC p ckPair mst sh (Δ := Δ)) ≤ 50 := by
  let Γsp? : List PT := (PTag.spqrInitSend 1024 authMaxWireLen).cod :: Δ
  let Γsp : List PT := .prod (B 1024) (.prod (.opt (B 32)) (B authMaxWireLen)) :: Γsp?
  let Γsalt : List PT := .opt (B 32) :: Γsp
  let Γpq : List PT := B authMaxWireLen :: Γsalt
  let Γmk : List PT := (PTag.deriveMsgKeys 32).cod :: Γpq
  let Γad : List PT := B 8318 :: Γmk
  let Γct : List PT := (PTag.aeadEnc 8318 authMaxMsgLen authMaxWireLen).cod :: Γad
  let saltV : Var Γsalt (.opt (B 32)) := .zero
  let pqV : Var Γpq (B authMaxWireLen) := .zero
  let mkV : Var Γmk (PTag.deriveMsgKeys 32).cod := .zero
  let adV : Var Γad (B 8318) := .zero
  let ctV : Var Γct (PTag.aeadEnc 8318 authMaxMsgLen authMaxWireLen).cod := .zero
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h1 := m5PersistPreparedSendE_cost (Γ := Γsp?) (v mst) (v p)
    have h2 := finishAuthM5SendNoPHC_cost_le (Γ := Γct) (v p) (.fst (v ckPair)) (.snd (v ckPair))
      (v saltV) (v pqV) (v mkV) (v adV) (v ctV) (pmsMsgPlain (v p)) (v mst) (v sh)
    dsimp only [Γsp?, Γsp, Γsalt, Γpq, Γmk, Γad, Γct, saltV, pqV, mkV, adV, ctV] at h1 h2
    simp only [finishPreparedSendCkHC, letV, bindV, caseOptV, cost_letC, cost_queryPrim,
      firstMsgADE_cost, aNone, pmsDrKey, pmsSpqrCoins, pmsUEntry, pmsBundle, pmsEphAPk, pmsMsgPlain,
      peIkAPk, pkbIkB, _root_.SignalPqxdh.LegacyCosted.Ty.wd,
      v, Ext.wk, Comp.cost, Expr.cost, PNat.val_ofNat, authMaxMsgLen_val, authMaxWireLen_val]
      at h1 h2 ⊢
    omega
  · simp [finishPreparedSendCkHC, letV, bindV, caseOptV, queryPrim, queries_letC, Comp.queries,
      finishAuthM5SendNoPHC_r64_eq]
  · have h2 := finishAuthM5SendNoPHC_prim_le (Γ := Γct) (v p) (.fst (v ckPair)) (.snd (v ckPair))
      (v saltV) (v pqV) (v mkV) (v adV) (v ctV) (pmsMsgPlain (v p)) (v mst) (v sh)
    dsimp only [Γsp?, Γsp, Γsalt, Γpq, Γmk, Γad, Γct, saltV, pqV, mkV, adV, ctV] at h2
    simp only [finishPreparedSendCkHC, letV, bindV, caseOptV, queryPrim, queries_letC,
      Comp.queries, primW] at h2 ⊢
    omega
  · have h1 := (m5PersistPreparedSendE_size_le (Γ := Γsp?) (v mst) (v p)).1
    have h2 := (finishAuthM5SendNoPHC_size_le (Γ := Γct) (v p) (.fst (v ckPair)) (.snd (v ckPair))
      (v saltV) (v pqV) (v mkV) (v adV) (v ctV) (pmsMsgPlain (v p)) (v mst) (v sh)).1
    have hAd := (firstMsgADE_size_le (Γ := Γmk) (peIkAPk (pmsUEntry (v p))) (pkbIkB (pmsBundle (v p)))
      (pmsEphAPk (v p)) (v pqV)).1
    dsimp only [Γsp?, Γsp, Γsalt, Γpq, Γmk, Γad, Γct, saltV, pqV, mkV, adV, ctV] at h1 h2 hAd
    simp only [finishPreparedSendCkHC, letV, bindV, caseOptV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      queryPrim, aNone, pmsDrKey, pmsSpqrCoins, pmsUEntry, pmsBundle, pmsEphAPk, pmsMsgPlain,
      peIkAPk, pkbIkB, v, Ext.wk, Comp.size, Expr.size] at h1 h2 hAd ⊢
    omega
  · have h1 := (m5PersistPreparedSendE_size_le (Γ := Γsp?) (v mst) (v p)).2
    have h2 := (finishAuthM5SendNoPHC_size_le (Γ := Γct) (v p) (.fst (v ckPair)) (.snd (v ckPair))
      (v saltV) (v pqV) (v mkV) (v adV) (v ctV) (pmsMsgPlain (v p)) (v mst) (v sh)).2
    have hAd := (firstMsgADE_size_le (Γ := Γmk) (peIkAPk (pmsUEntry (v p))) (pkbIkB (pmsBundle (v p)))
      (pmsEphAPk (v p)) (v pqV)).2
    dsimp only [Γsp?, Γsp, Γsalt, Γpq, Γmk, Γad, Γct, saltV, pqV, mkV, adV, ctV] at h1 h2 hAd
    simp only [finishPreparedSendCkHC, letV, bindV, caseOptV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      queryPrim, aNone, pmsDrKey, pmsSpqrCoins, pmsUEntry, pmsBundle, pmsEphAPk, pmsMsgPlain,
      peIkAPk, pkbIkB, v, Ext.wk, compLitSize, exprLitSize] at h1 h2 hAd ⊢
    omega

private theorem ckSendLegSendHC_bounds (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    (ckSendLegSendHC S K_on K_ro opk).cost ≤
      117000 + K_on * 3600 + min K_on S.N_dh * 1400 + K_ro * 550 ∧
    (ckSendLegSendHC S K_on K_ro opk).queries (fun _ => 0) (sampR64W rfl) = 0 ∧
    (ckSendLegSendHC S K_on K_ro opk).queries primW primWS ≤ min K_on S.N_dh * 9 + 33 ∧
    (ckSendLegSendHC S K_on K_ro opk).size ≤
      5100 + 8 * bits K_on + 12 * bits (min K_on S.N_dh) + 2 * bits K_ro ∧
    compLitSize (ckSendLegSendHC S K_on K_ro opk) ≤ 180 := by
  let Γ0 : List PT := [.prod (.prod ckSendStTy sendQTy) idealShadowTy]
  let Γs : List PT := ckSendStTy :: Γ0
  let Γx : List PT := sendQTy :: Γs
  let Γsh : List PT := idealShadowTy :: Γx
  let Γsecb : List PT := .bool :: Γsh
  let Γidx : List PT := .nat :: Γsecb
  let Γsc : List PT := .nat :: Γidx
  let Γchal : List PT := .prod (B 32) (B 32) :: Γsc
  let Γmst : List PT := authM5StateTy :: Γchal
  let Γsc' : List PT := .nat :: Γmst
  let ΓsInc : List PT := ckSendStTy :: Γsc'
  let Γbu : List PT := preKeyBundleTy :: ΓsInc
  let Γp? : List PT := .opt preparedM5SendTy :: Γbu
  let Γp : List PT := preparedM5SendTy :: Γp?
  let Γck : List PT := .prod (B 32) (B 32) :: Γp
  let xV : Var Γx sendQTy := .zero
  let shV : Var Γsh idealShadowTy := .zero
  let idxV : Var Γidx .nat := .zero
  let scV : Var Γsc .nat := .zero
  let chalV : Var Γchal (.prod (B 32) (B 32)) := .zero
  let mstV : Var Γmst authM5StateTy := .zero
  let pV : Var Γp preparedM5SendTy := .zero
  let ckV : Var Γck (.prod (B 32) (B 32)) := .zero
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hP := prepareAuthM5SendHC_cost_le true S K_on K_ro opk (.bool false) (Δ := Γbu) mstV xV
    have hS := (sampleCkSendKC_bounds (Δ := Γp) idxV scV chalV pV).1
    have hF := (finishPreparedSendCkHC_bounds (Δ := Γck) pV ckV mstV shV).1
    dsimp only [Γ0, Γs, Γx, Γsh, Γsecb, Γidx, Γsc, Γchal, Γmst, Γsc', ΓsInc, Γbu, Γp?, Γp, Γck,
      xV, shV, idxV, scV, chalV, mstV, pV, ckV] at hP hS hF
    cases opk <;>
      (simp only [ckSendLegSendHC, letV, bindV, caseOptV, cost_letC,
        ckStSecb, ckStIdx, ckStCount, ckStChal, ckStMst, ckStMk, isSomeE, pkbOpkB?, aNone,
        Bool.false_eq_true, ↓reduceIte, v, Ext.wk, Comp.cost, Expr.cost, bits_1] at hP ⊢; omega)
  · cases opk <;>
      simp [ckSendLegSendHC, letV, bindV, caseOptV, queries_letC, Comp.queries,
        prepareAuthM5SendHC_r64_eq, (sampleCkSendKC_bounds _ _ _ _).2.1,
        (finishPreparedSendCkHC_bounds _ _ _ _).2.1]
  · have hP := prepareAuthM5SendHC_prim_le true S K_on K_ro opk (.bool false) (Δ := Γbu) mstV xV
    have hS := (sampleCkSendKC_bounds (Δ := Γp) idxV scV chalV pV).2.2.1
    have hF := (finishPreparedSendCkHC_bounds (Δ := Γck) pV ckV mstV shV).2.2.1
    dsimp only [Γ0, Γs, Γx, Γsh, Γsecb, Γidx, Γsc, Γchal, Γmst, Γsc', ΓsInc, Γbu, Γp?, Γp, Γck,
      xV, shV, idxV, scV, chalV, mstV, pV, ckV] at hP hS hF
    cases opk <;>
      (simp only [ckSendLegSendHC, letV, bindV, caseOptV, queries_letC, Comp.queries]; omega)
  · have hP := (prepareAuthM5SendHC_size_le true S K_on K_ro opk (.bool false) (Δ := Γbu) mstV xV).1
    have hS := (sampleCkSendKC_bounds (Δ := Γp) idxV scV chalV pV).2.2.2.1
    have hF := (finishPreparedSendCkHC_bounds (Δ := Γck) pV ckV mstV shV).2.2.2.1
    dsimp only [Γ0, Γs, Γx, Γsh, Γsecb, Γidx, Γsc, Γchal, Γmst, Γsc', ΓsInc, Γbu, Γp?, Γp, Γck,
      xV, shV, idxV, scV, chalV, mstV, pV, ckV] at hP hS hF
    cases opk <;>
      (simp only [ckSendLegSendHC, letV, bindV, caseOptV,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
        ckStSecb, ckStIdx, ckStCount, ckStChal, ckStMst, ckStMk, isSomeE, pkbOpkB?, aNone,
        Bool.false_eq_true, ↓reduceIte, v, Ext.wk, Comp.size, Expr.size, bits_1] at hP ⊢; omega)
  · have hP := (prepareAuthM5SendHC_size_le true S K_on K_ro opk (.bool false) (Δ := Γbu) mstV xV).2
    have hS := (sampleCkSendKC_bounds (Δ := Γp) idxV scV chalV pV).2.2.2.2
    have hF := (finishPreparedSendCkHC_bounds (Δ := Γck) pV ckV mstV shV).2.2.2.2
    dsimp only [Γ0, Γs, Γx, Γsh, Γsecb, Γidx, Γsc, Γchal, Γmst, Γsc', ΓsInc, Γbu, Γp?, Γp, Γck,
      xV, shV, idxV, scV, chalV, mstV, pV, ckV] at hP hS hF
    cases opk <;>
      (simp only [ckSendLegSendHC, letV, bindV, caseOptV,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
        ckStSecb, ckStIdx, ckStCount, ckStChal, ckStMst, ckStMk, isSomeE, pkbOpkB?, aNone,
        Bool.false_eq_true, ↓reduceIte, v, Ext.wk, compLitSize, exprLitSize] at hP ⊢; omega)

private theorem ckSendLegRecvHC_bounds (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    (ckSendLegRecvHC S K_on K_ro opk).cost ≤
      87500 + K_on * 470 + min K_on S.N_dh * 28200 + K_ro * 550 ∧
    (ckSendLegRecvHC S K_on K_ro opk).queries (fun _ => 0) (sampR64W rfl) = 0 ∧
    (ckSendLegRecvHC S K_on K_ro opk).queries primW primWS ≤ min K_on S.N_dh * 23 + 17 ∧
    (ckSendLegRecvHC S K_on K_ro opk).size ≤
      5800 + 11 * bits K_on + 10 * bits (min K_on S.N_dh) + 2 * bits K_ro ∧
    compLitSize (ckSendLegRecvHC S K_on K_ro opk) ≤ 170 := by
  let Γ0 : List PT := [.prod (.prod authM5StateTy recvQTy) idealShadowTy]
  let Γmst : List PT := authM5StateTy :: Γ0
  let Γx : List PT := recvQTy :: Γmst
  let Γsh : List PT := idealShadowTy :: Γx
  let Γp? : List PT := .opt preparedM5RecvTy :: Γsh
  let Γp : List PT := preparedM5RecvTy :: Γp?
  let Γdec : List PT := authM5StateTy :: Γp
  let Γsr : List PT := m5RecvSchedResTy :: Γdec
  let Γtag : List PT := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvFinishTagTy :: Γsr
  let mstV : Var Γmst authM5StateTy := .zero
  let xV : Var Γx recvQTy := .zero
  let shV : Var Γsh idealShadowTy := .zero
  let pV : Var Γp preparedM5RecvTy := .zero
  let decV : Var Γdec authM5StateTy := .zero
  let srV : Var Γsr m5RecvSchedResTy := .zero
  let tagV : Var Γtag _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvFinishTagTy := .zero
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hP := prepareAuthM5RecvHC_cost_le true S K_on opk (Δ := Γsh) mstV xV shV
    have hS := evalRecvScheduleG3_7KC_cost_le K_on K_ro (Δ := Γdec) decV pV
    have hF := finishAuthM5RecvKC_cost_le true S K_on (Δ := Γtag) tagV (v srV)
    dsimp only [Γ0, Γmst, Γx, Γsh, Γp?, Γp, Γdec, Γsr, Γtag,
      mstV, xV, shV, pV, decV, srV, tagV] at hP hS hF
    simp only [ckSendLegRecvHC, letV, bindV, caseOptV, cost_letC, m5Upd, m5Irc, m5Mkc,
      pmrHstDec, pmrTag, aNone, v, Ext.wk, Comp.cost, Expr.cost] at hF ⊢
    omega
  · simp [ckSendLegRecvHC, letV, bindV, caseOptV, queries_letC, Comp.queries,
      prepareAuthM5RecvHC_r64_eq, evalRecvScheduleG3_7KC_r64_eq, finishAuthM5RecvKC_r64_eq]
  · have hP := prepareAuthM5RecvHC_prim_le true S K_on opk (Δ := Γsh) mstV xV shV
    have hS := evalRecvScheduleG3_7KC_prim_le K_on K_ro (Δ := Γdec) decV pV
    have hF := finishAuthM5RecvKC_prim_le true S K_on (Δ := Γtag) tagV (v srV)
    dsimp only [Γ0, Γmst, Γx, Γsh, Γp?, Γp, Γdec, Γsr, Γtag,
      mstV, xV, shV, pV, decV, srV, tagV] at hP hS hF
    simp only [ckSendLegRecvHC, letV, bindV, caseOptV, queries_letC, Comp.queries]
    omega
  · have hP := (prepareAuthM5RecvHC_size_le true S K_on opk (Δ := Γsh) mstV xV shV).1
    have hS := (evalRecvScheduleG3_7KC_size_le K_on K_ro (Δ := Γdec) decV pV).1
    have hF := (finishAuthM5RecvKC_size_le true S K_on (Δ := Γtag) tagV (v srV)).1
    dsimp only [Γ0, Γmst, Γx, Γsh, Γp?, Γp, Γdec, Γsr, Γtag,
      mstV, xV, shV, pV, decV, srV, tagV] at hP hS hF
    simp only [ckSendLegRecvHC, letV, bindV, caseOptV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      m5Upd, m5Irc, m5Mkc, pmrHstDec, pmrTag, aNone, v, Ext.wk, Comp.size, Expr.size] at hF ⊢
    omega
  · have hP := (prepareAuthM5RecvHC_size_le true S K_on opk (Δ := Γsh) mstV xV shV).2
    have hS := (evalRecvScheduleG3_7KC_size_le K_on K_ro (Δ := Γdec) decV pV).2
    have hF := (finishAuthM5RecvKC_size_le true S K_on (Δ := Γtag) tagV (v srV)).2
    dsimp only [Γ0, Γmst, Γx, Γsh, Γp?, Γp, Γdec, Γsr, Γtag,
      mstV, xV, shV, pV, decV, srV, tagV] at hP hS hF
    simp only [ckSendLegRecvHC, letV, bindV, caseOptV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      m5Upd, m5Irc, m5Mkc, pmrHstDec, pmrTag, aNone, v, Ext.wk, compLitSize, exprLitSize] at hF ⊢
    omega

theorem ckSendKindInitCH_bounds (S : Setup) (b : QueryBudget) :
    (ckSendKindInitCH S b).cost ≤ 820 + 2 * bits (min b.q_total S.N_send_tot) ∧
    (ckSendKindInitCH S b).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight = 0 ∧
    (ckSendKindInitCH S b).size ≤ 2020 + 20 * bits (min b.q_total S.N_send_tot) := by
  rcases ckSendKindInitC_bounds S b with ⟨hC, hQ, hS⟩
  unfold ckSendKindInitCH
  rw [shadowInitC_cost, shadowInitC_queries, shadowInitC_size]
  simp only [Expr.cost, Expr.size]; exact ⟨by omega, hQ, by omega⟩

private theorem ckSendBaseArmC_bounds (S : Setup) {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
    {C R Q Sz Lt : ℕ}
    (hC : (step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (.zero : Var [authM5StateTy, .prod authM5StateTy arg] authM5StateTy)
      (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] arg)).cost ≤ C)
    (hR : (step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (.zero : Var [authM5StateTy, .prod authM5StateTy arg] authM5StateTy)
      (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] arg)).queries
      (fun _ => 0) (sampR64W rfl) ≤ R)
    (hQ : (step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (.zero : Var [authM5StateTy, .prod authM5StateTy arg] authM5StateTy)
      (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] arg)).queries
      primW primWS ≤ Q)
    (hSz : (step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (.zero : Var [authM5StateTy, .prod authM5StateTy arg] authM5StateTy)
      (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] arg)).size ≤ Sz)
    (hLt : compLitSize (step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (.zero : Var [authM5StateTy, .prod authM5StateTy arg] authM5StateTy)
      (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] arg)) ≤ Lt) :
    (ckSendBaseArmC S step).cost ≤ (3 * C + 78 * R + 120) / 2 ∧
    (ckSendBaseArmC S step).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q ∧
    (ckSendBaseArmC S step).size ≤ 10 * Sz + Lt + 150 := by
  rcases AuthM5KSendCost.ckSendBaseArmC_bounds S step hC hR hQ hSz hLt with ⟨h1, h2, h3⟩
  exact ⟨by omega, h2, h3⟩

private theorem ckSendArm_sendH_bounds (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (ckSendArm_sendH S F opk).cost ≤
      178000 + 5400 * F.K_on + 2100 * min F.K_on S.N_dh + 825 * F.K_ro + 8500 * bits F.K_cap ∧
    (ckSendArm_sendH S F opk).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      min F.K_on S.N_dh * 9 + 33 ∧
    (ckSendArm_sendH S F opk).size ≤
      56000 + 80 * bits F.K_on + 120 * bits (min F.K_on S.N_dh) + 20 * bits F.K_ro +
        4 * bits (avlHeightCap F.K_cap) := by
  rcases ckSendLegSendHC_bounds S F.K_on F.K_ro opk with ⟨hC, hR, hP, hS, hL⟩
  let eArg : Expr pqAtomicOps [authSendQAtomicTy, ckSendShadowStTy, shA, authQueryAtomicTy] _ :=
    .pair (.pair (.fst .v1) .v0) .v2
  let c1 := liftM5Comp1 tlAuthPrim (ckSendLegSendHC S F.K_on F.K_ro opk) eArg
  let c2 := syncCkSendShadowRespC F.K_cap
    (.v0 : Expr pqAtomicOps [embedTy (.prod authRespTy ckSendStTy), authSendQAtomicTy,
      ckSendShadowStTy, authQueryAtomicTy] _) (.snd .v2)
  have heC : eArg.cost ≤ 20 := by decide
  have heS : eArg.size ≤ 20 := by decide
  have hlC := liftM5Comp1_cost_two_mul_le tlAuthPrim (ckSendLegSendHC S F.K_on F.K_ro opk) eArg
  have hlQ := liftM5Comp1_queries_le tlAuthPrim primW primWS authPrimIfacePrimQueryWeight
    tlAuthPrim_primW (ckSendLegSendHC S F.K_on F.K_ro opk) eArg
  have hlS := liftM5Comp1_size_le tlAuthPrim tlAuthPrim_sizeLe (ckSendLegSendHC S F.K_on F.K_ro opk) eArg
  rcases syncCkSendShadowRespC_bounds F.K_cap
    (.v0 : Expr pqAtomicOps [embedTy (.prod authRespTy ckSendStTy), authSendQAtomicTy,
      ckSendShadowStTy, authQueryAtomicTy] _) (.snd .v2) with ⟨hSyC, hSyQ, hSyS⟩
  have h1C : c1.cost ≤ 175600 + 5400 * F.K_on + 2100 * min F.K_on S.N_dh + 825 * F.K_ro := by
    rw [hR] at hlC; dsimp only [c1]; omega
  have h2C : c2.cost ≤ 8500 * bits F.K_cap + 2200 := by
    refine hSyC.trans ?_; simp only [Expr.cost, Expr.v0, Expr.v2]; omega
  have h1S : c1.size ≤ 51500 + 80 * bits F.K_on + 120 * bits (min F.K_on S.N_dh) + 20 * bits F.K_ro := by
    dsimp only [c1]; omega
  have h2S : c2.size ≤ 4000 + 4 * bits (avlHeightCap F.K_cap) := by
    refine hSyS.trans ?_; simp only [Expr.size, Expr.v0, Expr.v2]; omega
  unfold ckSendArm_sendH
  refine ⟨?_, ?_, ?_⟩
  · exact (shadowBindC_cost_le_of c1 c2 h1C h2C).trans (by omega)
  · exact (shadowBindC_queries_le_of c1 c2 authPrimIfacePrimQueryWeight samplerZeroQueryWeight
      (hlQ.trans hP) (le_of_eq hSyQ)).trans (by omega)
  · exact (shadowBindC_size_le_of c1 c2 h1S h2S).trans (by omega)

private theorem ckSendArm_recvH_bounds (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (ckSendArm_recvH S F opk).cost ≤
      134000 + 705 * F.K_on + 42300 * min F.K_on S.N_dh + 825 * F.K_ro + 8500 * bits F.K_cap ∧
    (ckSendArm_recvH S F opk).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      min F.K_on S.N_dh * 23 + 17 ∧
    (ckSendArm_recvH S F opk).size ≤
      63000 + 110 * bits F.K_on + 100 * bits (min F.K_on S.N_dh) + 20 * bits F.K_ro +
        4 * bits (avlHeightCap F.K_cap) := by
  rcases ckSendLegRecvHC_bounds S F.K_on F.K_ro opk with ⟨hC, hR, hP, hS, hL⟩
  let eArg : Expr pqAtomicOps [authRecvQAtomicTy, ckSendShadowStTy, shA, authQueryAtomicTy] _ :=
    .pair (.pair (ckAtomMstE (.fst .v1)) .v0) .v2
  let c1 := liftM5Comp1 tlAuthPrim (ckSendLegRecvHC S F.K_on F.K_ro opk) eArg
  let c2 : Comp pqAtomicOps pqAuthPrimIface [embedTy RSM5, authRecvQAtomicTy, ckSendShadowStTy, authQueryAtomicTy]
      (.prod (authCodec S).R ckSendShadowStTy) :=
    .bind (AuthM5KBase.syncM5ShadowRespC F.K_cap .v0 (.snd .v2))
      (.ret (.pair (.fst .v0) (ckAtomRebuildShadowE (.fst .v3) (.snd .v0))))
  have heC : eArg.cost ≤ 25 := by decide
  have heS : eArg.size ≤ 25 := by decide
  have hlC := liftM5Comp1_cost_two_mul_le tlAuthPrim (ckSendLegRecvHC S F.K_on F.K_ro opk) eArg
  have hlQ := liftM5Comp1_queries_le tlAuthPrim primW primWS authPrimIfacePrimQueryWeight
    tlAuthPrim_primW (ckSendLegRecvHC S F.K_on F.K_ro opk) eArg
  have hlS := liftM5Comp1_size_le tlAuthPrim tlAuthPrim_sizeLe (ckSendLegRecvHC S F.K_on F.K_ro opk) eArg
  have hSyC := syncM5ShadowRespC_cost_le (I := pqAuthPrimIface)
    (Γ := [embedTy RSM5, authRecvQAtomicTy, ckSendShadowStTy, authQueryAtomicTy]) F.K_cap .v0 (.snd .v2)
  have hSyQ := syncM5ShadowRespC_queries_zero (I := pqAuthPrimIface)
    (Γ := [embedTy RSM5, authRecvQAtomicTy, ckSendShadowStTy, authQueryAtomicTy])
    authPrimIfacePrimQueryWeight samplerZeroQueryWeight F.K_cap .v0 (.snd .v2)
  have hSyS := syncM5ShadowRespC_size_le (I := pqAuthPrimIface)
    (Γ := [embedTy RSM5, authRecvQAtomicTy, ckSendShadowStTy, authQueryAtomicTy]) F.K_cap .v0 (.snd .v2)
  have h1C : c1.cost ≤ 131500 + 705 * F.K_on + 42300 * min F.K_on S.N_dh + 825 * F.K_ro := by
    rw [hR] at hlC; dsimp only [c1]; omega
  have h2C : c2.cost ≤ 8500 * bits F.K_cap + 2200 := by
    dsimp only [c2]; simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v2, Expr.v3] at hSyC ⊢; omega
  have h2Q : c2.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ 0 := by
    dsimp only [c2]; simp only [Comp.queries, Nat.add_zero]; exact le_of_eq hSyQ
  have h1S : c1.size ≤ 58500 + 110 * bits F.K_on + 100 * bits (min F.K_on S.N_dh) + 20 * bits F.K_ro := by
    dsimp only [c1]; omega
  have h2S : c2.size ≤ 4000 + 4 * bits (avlHeightCap F.K_cap) := by
    dsimp only [c2]; simp only [Comp.size, Expr.size, Expr.v0, Expr.v2, Expr.v3] at hSyS ⊢; omega
  unfold ckSendArm_recvH
  refine ⟨?_, ?_, ?_⟩
  · exact (shadowBindC_cost_le_of c1 c2 h1C h2C).trans (by omega)
  · exact (shadowBindC_queries_le_of c1 c2 authPrimIfacePrimQueryWeight samplerZeroQueryWeight
      (hlQ.trans hP) h2Q).trans (by omega)
  · exact (shadowBindC_size_le_of c1 c2 h1S h2S).trans (by omega)

theorem ckSendArm_roQuery_cost_le (S : Setup) (F : AuthKindFuels) :
    (ckSendArm_roQuery S F).cost ≤ 4420 * bits F.K_cap + 1600 :=
  (ckSendArm_ro_bounds S F).1

theorem ckSendArm_roRootQuery_cost_le (S : Setup) (F : AuthKindFuels) :
    (ckSendArm_roRootQuery S F).cost ≤ 4420 * bits F.K_cap + 1600 :=
  (ckSendArm_ro_bounds S F).2.1

theorem ckSendKindFinishCH_bounds (S : Setup) (F : AuthKindFuels) :
    (ckSendKindFinishCH S F).cost ≤
      320 + min F.K_on S.N_dh * 630 + min F.K_on S.N_dh ^ 2 * 1632 +
        F.K_on * 150 + F.K_on ^ 2 * 14267 ∧
    (ckSendKindFinishCH S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      min F.K_on S.N_dh * 5 ∧
    (ckSendKindFinishCH S F).size ≤
      6620 + 80 * bits F.K_on + 100 * bits (min F.K_on S.N_dh) := by
  rcases ckSendKindFinishC_bounds S F with ⟨hC, hQ, hS⟩
  unfold ckSendKindFinishCH
  rw [shadowFstC_cost, shadowFstC_queries, shadowFstC_size]
  exact ⟨by omega, hQ, by omega⟩

theorem ckSendKindHandleCH_bounds (S : Setup) (F : AuthKindFuels) :
    (ckSendKindHandleCH S F).cost ≤
      180000 + 15000 * F.K_on + 32768 * min F.K_on S.N_dh + 825 * F.K_ro + 8500 * bits F.K_cap ∧
    (ckSendKindHandleCH S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      min F.K_on S.N_dh * 23 + 33 ∧
    (ckSendKindHandleCH S F).size ≤
      275000 + 480 * bits F.K_on + 440 * bits (min F.K_on S.N_dh) + 80 * bits F.K_ro +
        20 * bits (avlHeightCap F.K_cap) := by
  let a1 := ckSendBaseArmC S (fun mst u => m5InitPrin1KeyB true F.K_on mst u)
  let a2 := ckSendBaseArmC S (fun mst u => m5CorruptB true F.K_on mst u)
  let a3 := ckSendBaseArmC S (fun mst x => m5GenSpkB true F.K_on mst x)
  let a4 := ckSendBaseArmC S (fun mst x => m5GenOpkB true F.K_on mst x)
  let aRo := ckSendArm_roQuery S F
  let aRt := ckSendArm_roRootQuery S F
  let aRev : Comp pqAtomicOps pqAuthPrimIface [.unit, ckSendShadowStTy, authQueryAtomicTy]
      (.prod (authCodec S).R ckSendShadowStTy) := .ret (.pair aNoneAtomicE .v1)
  let a12 := ckSendBaseArmC S (fun mst sk => m5RegisterB true mst sk)
  rcases ckSendBaseArmC_bounds S (fun mst u => m5InitPrin1KeyB true F.K_on mst u)
    (m5InitPrin1KeyB_cost_le true F.K_on _ _) (by rw [m5InitPrin1KeyB_r64_eq])
    (m5InitPrin1KeyB_prim_le true F.K_on _ _) (m5InitPrin1KeyB_size_le true F.K_on _ _).1
    (m5InitPrin1KeyB_size_le true F.K_on _ _).2 with ⟨h1C, h1Q, h1S⟩
  rcases ckSendBaseArmC_bounds S (fun mst u => m5CorruptB true F.K_on mst u)
    (m5CorruptB_cost_le true F.K_on _ _) (by rw [m5CorruptB_r64_eq])
    (by rw [m5CorruptB_prim_eq]) (m5CorruptB_size_le true F.K_on _ _).1
    (m5CorruptB_size_le true F.K_on _ _).2 with ⟨h2C, h2Q, h2S⟩
  rcases ckSendBaseArmC_bounds S (fun mst x => m5GenSpkB true F.K_on mst x)
    (m5GenSpkB_cost_le true F.K_on _ _) (m5GenSpkB_r64_le true F.K_on _ _)
    (m5GenSpkB_prim_le true F.K_on _ _) (m5GenSpkB_size_le true F.K_on _ _).1
    (m5GenSpkB_size_le true F.K_on _ _).2 with ⟨h3C, h3Q, h3S⟩
  rcases ckSendBaseArmC_bounds S (fun mst x => m5GenOpkB true F.K_on mst x)
    (m5GenOpkB_cost_le true F.K_on _ _) (by rw [m5GenOpkB_r64_eq])
    (m5GenOpkB_prim_le true F.K_on _ _) (m5GenOpkB_size_le true F.K_on _ _).1
    (m5GenOpkB_size_le true F.K_on _ _).2 with ⟨h4C, h4Q, h4S⟩
  rcases ckSendBaseArmC_bounds S (fun mst sk => m5RegisterB true mst sk)
    (m5RegisterB_cost_le true _ _) (by rw [m5RegisterB_r64_eq])
    (m5RegisterB_prim_le true _ _) (m5RegisterB_size_le true _ _).1
    (m5RegisterB_size_le true _ _).2 with ⟨h12C, h12Q, h12S⟩
  rcases ckSendArm_sendH_bounds S F true with ⟨hSTC, hSTQ, hSTS⟩
  rcases ckSendArm_sendH_bounds S F false with ⟨hSFC, hSFQ, hSFS⟩
  rcases ckSendArm_recvH_bounds S F true with ⟨hRTC, hRTQ, hRTS⟩
  rcases ckSendArm_recvH_bounds S F false with ⟨hRFC, hRFQ, hRFS⟩
  rcases ckSendArm_ro_bounds S F with ⟨hRoC, hRtC, hRoQ, hRtQ, hRoS, hRtS⟩
  have hRevC : aRev.cost ≤ 30 := by
    have hA := aNoneAtomicE_cost_le (Γ := [.unit, ckSendShadowStTy, authQueryAtomicTy])
    change (aNoneAtomicE (Γ := [.unit, ckSendShadowStTy, authQueryAtomicTy])).cost + 1 + 1 + 1 ≤ 30
    omega
  have hRevS : aRev.size ≤ 30 := by
    have hA := aNoneAtomicE_size_le (Γ := [.unit, ckSendShadowStTy, authQueryAtomicTy])
    change (aNoneAtomicE (Γ := [.unit, ckSendShadowStTy, authQueryAtomicTy])).size + 1 + 1 + 1 ≤ 30
    omega
  have hMd : min F.K_on S.N_dh ≤ F.K_on := Nat.min_le_left _ _
  let B0 := 179000 + 15000 * F.K_on + 32768 * min F.K_on S.N_dh + 825 * F.K_ro + 8500 * bits F.K_cap
  have hEq : ckSendKindHandleCH S F =
      AuthCoreK.dispatchAuthQ (Expr.v1 : Expr pqAtomicOps [ckSendShadowStHTy, (authCodec S).Q] _)
        (AuthShadowWrapH.shadowArmC (sh := shA) a1) (AuthShadowWrapH.shadowArmC (sh := shA) a2)
        (AuthShadowWrapH.shadowArmC (sh := shA) a3) (AuthShadowWrapH.shadowArmC (sh := shA) a4)
        (ckSendArm_sendH S F true) (ckSendArm_sendH S F false)
        (ckSendArm_recvH S F true) (ckSendArm_recvH S F false)
        (AuthShadowWrapH.shadowArmC (sh := shA) aRo) (AuthShadowWrapH.shadowArmC (sh := shA) aRt)
        (AuthShadowWrapH.shadowArmC (sh := shA) aRev) (AuthShadowWrapH.shadowArmC (sh := shA) a12) := rfl
  refine ⟨?_, ?_, ?_⟩
  · have hD := dispatchAuthQ_cost_le (B := B0)
      (qE := (Expr.v1 : Expr pqAtomicOps [ckSendShadowStHTy, (authCodec S).Q] _))
      (AuthShadowWrapH.shadowArmC (sh := shA) a1) (AuthShadowWrapH.shadowArmC (sh := shA) a2)
      (AuthShadowWrapH.shadowArmC (sh := shA) a3) (AuthShadowWrapH.shadowArmC (sh := shA) a4)
      (ckSendArm_sendH S F true) (ckSendArm_sendH S F false)
      (ckSendArm_recvH S F true) (ckSendArm_recvH S F false)
      (AuthShadowWrapH.shadowArmC (sh := shA) aRo) (AuthShadowWrapH.shadowArmC (sh := shA) aRt)
      (AuthShadowWrapH.shadowArmC (sh := shA) aRev) (AuthShadowWrapH.shadowArmC (sh := shA) a12)
      (le_trans (shadowArmC_cost_le_of a1 h1C) (by omega))
      (le_trans (shadowArmC_cost_le_of a2 h2C) (by omega))
      (le_trans (shadowArmC_cost_le_of a3 h3C) (by omega))
      (le_trans (shadowArmC_cost_le_of a4 h4C) (by omega))
      (le_trans hSTC (by omega)) (le_trans hSFC (by omega))
      (le_trans hRTC (by omega)) (le_trans hRFC (by omega))
      (le_trans (shadowArmC_cost_le_of aRo hRoC) (by omega))
      (le_trans (shadowArmC_cost_le_of aRt hRtC) (by omega))
      (le_trans (shadowArmC_cost_le_of aRev hRevC) (by omega))
      (le_trans (shadowArmC_cost_le_of a12 h12C) (by omega))
    rw [hEq]; clear h1C h1Q h1S h2C h2Q h2S h3C h3Q h3S h4C h4Q h4S
      hSTC hSTQ hSTS hSFC hSFQ hSFS hRTC hRTQ hRTS hRFC hRFQ hRFS
      hRoC hRoQ hRoS hRtC hRtQ hRtS hRevC hRevS h12C h12Q h12S hMd
    simp only [Expr.cost, Expr.v1, B0] at hD ⊢; omega
  · have hD := dispatchAuthQ_queries_le
      (qE := (Expr.v1 : Expr pqAtomicOps [ckSendShadowStHTy, (authCodec S).Q] _))
      (AuthShadowWrapH.shadowArmC (sh := shA) a1) (AuthShadowWrapH.shadowArmC (sh := shA) a2)
      (AuthShadowWrapH.shadowArmC (sh := shA) a3) (AuthShadowWrapH.shadowArmC (sh := shA) a4)
      (ckSendArm_sendH S F true) (ckSendArm_sendH S F false)
      (ckSendArm_recvH S F true) (ckSendArm_recvH S F false)
      (AuthShadowWrapH.shadowArmC (sh := shA) aRo) (AuthShadowWrapH.shadowArmC (sh := shA) aRt)
      (AuthShadowWrapH.shadowArmC (sh := shA) aRev) (AuthShadowWrapH.shadowArmC (sh := shA) a12)
      authPrimIfacePrimQueryWeight samplerZeroQueryWeight (Q := min F.K_on S.N_dh * 23 + 33)
      (le_trans (shadowArmC_queries_le_of (sh := shA) a1 authPrimIfacePrimQueryWeight samplerZeroQueryWeight h1Q) (by omega))
      (le_trans (shadowArmC_queries_le_of (sh := shA) a2 authPrimIfacePrimQueryWeight samplerZeroQueryWeight h2Q) (by omega))
      (le_trans (shadowArmC_queries_le_of (sh := shA) a3 authPrimIfacePrimQueryWeight samplerZeroQueryWeight h3Q) (by omega))
      (le_trans (shadowArmC_queries_le_of (sh := shA) a4 authPrimIfacePrimQueryWeight samplerZeroQueryWeight h4Q) (by omega))
      (le_trans hSTQ (by omega)) (le_trans hSFQ (by omega))
      (le_trans hRTQ (by omega)) (le_trans hRFQ (by omega))
      (le_trans (shadowArmC_queries_le_of (sh := shA) aRo authPrimIfacePrimQueryWeight samplerZeroQueryWeight (le_of_eq hRoQ)) (by omega))
      (le_trans (shadowArmC_queries_le_of (sh := shA) aRt authPrimIfacePrimQueryWeight samplerZeroQueryWeight (le_of_eq hRtQ)) (by omega))
      (shadowArmC_queries_le_of (sh := shA) aRev authPrimIfacePrimQueryWeight samplerZeroQueryWeight (by simp [aRev, Comp.queries]))
      (le_trans (shadowArmC_queries_le_of (sh := shA) a12 authPrimIfacePrimQueryWeight samplerZeroQueryWeight h12Q) (by omega))
    rw [hEq]; exact hD
  · have hD := dispatchAuthQ_size_le_of_arms
      (qE := (Expr.v1 : Expr pqAtomicOps [ckSendShadowStHTy, (authCodec S).Q] _))
      (AuthShadowWrapH.shadowArmC (sh := shA) a1) (AuthShadowWrapH.shadowArmC (sh := shA) a2)
      (AuthShadowWrapH.shadowArmC (sh := shA) a3) (AuthShadowWrapH.shadowArmC (sh := shA) a4)
      (ckSendArm_sendH S F true) (ckSendArm_sendH S F false)
      (ckSendArm_recvH S F true) (ckSendArm_recvH S F false)
      (AuthShadowWrapH.shadowArmC (sh := shA) aRo) (AuthShadowWrapH.shadowArmC (sh := shA) aRt)
      (AuthShadowWrapH.shadowArmC (sh := shA) aRev) (AuthShadowWrapH.shadowArmC (sh := shA) a12)
      (shadowArmC_size_le_of (sh := shA) a1 h1S)
      (shadowArmC_size_le_of (sh := shA) a2 h2S)
      (shadowArmC_size_le_of (sh := shA) a3 h3S)
      (shadowArmC_size_le_of (sh := shA) a4 h4S)
      hSTS hSFS hRTS hRFS
      (shadowArmC_size_le_of (sh := shA) aRo hRoS)
      (shadowArmC_size_le_of (sh := shA) aRt hRtS)
      (shadowArmC_size_le_of (sh := shA) aRev hRevS)
      (shadowArmC_size_le_of (sh := shA) a12 h12S)
    rw [hEq]; clear h1C h1Q h1S h2C h2Q h2S h3C h3Q h3S h4C h4Q h4S
      hSTC hSTQ hSTS hSFC hSFQ hSFS hRTC hRTQ hRTS hRFC hRFQ hRFS
      hRoC hRoQ hRoS hRtC hRtQ hRtS hRevC hRevS h12C h12Q h12S hMd
    simp only [Expr.size, Expr.v1] at hD ⊢; omega

theorem prfCkSend1KeyKindProgH_handleCost_le_RAM (S : Setup) (b : QueryBudget) :
    (prfCkSend1KeyKindProgH S b).handle.cost ≤ stepCostBudgetRAM S b := by
  dsimp only [prfCkSend1KeyKindProgH]
  set F := AuthKindFuels.ofBudget S b
  have hH := (ckSendKindHandleCH_bounds S F).1
  have hKon : F.K_on ≤ b.q_total := AuthKindFuels.K_on_le_q_total S b
  have hKro : F.K_ro ≤ b.q_total := AuthKindFuels.K_ro_le_q_total S b
  have hKdh : min F.K_on S.N_dh ≤ min b.q_total S.N_dh := by omega
  have hCap : bits F.K_cap ≤ b.q_total + 3 := ofBudget_bits_K_cap_le S b
  have hq2 : b.q_total ≤ b.q_total ^ 2 := by nlinarith
  have hMinQ : min b.q_total S.N_dh ≤ b.q_total := Nat.min_le_left _ _
  refine le_trans ?_ (stepCostBudget_ge_lead S b)
  omega

theorem prfCkSend1KeyKindProgH_totalCost_le_RAM (S : Setup) (b : QueryBudget) :
    (prfCkSend1KeyKindProgH S b).totalCost b.q_total ≤ stepCostBudgetRAM S b := by
  dsimp only [prfCkSend1KeyKindProgH, CostedReduction.totalCost]
  set F := AuthKindFuels.ofBudget S b
  have hInit := (ckSendKindInitCH_bounds S b).1
  have hLog := bits_min_send_le_log_sess S b
  have hHandle := (ckSendKindHandleCH_bounds S F).1
  have hFin := (ckSendKindFinishCH_bounds S F).1
  have hKon : F.K_on ≤ b.q_total := AuthKindFuels.K_on_le_q_total S b
  have hKro : F.K_ro ≤ b.q_total := AuthKindFuels.K_ro_le_q_total S b
  have hKdh : min F.K_on S.N_dh ≤ min b.q_total S.N_dh := by omega
  have hCap : bits F.K_cap ≤ b.q_total + 3 := ofBudget_bits_K_cap_le S b
  have hCodec : (authCodec S).codecCost = 32 := rfl
  rw [hCodec, Nat.max_eq_right (by omega)]
  have hStep : (ckSendKindHandleCH S F).cost + 32 ≤
      205600 + 24325 * b.q_total + 32768 * min b.q_total S.N_dh := by omega
  have hMul : b.q_total * ((ckSendKindHandleCH S F).cost + 32) ≤
      205600 * b.q_total + 24325 * b.q_total ^ 2 +
        32768 * (b.q_total * min b.q_total S.N_dh) := by
    calc b.q_total * ((ckSendKindHandleCH S F).cost + 32)
      _ ≤ b.q_total * (205600 + 24325 * b.q_total + 32768 * min b.q_total S.N_dh) :=
        Nat.mul_le_mul_left b.q_total hStep
      _ = 205600 * b.q_total + 24325 * b.q_total ^ 2 +
            32768 * (b.q_total * min b.q_total S.N_dh) := by ring
  have hKdhSq : (min F.K_on S.N_dh) ^ 2 ≤ (min b.q_total S.N_dh) ^ 2 := Nat.pow_le_pow_left hKdh 2
  have hKonSq : F.K_on ^ 2 ≤ b.q_total ^ 2 := Nat.pow_le_pow_left hKon 2
  refine le_trans ?_ (stepCostBudget_ge_lead S b)
  omega

theorem prfCkSend1KeyKindProgH_q_prim (S : Setup) (b : QueryBudget) :
    (prfCkSend1KeyKindProgH S b).totalQueries authPrimIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤
      primQueryBudget S b := by
  dsimp only [prfCkSend1KeyKindProgH, CostedReduction.totalQueries]
  set F := AuthKindFuels.ofBudget S b
  have hInit := (ckSendKindInitCH_bounds S b).2.1
  have hH := (ckSendKindHandleCH_bounds S F).2.1
  have hFin := (ckSendKindFinishCH_bounds S F).2.1
  have hMin : min F.K_on S.N_dh ≤ S.N_dh := Nat.min_le_right _ _
  have hMul : b.q_total * (ckSendKindHandleCH S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      b.q_total * (S.N_dh * 23 + 33) :=
    Nat.mul_le_mul_left b.q_total (by omega)
  unfold primQueryBudget
  nlinarith

theorem prfCkSend1KeyKindProgH_size_le (S : Setup) (b : QueryBudget) :
    (prfCkSend1KeyKindProgH S b).size ≤
      reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) := by
  dsimp only [prfCkSend1KeyKindProgH, CostedReduction.size]
  rcases ofBudget_size_bits_m5 S b with ⟨hkon, hkro, hsend, hmdh, havl⟩
  set F := AuthKindFuels.ofBudget S b
  have hInit := (ckSendKindInitCH_bounds S b).2.2
  have hH := (ckSendKindHandleCH_bounds S F).2.2
  have hFin := (ckSendKindFinishCH_bounds S F).2.2
  unfold reductionSizeBudget
  omega

end CkSendHBounds

/-! ## Section 2: Hoisted `mkSend` (`prfMkSend1KeyKindProgH`) Bounds -/

section MkSendHBounds

private theorem finishPreparedSendMkChalHC_bounds {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    (s : Var Γ₁ mkSendStTy) (p : Var Γ₂ preparedM5SendTy)
    (mkSeed : Var Γ₃ (B 32)) (ck1_1 : Var Γ₄ (B 32)) (sh : Var Γ₅ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] :
    (finishPreparedSendMkChalHC s p mkSeed ck1_1 sh (Δ := Δ)).cost ≤ 80500 ∧
    (finishPreparedSendMkChalHC s p mkSeed ck1_1 sh (Δ := Δ)).queries (fun _ => 0) (sampR64W rfl) = 0 ∧
    (finishPreparedSendMkChalHC s p mkSeed ck1_1 sh (Δ := Δ)).queries mkPrimW primWS ≤ 6 ∧
    (finishPreparedSendMkChalHC s p mkSeed ck1_1 sh (Δ := Δ)).size ≤ 3500 ∧
    compLitSize (finishPreparedSendMkChalHC s p mkSeed ck1_1 sh (Δ := Δ)) ≤ 60 := by
  let Γsecb : List PT := .bool :: Δ
  let Γidx : List PT := .nat :: Γsecb
  let Γsc : List PT := .nat :: Γidx
  let Γslots : List PT := slotOfSidTy :: Γsc
  let Γmst : List PT := authM5StateTy :: Γslots
  let Γsc' : List PT := .nat :: Γmst
  let Γsp? : List PT := (PTag.spqrInitSend 1024 authMaxWireLen).cod :: Γsc'
  let Γsp : List PT := .prod (B 1024) (.prod (.opt (B 32)) (B authMaxWireLen)) :: Γsp?
  let Γsalt : List PT := .opt (B 32) :: Γsp
  let Γpq : List PT := B authMaxWireLen :: Γsalt
  let Γid : List PT := .bool :: Γpq
  let Γmk : List PT := msgKeysTy :: Γid
  let Γad : List PT := B 8318 :: Γmk
  let Γct : List PT := (PTag.aeadEnc 8318 authMaxMsgLen authMaxWireLen).cod :: Γad
  let idxV : Var Γidx .nat := .zero
  let scV : Var Γsc .nat := .zero
  let mstV : Var Γmst authM5StateTy := .zero
  let saltV : Var Γsalt (.opt (B 32)) := .zero
  let pqV : Var Γpq (B authMaxWireLen) := .zero
  let idV : Var Γid .bool := .zero
  let mkV : Var Γmk msgKeysTy := .zero
  let adV : Var Γad (B 8318) := .zero
  let ctV : Var Γct (B authMaxWireLen) := .zero
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hMk := (sampleMkSendChalKC_bounds (Δ := Γid) idxV scV idV mkSeed saltV).1
    have hPers := m5PersistPreparedSendE_cost (Γ := Γsp?) (v mstV) (v p)
    have hFin := finishAuthM5SendNoPHC_cost_le (Γ := Γct) (v p) (v mkSeed) (v ck1_1)
      (v saltV) (v pqV) (v mkV) (v adV) (v ctV) (pmsMsgPlain (v p)) (v mstV) (v sh)
    dsimp only [Γsecb, Γidx, Γsc, Γslots, Γmst, Γsc', Γsp?, Γsp, Γsalt, Γpq, Γid, Γmk, Γad, Γct,
      idxV, scV, mstV, saltV, pqV, idV, mkV, adV, ctV] at hMk hPers hFin
    simp only [finishPreparedSendMkChalHC, letV, bindV, caseOptV, cost_letC, cost_liftPrimComp,
      cost_queryPrim, firstMsgADE_cost, aNone,
      mkStSecb, mkStIdx, mkStCount, mkStSlots, mkStMst, mkStMk,
      pmsSid, pmsDrKey, pmsSpqrCoins, pmsUEntry, pmsBundle, pmsEphAPk, pmsIsIdeal, pmsMsgPlain,
      peIkAPk, pkbIkB, _root_.SignalPqxdh.LegacyCosted.Ty.wd,
      v, Ext.wk, Comp.cost, Expr.cost, PNat.val_ofNat, authMaxMsgLen_val, authMaxWireLen_val,
      bits_1] at hPers hFin ⊢
    omega
  · simp [finishPreparedSendMkChalHC, letV, bindV, caseOptV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      liftPrimComp_queries_r64_mk, liftPrimComp, queryPrim, Comp.queries,
      (sampleMkSendChalKC_bounds _ _ _ _ _).2.1, finishAuthM5SendNoPHC_r64_eq]
  · have hMk := (sampleMkSendChalKC_bounds (Δ := Γid) idxV scV idV mkSeed saltV).2.2.1
    rw [queries_mkPrimW_eq] at hMk
    have hFin := finishAuthM5SendNoPHC_prim_le (Γ := Γct) (v p) (v mkSeed) (v ck1_1)
      (v saltV) (v pqV) (v mkV) (v adV) (v ctV) (pmsMsgPlain (v p)) (v mstV) (v sh)
    dsimp only [Γsecb, Γidx, Γsc, Γslots, Γmst, Γsc', Γsp?, Γsp, Γsalt, Γpq, Γid, Γmk, Γad, Γct,
      idxV, scV, mstV, saltV, pqV, idV, mkV, adV, ctV] at hMk hFin
    simp only [finishPreparedSendMkChalHC, letV, bindV, caseOptV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      queryPrim, liftPrimComp_queries_mkPrim_mk, liftPrimComp, Comp.queries,
      mkPrimW] at hMk hFin ⊢
    omega
  · have hMk := (sampleMkSendChalKC_bounds (Δ := Γid) idxV scV idV mkSeed saltV).2.2.2.1
    have hPers := (m5PersistPreparedSendE_size_le (Γ := Γsp?) (v mstV) (v p)).1
    have hFin := (finishAuthM5SendNoPHC_size_le (Γ := Γct) (v p) (v mkSeed) (v ck1_1)
      (v saltV) (v pqV) (v mkV) (v adV) (v ctV) (pmsMsgPlain (v p)) (v mstV) (v sh)).1
    have hAd := (firstMsgADE_size_le (Γ := Γmk)
      (peIkAPk (pmsUEntry (v p))) (pkbIkB (pmsBundle (v p))) (pmsEphAPk (v p)) (v pqV)).1
    dsimp only [Γsecb, Γidx, Γsc, Γslots, Γmst, Γsc', Γsp?, Γsp, Γsalt, Γpq, Γid, Γmk, Γad, Γct,
      idxV, scV, mstV, saltV, pqV, idV, mkV, adV, ctV] at hMk hPers hFin hAd
    simp only [finishPreparedSendMkChalHC, letV, bindV, caseOptV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      queryPrim, liftPrimComp_size_mk, liftPrimComp, aNone,
      mkStSecb, mkStIdx, mkStCount, mkStSlots, mkStMst, mkStMk,
      pmsSid, pmsDrKey, pmsSpqrCoins, pmsUEntry, pmsBundle, pmsEphAPk, pmsIsIdeal, pmsMsgPlain,
      peIkAPk, pkbIkB, v, Ext.wk, Comp.size, Expr.size, bits_1] at hPers hFin hAd ⊢
    omega
  · have hMk := (sampleMkSendChalKC_bounds (Δ := Γid) idxV scV idV mkSeed saltV).2.2.2.2
    have hPers := (m5PersistPreparedSendE_size_le (Γ := Γsp?) (v mstV) (v p)).2
    have hFin := (finishAuthM5SendNoPHC_size_le (Γ := Γct) (v p) (v mkSeed) (v ck1_1)
      (v saltV) (v pqV) (v mkV) (v adV) (v ctV) (pmsMsgPlain (v p)) (v mstV) (v sh)).2
    have hAd := (firstMsgADE_size_le (Γ := Γmk)
      (peIkAPk (pmsUEntry (v p))) (pkbIkB (pmsBundle (v p))) (pmsEphAPk (v p)) (v pqV)).2
    dsimp only [Γsecb, Γidx, Γsc, Γslots, Γmst, Γsc', Γsp?, Γsp, Γsalt, Γpq, Γid, Γmk, Γad, Γct,
      idxV, scV, mstV, saltV, pqV, idV, mkV, adV, ctV] at hMk hPers hFin hAd
    simp only [finishPreparedSendMkChalHC, letV, bindV, caseOptV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      queryPrim, liftPrimComp_litSize_mk, liftPrimComp, aNone,
      mkStSecb, mkStIdx, mkStCount, mkStSlots, mkStMst, mkStMk,
      pmsSid, pmsDrKey, pmsSpqrCoins, pmsUEntry, pmsBundle, pmsEphAPk, pmsIsIdeal, pmsMsgPlain,
      peIkAPk, pkbIkB, v, Ext.wk, compLitSize, exprLitSize] at hPers hFin hAd ⊢
    omega

private theorem mkSendLegSendHC_bounds (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    (mkSendLegSendHC S K_on K_ro opk).cost ≤
      118000 + K_on * 3600 + min K_on S.N_dh * 1400 + K_ro * 550 ∧
    (mkSendLegSendHC S K_on K_ro opk).queries (fun _ => 0) (sampR64W rfl) = 0 ∧
    (mkSendLegSendHC S K_on K_ro opk).queries mkPrimW primWS ≤ min K_on S.N_dh * 9 + 33 ∧
    (mkSendLegSendHC S K_on K_ro opk).size ≤
      5300 + 8 * bits K_on + 12 * bits (min K_on S.N_dh) + 2 * bits K_ro ∧
    compLitSize (mkSendLegSendHC S K_on K_ro opk) ≤ 180 := by
  let Γ0 : List PT := [.prod (.prod mkSendStTy sendQTy) idealShadowTy]
  let Γs : List PT := mkSendStTy :: Γ0
  let Γx : List PT := sendQTy :: Γs
  let Γsh : List PT := idealShadowTy :: Γx
  let Γsecb : List PT := .bool :: Γsh
  let Γidx : List PT := .nat :: Γsecb
  let Γsc : List PT := .nat :: Γidx
  let Γslots : List PT := slotOfSidTy :: Γsc
  let Γmst : List PT := authM5StateTy :: Γslots
  let Γsc' : List PT := .nat :: Γmst
  let ΓsInc : List PT := mkSendStTy :: Γsc'
  let Γbu : List PT := preKeyBundleTy :: ΓsInc
  let Γp? : List PT := .opt preparedM5SendTy :: Γbu
  let Γp : List PT := preparedM5SendTy :: Γp?
  let Γid : List PT := .bool :: Γp
  let Γck0 : List PT := B 32 :: Γid
  let Γckp : List PT := .prod (B 32) (B 32) :: Γck0
  let Γms : List PT := B 32 :: Γckp
  let Γc1 : List PT := B 32 :: Γms
  let sV : Var Γs mkSendStTy := .zero
  let xV : Var Γx sendQTy := .zero
  let shV : Var Γsh idealShadowTy := .zero
  let mstV : Var Γmst authM5StateTy := .zero
  let pV : Var Γp preparedM5SendTy := .zero
  let idV : Var Γid .bool := .zero
  let ck0V : Var Γck0 (B 32) := .zero
  let msV : Var Γms (B 32) := .zero
  let c1V : Var Γc1 (B 32) := .zero
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hP := prepareAuthM5SendHC_cost_le true S K_on K_ro opk (.bool false) (Δ := Γbu) mstV xV
    have hCk := (sampleCkG3_7KC_bounds (Δ := Γck0) idV ck0V).1
    have hF := (finishPreparedSendMkChalHC_bounds (Δ := Γc1) sV pV msV c1V shV).1
    dsimp only [Γ0, Γs, Γx, Γsh, Γsecb, Γidx, Γsc, Γslots, Γmst, Γsc', ΓsInc, Γbu, Γp?, Γp,
      Γid, Γck0, Γckp, Γms, Γc1, sV, xV, shV, mstV, pV, idV, ck0V, msV, c1V] at hP hCk hF
    cases opk <;>
      (simp only [mkSendLegSendHC, letV, bindV, caseOptV, cost_letC, cost_liftPrimComp,
        mkStSecb, mkStIdx, mkStCount, mkStSlots, mkStMst, mkStMk,
        pmsIsIdeal, pmsCk1_0, isSomeE, pkbOpkB?, aNone,
        Bool.false_eq_true, ↓reduceIte, v, Ext.wk, Comp.cost, Expr.cost, bits_1] at hP ⊢; omega)
  · cases opk <;>
      simp [mkSendLegSendHC, letV, bindV, caseOptV,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.queries,
        liftPrimComp_queries_r64_mk, prepareAuthM5SendHC_r64_eq, (sampleCkG3_7KC_bounds _ _).2.1,
        (finishPreparedSendMkChalHC_bounds _ _ _ _ _).2.1]
  · have hP := prepareAuthM5SendHC_prim_le true S K_on K_ro opk (.bool false) (Δ := Γbu) mstV xV
    have hCk : (sampleCkG3_7KC (Δ := Γck0) idV ck0V).queries primW primWS ≤ 2 :=
      (sampleCkG3_7KC_bounds (Δ := Γck0) idV ck0V).2.2.1
    have hF := (finishPreparedSendMkChalHC_bounds (Δ := Γc1) sV pV msV c1V shV).2.2.1
    dsimp only [Γ0, Γs, Γx, Γsh, Γsecb, Γidx, Γsc, Γslots, Γmst, Γsc', ΓsInc, Γbu, Γp?, Γp,
      Γid, Γck0, Γckp, Γms, Γc1, sV, xV, shV, mstV, pV, idV, ck0V, msV, c1V] at hP hCk hF
    cases opk <;>
      (simp only [mkSendLegSendHC, letV, bindV, caseOptV,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
        Comp.queries, liftPrimComp_queries_mkPrim_mk]; omega)
  · have hP := (prepareAuthM5SendHC_size_le true S K_on K_ro opk (.bool false) (Δ := Γbu) mstV xV).1
    have hCk := (sampleCkG3_7KC_bounds (Δ := Γck0) idV ck0V).2.2.2.1
    have hF := (finishPreparedSendMkChalHC_bounds (Δ := Γc1) sV pV msV c1V shV).2.2.2.1
    dsimp only [Γ0, Γs, Γx, Γsh, Γsecb, Γidx, Γsc, Γslots, Γmst, Γsc', ΓsInc, Γbu, Γp?, Γp,
      Γid, Γck0, Γckp, Γms, Γc1, sV, xV, shV, mstV, pV, idV, ck0V, msV, c1V] at hP hCk hF
    cases opk <;>
      (simp only [mkSendLegSendHC, letV, bindV, caseOptV,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
        liftPrimComp_size_mk, mkStSecb, mkStIdx, mkStCount, mkStSlots, mkStMst, mkStMk,
        pmsIsIdeal, pmsCk1_0, isSomeE, pkbOpkB?, aNone,
        Bool.false_eq_true, ↓reduceIte, v, Ext.wk, Comp.size, Expr.size, bits_1] at hP ⊢; omega)
  · have hP := (prepareAuthM5SendHC_size_le true S K_on K_ro opk (.bool false) (Δ := Γbu) mstV xV).2
    have hCk := (sampleCkG3_7KC_bounds (Δ := Γck0) idV ck0V).2.2.2.2
    have hF := (finishPreparedSendMkChalHC_bounds (Δ := Γc1) sV pV msV c1V shV).2.2.2.2
    dsimp only [Γ0, Γs, Γx, Γsh, Γsecb, Γidx, Γsc, Γslots, Γmst, Γsc', ΓsInc, Γbu, Γp?, Γp,
      Γid, Γck0, Γckp, Γms, Γc1, sV, xV, shV, mstV, pV, idV, ck0V, msV, c1V] at hP hCk hF
    cases opk <;>
      (simp only [mkSendLegSendHC, letV, bindV, caseOptV,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
        liftPrimComp_litSize_mk, mkStSecb, mkStIdx, mkStCount, mkStSlots, mkStMst, mkStMk,
        pmsIsIdeal, pmsCk1_0, isSomeE, pkbOpkB?, aNone,
        Bool.false_eq_true, ↓reduceIte, v, Ext.wk, compLitSize, exprLitSize] at hP ⊢; omega)

private theorem mkSendLegRecvHC_bounds (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    (mkSendLegRecvHC S K_on K_ro opk).cost ≤
      88500 + K_on * 570 + min K_on S.N_dh * 28200 + K_ro * 550 ∧
    (mkSendLegRecvHC S K_on K_ro opk).queries (fun _ => 0) (sampR64W rfl) = 0 ∧
    (mkSendLegRecvHC S K_on K_ro opk).queries mkPrimW primWS ≤ min K_on S.N_dh * 23 + 17 ∧
    (mkSendLegRecvHC S K_on K_ro opk).size ≤
      8200 + 14 * bits K_on + 10 * bits (min K_on S.N_dh) + 4 * bits K_ro ∧
    compLitSize (mkSendLegRecvHC S K_on K_ro opk) ≤ 420 := by
  let Γ0 : List PT := [.prod (.prod mkSendStTy recvQTy) idealShadowTy]
  let Γs : List PT := mkSendStTy :: Γ0
  let Γx : List PT := recvQTy :: Γs
  let Γsh : List PT := idealShadowTy :: Γx
  let Γsecb : List PT := .bool :: Γsh
  let Γidx : List PT := .nat :: Γsecb
  let Γsc : List PT := .nat :: Γidx
  let Γslots : List PT := slotOfSidTy :: Γsc
  let Γmst : List PT := authM5StateTy :: Γslots
  let Γp? : List PT := .opt preparedM5RecvTy :: Γmst
  let Γp : List PT := preparedM5RecvTy :: Γp?
  let Γsr : List PT := m5RecvSchedResTy :: Γp
  let Γtag : List PT := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvFinishTagTy :: Γsr
  let xV : Var Γx recvQTy := .zero
  let shV : Var Γsh idealShadowTy := .zero
  let idxV : Var Γidx .nat := .zero
  let slotsV : Var Γslots slotOfSidTy := .zero
  let mstV : Var Γmst authM5StateTy := .zero
  let pV : Var Γp preparedM5RecvTy := .zero
  let srV : Var Γsr m5RecvSchedResTy := .zero
  let tagV : Var Γtag _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvFinishTagTy := .zero
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hP := prepareAuthM5RecvHC_cost_le true S K_on opk (Δ := Γmst) mstV xV shV
    have hS := (evalRecvScheduleMkChalKC_bounds K_on K_ro (Δ := Γp) idxV slotsV mstV pV).1
    have hF := finishAuthM5RecvKC_cost_le true S K_on (Δ := Γtag) tagV (v srV)
    dsimp only [Γ0, Γs, Γx, Γsh, Γsecb, Γidx, Γsc, Γslots, Γmst, Γp?, Γp, Γsr, Γtag,
      xV, shV, idxV, slotsV, mstV, pV, srV, tagV] at hP hS hF
    simp only [mkSendLegRecvHC, letV, bindV, caseOptV, cost_letC, cost_liftPrimComp,
      mkStSecb, mkStIdx, mkStCount, mkStSlots, mkStMst, mkStMk, pmrTag, aNone,
      v, Ext.wk, Comp.cost, Expr.cost] at hF ⊢; omega
  · simp [mkSendLegRecvHC, letV, bindV, caseOptV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.queries,
      liftPrimComp_queries_r64_mk, prepareAuthM5RecvHC_r64_eq,
      (evalRecvScheduleMkChalKC_bounds K_on K_ro _ _ _ _).2.1, finishAuthM5RecvKC_r64_eq]
  · have hP := prepareAuthM5RecvHC_prim_le true S K_on opk (Δ := Γmst) mstV xV shV
    have hS := (evalRecvScheduleMkChalKC_bounds K_on K_ro (Δ := Γp) idxV slotsV mstV pV).2.2.1
    rw [queries_mkPrimW_eq] at hS
    have hF := finishAuthM5RecvKC_prim_le true S K_on (Δ := Γtag) tagV (v srV)
    dsimp only [Γ0, Γs, Γx, Γsh, Γsecb, Γidx, Γsc, Γslots, Γmst, Γp?, Γp, Γsr, Γtag,
      xV, shV, idxV, slotsV, mstV, pV, srV, tagV] at hP hS hF
    simp only [mkSendLegRecvHC, letV, bindV, caseOptV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      Comp.queries, liftPrimComp_queries_mkPrim_mk]; omega
  · have hP := (prepareAuthM5RecvHC_size_le true S K_on opk (Δ := Γmst) mstV xV shV).1
    have hS := (evalRecvScheduleMkChalKC_bounds K_on K_ro (Δ := Γp) idxV slotsV mstV pV).2.2.2.1
    have hF := (finishAuthM5RecvKC_size_le true S K_on (Δ := Γtag) tagV (v srV)).1
    dsimp only [Γ0, Γs, Γx, Γsh, Γsecb, Γidx, Γsc, Γslots, Γmst, Γp?, Γp, Γsr, Γtag,
      xV, shV, idxV, slotsV, mstV, pV, srV, tagV] at hP hS hF
    simp only [mkSendLegRecvHC, letV, bindV, caseOptV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      liftPrimComp_size_mk, mkStSecb, mkStIdx, mkStCount, mkStSlots, mkStMst, mkStMk, pmrTag, aNone,
      v, Ext.wk, Comp.size, Expr.size] at hF ⊢; omega
  · have hP := (prepareAuthM5RecvHC_size_le true S K_on opk (Δ := Γmst) mstV xV shV).2
    have hS := (evalRecvScheduleMkChalKC_bounds K_on K_ro (Δ := Γp) idxV slotsV mstV pV).2.2.2.2
    have hF := (finishAuthM5RecvKC_size_le true S K_on (Δ := Γtag) tagV (v srV)).2
    dsimp only [Γ0, Γs, Γx, Γsh, Γsecb, Γidx, Γsc, Γslots, Γmst, Γp?, Γp, Γsr, Γtag,
      xV, shV, idxV, slotsV, mstV, pV, srV, tagV] at hP hS hF
    simp only [mkSendLegRecvHC, letV, bindV, caseOptV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      liftPrimComp_litSize_mk, mkStSecb, mkStIdx, mkStCount, mkStSlots, mkStMst, mkStMk, pmrTag, aNone,
      v, Ext.wk, compLitSize, exprLitSize] at hF ⊢; omega

theorem mkSendKindInitCH_bounds (S : Setup) (b : QueryBudget) :
    (mkSendKindInitCH S b).cost ≤ 820 + 2 * bits (min b.q_total S.N_send_tot) ∧
    (mkSendKindInitCH S b).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight = 0 ∧
    (mkSendKindInitCH S b).size ≤ 2020 + 20 * bits (min b.q_total S.N_send_tot) := by
  rcases mkSendKindInitC_bounds S b with ⟨hC, hQ, hS⟩
  unfold mkSendKindInitCH
  rw [shadowInitC_cost, shadowInitC_queries, shadowInitC_size]
  simp only [Expr.cost, Expr.size]; exact ⟨by omega, hQ, by omega⟩

private theorem mkSendBaseArmC_bounds (S : Setup) {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
    {C R Q Sz Lt : ℕ}
    (hC : (step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (.zero : Var [authM5StateTy, .prod authM5StateTy arg] authM5StateTy)
      (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] arg)).cost ≤ C)
    (hR : (step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (.zero : Var [authM5StateTy, .prod authM5StateTy arg] authM5StateTy)
      (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] arg)).queries
      (fun _ => 0) (sampR64W rfl) ≤ R)
    (hQ : (step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (.zero : Var [authM5StateTy, .prod authM5StateTy arg] authM5StateTy)
      (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] arg)).queries
      primW primWS ≤ Q)
    (hSz : (step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (.zero : Var [authM5StateTy, .prod authM5StateTy arg] authM5StateTy)
      (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] arg)).size ≤ Sz)
    (hLt : compLitSize (step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (.zero : Var [authM5StateTy, .prod authM5StateTy arg] authM5StateTy)
      (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] arg)) ≤ Lt) :
    (mkSendBaseArmC S step).cost ≤ (3 * C + 78 * R + 120) / 2 ∧
    (mkSendBaseArmC S step).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q ∧
    (mkSendBaseArmC S step).size ≤ 10 * Sz + Lt + 150 := by
  rcases AuthM5KSendCost.mkSendBaseArmC_bounds S step hC hR hQ hSz hLt with ⟨h1, h2, h3⟩
  exact ⟨by omega, h2, h3⟩

private theorem mkSendArm_sendH_bounds (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (mkSendArm_sendH S F opk).cost ≤
      179500 + 5400 * F.K_on + 2100 * min F.K_on S.N_dh + 825 * F.K_ro + 8500 * bits F.K_cap ∧
    (mkSendArm_sendH S F opk).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      min F.K_on S.N_dh * 9 + 33 ∧
    (mkSendArm_sendH S F opk).size ≤
      58000 + 80 * bits F.K_on + 120 * bits (min F.K_on S.N_dh) + 20 * bits F.K_ro +
        4 * bits (avlHeightCap F.K_cap) := by
  rcases mkSendLegSendHC_bounds S F.K_on F.K_ro opk with ⟨hC, hR, hP, hS, hL⟩
  let eArg : Expr pqAtomicOps [authSendQAtomicTy, mkSendShadowStTy, shA, authQueryAtomicTy] _ :=
    .pair (.pair (.fst .v1) .v0) .v2
  let c1 : Comp pqAtomicOps pqPrfMkIface [authSendQAtomicTy, mkSendShadowStTy, shA, authQueryAtomicTy]
      (.prod (embedTy (.prod authRespTy mkSendStTy)) shA) :=
    liftM5Comp1 tlPrfMk (mkSendLegSendHC S F.K_on F.K_ro opk) eArg
  let c2 := syncMkSendShadowRespC F.K_cap
    (.v0 : Expr pqAtomicOps [embedTy (.prod authRespTy mkSendStTy), authSendQAtomicTy,
      mkSendShadowStTy, authQueryAtomicTy] _) (.snd .v2)
  have heC : eArg.cost ≤ 20 := by decide
  have heS : eArg.size ≤ 20 := by decide
  have hlC := liftM5Comp1_tlPrfMk_cost_le (mkSendLegSendHC S F.K_on F.K_ro opk) eArg
  have hlQ := liftM5Comp1_tlPrfMk_queries_le (mkSendLegSendHC S F.K_on F.K_ro opk) eArg
  rw [queries_mkPrimW_eq] at hlQ
  have hlS := liftM5Comp1_tlPrfMk_size_le (mkSendLegSendHC S F.K_on F.K_ro opk) eArg
  rcases syncMkSendShadowRespC_bounds F.K_cap
    (.v0 : Expr pqAtomicOps [embedTy (.prod authRespTy mkSendStTy), authSendQAtomicTy,
      mkSendShadowStTy, authQueryAtomicTy] _) (.snd .v2) with ⟨hSyC, hSyQ, hSyS⟩
  have h1C : c1.cost ≤ 177100 + 5400 * F.K_on + 2100 * min F.K_on S.N_dh + 825 * F.K_ro := by
    rw [hR] at hlC; dsimp only [c1]; omega
  have h2C : c2.cost ≤ 8500 * bits F.K_cap + 2200 := by
    refine hSyC.trans ?_; simp only [Expr.cost, Expr.v0, Expr.v2]; omega
  have h1S : c1.size ≤ 53500 + 80 * bits F.K_on + 120 * bits (min F.K_on S.N_dh) + 20 * bits F.K_ro := by
    dsimp only [c1]; omega
  have h2S : c2.size ≤ 4000 + 4 * bits (avlHeightCap F.K_cap) := by
    refine hSyS.trans ?_; simp only [Expr.size, Expr.v0, Expr.v2]; omega
  unfold mkSendArm_sendH
  refine ⟨?_, ?_, ?_⟩
  · exact (shadowBindC_cost_le_of c1 c2 h1C h2C).trans (by omega)
  · exact (shadowBindC_queries_le_of c1 c2 authChalIfacePrimQueryWeight samplerZeroQueryWeight
      (hlQ.trans hP) (le_of_eq hSyQ)).trans (by omega)
  · exact (shadowBindC_size_le_of c1 c2 h1S h2S).trans (by omega)

private theorem mkSendArm_recvH_bounds (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (mkSendArm_recvH S F opk).cost ≤
      135500 + 855 * F.K_on + 42300 * min F.K_on S.N_dh + 825 * F.K_ro + 8500 * bits F.K_cap ∧
    (mkSendArm_recvH S F opk).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      min F.K_on S.N_dh * 23 + 17 ∧
    (mkSendArm_recvH S F opk).size ≤
      87000 + 140 * bits F.K_on + 100 * bits (min F.K_on S.N_dh) + 40 * bits F.K_ro +
        4 * bits (avlHeightCap F.K_cap) := by
  rcases mkSendLegRecvHC_bounds S F.K_on F.K_ro opk with ⟨hC, hR, hP, hS, hL⟩
  let eArg : Expr pqAtomicOps [authRecvQAtomicTy, mkSendShadowStTy, shA, authQueryAtomicTy] _ :=
    .pair (.pair (.fst .v1) .v0) .v2
  let c1 : Comp pqAtomicOps pqPrfMkIface [authRecvQAtomicTy, mkSendShadowStTy, shA, authQueryAtomicTy]
      (.prod (embedTy (.prod authRespTy mkSendStTy)) shA) :=
    liftM5Comp1 tlPrfMk (mkSendLegRecvHC S F.K_on F.K_ro opk) eArg
  let c2 := syncMkSendShadowRespC F.K_cap
    (.v0 : Expr pqAtomicOps [embedTy (.prod authRespTy mkSendStTy), authRecvQAtomicTy,
      mkSendShadowStTy, authQueryAtomicTy] _) (.snd .v2)
  have heC : eArg.cost ≤ 20 := by decide
  have heS : eArg.size ≤ 20 := by decide
  have hlC := liftM5Comp1_tlPrfMk_cost_le (mkSendLegRecvHC S F.K_on F.K_ro opk) eArg
  have hlQ := liftM5Comp1_tlPrfMk_queries_le (mkSendLegRecvHC S F.K_on F.K_ro opk) eArg
  rw [queries_mkPrimW_eq] at hlQ
  have hlS := liftM5Comp1_tlPrfMk_size_le (mkSendLegRecvHC S F.K_on F.K_ro opk) eArg
  rcases syncMkSendShadowRespC_bounds F.K_cap
    (.v0 : Expr pqAtomicOps [embedTy (.prod authRespTy mkSendStTy), authRecvQAtomicTy,
      mkSendShadowStTy, authQueryAtomicTy] _) (.snd .v2) with ⟨hSyC, hSyQ, hSyS⟩
  have h1C : c1.cost ≤ 133000 + 855 * F.K_on + 42300 * min F.K_on S.N_dh + 825 * F.K_ro := by
    rw [hR] at hlC; dsimp only [c1]; omega
  have h2C : c2.cost ≤ 8500 * bits F.K_cap + 2200 := by
    refine hSyC.trans ?_; simp only [Expr.cost, Expr.v0, Expr.v2]; omega
  have h1S : c1.size ≤ 82800 + 140 * bits F.K_on + 100 * bits (min F.K_on S.N_dh) + 40 * bits F.K_ro := by
    dsimp only [c1]; omega
  have h2S : c2.size ≤ 4000 + 4 * bits (avlHeightCap F.K_cap) := by
    refine hSyS.trans ?_; simp only [Expr.size, Expr.v0, Expr.v2]; omega
  unfold mkSendArm_recvH
  refine ⟨?_, ?_, ?_⟩
  · exact (shadowBindC_cost_le_of c1 c2 h1C h2C).trans (by omega)
  · exact (shadowBindC_queries_le_of c1 c2 authChalIfacePrimQueryWeight samplerZeroQueryWeight
      (hlQ.trans hP) (le_of_eq hSyQ)).trans (by omega)
  · exact (shadowBindC_size_le_of c1 c2 h1S h2S).trans (by omega)

theorem mkSendArm_roQuery_cost_le (S : Setup) (F : AuthKindFuels) :
    (mkSendArm_roQuery S F).cost ≤ 4420 * bits F.K_cap + 1600 :=
  (mkSendArm_ro_bounds S F).1

theorem mkSendArm_roRootQuery_cost_le (S : Setup) (F : AuthKindFuels) :
    (mkSendArm_roRootQuery S F).cost ≤ 4420 * bits F.K_cap + 1600 :=
  (mkSendArm_ro_bounds S F).2.1

theorem mkSendKindFinishCH_bounds (S : Setup) (F : AuthKindFuels) :
    (mkSendKindFinishCH S F).cost ≤
      320 + min F.K_on S.N_dh * 630 + min F.K_on S.N_dh ^ 2 * 1632 +
        F.K_on * 150 + F.K_on ^ 2 * 14267 ∧
    (mkSendKindFinishCH S F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      min F.K_on S.N_dh * 5 ∧
    (mkSendKindFinishCH S F).size ≤
      6620 + 80 * bits F.K_on + 100 * bits (min F.K_on S.N_dh) := by
  rcases mkSendKindFinishC_bounds S F with ⟨hC, hQ, hS⟩
  unfold mkSendKindFinishCH
  rw [shadowFstC_cost, shadowFstC_queries, shadowFstC_size]
  exact ⟨by omega, hQ, by omega⟩

theorem mkSendKindHandleCH_bounds (S : Setup) (F : AuthKindFuels) :
    (mkSendKindHandleCH S F).cost ≤
      181500 + 15000 * F.K_on + 32768 * min F.K_on S.N_dh + 825 * F.K_ro + 8500 * bits F.K_cap ∧
    (mkSendKindHandleCH S F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      min F.K_on S.N_dh * 23 + 33 ∧
    (mkSendKindHandleCH S F).size ≤
      330000 + 540 * bits F.K_on + 440 * bits (min F.K_on S.N_dh) + 120 * bits F.K_ro +
        20 * bits (avlHeightCap F.K_cap) := by
  let a1 := mkSendBaseArmC S (fun mst u => m5InitPrin1KeyB true F.K_on mst u)
  let a2 := mkSendBaseArmC S (fun mst u => m5CorruptB true F.K_on mst u)
  let a3 := mkSendBaseArmC S (fun mst x => m5GenSpkB true F.K_on mst x)
  let a4 := mkSendBaseArmC S (fun mst x => m5GenOpkB true F.K_on mst x)
  let aRo := mkSendArm_roQuery S F
  let aRt := mkSendArm_roRootQuery S F
  let aRev : Comp pqAtomicOps pqPrfMkIface [.unit, mkSendShadowStTy, authQueryAtomicTy]
      (.prod (authCodec S).R mkSendShadowStTy) := .ret (.pair aNoneAtomicE .v1)
  let a12 := mkSendBaseArmC S (fun mst sk => m5RegisterB true mst sk)
  rcases mkSendBaseArmC_bounds S (fun mst u => m5InitPrin1KeyB true F.K_on mst u)
    (m5InitPrin1KeyB_cost_le true F.K_on _ _) (by rw [m5InitPrin1KeyB_r64_eq])
    (m5InitPrin1KeyB_prim_le true F.K_on _ _) (m5InitPrin1KeyB_size_le true F.K_on _ _).1
    (m5InitPrin1KeyB_size_le true F.K_on _ _).2 with ⟨h1C, h1Q, h1S⟩
  rcases mkSendBaseArmC_bounds S (fun mst u => m5CorruptB true F.K_on mst u)
    (m5CorruptB_cost_le true F.K_on _ _) (by rw [m5CorruptB_r64_eq])
    (by rw [m5CorruptB_prim_eq]) (m5CorruptB_size_le true F.K_on _ _).1
    (m5CorruptB_size_le true F.K_on _ _).2 with ⟨h2C, h2Q, h2S⟩
  rcases mkSendBaseArmC_bounds S (fun mst x => m5GenSpkB true F.K_on mst x)
    (m5GenSpkB_cost_le true F.K_on _ _) (m5GenSpkB_r64_le true F.K_on _ _)
    (m5GenSpkB_prim_le true F.K_on _ _) (m5GenSpkB_size_le true F.K_on _ _).1
    (m5GenSpkB_size_le true F.K_on _ _).2 with ⟨h3C, h3Q, h3S⟩
  rcases mkSendBaseArmC_bounds S (fun mst x => m5GenOpkB true F.K_on mst x)
    (m5GenOpkB_cost_le true F.K_on _ _) (by rw [m5GenOpkB_r64_eq])
    (m5GenOpkB_prim_le true F.K_on _ _) (m5GenOpkB_size_le true F.K_on _ _).1
    (m5GenOpkB_size_le true F.K_on _ _).2 with ⟨h4C, h4Q, h4S⟩
  rcases mkSendBaseArmC_bounds S (fun mst sk => m5RegisterB true mst sk)
    (m5RegisterB_cost_le true _ _) (by rw [m5RegisterB_r64_eq])
    (m5RegisterB_prim_le true _ _) (m5RegisterB_size_le true _ _).1
    (m5RegisterB_size_le true _ _).2 with ⟨h12C, h12Q, h12S⟩
  rcases mkSendArm_sendH_bounds S F true with ⟨hSTC, hSTQ, hSTS⟩
  rcases mkSendArm_sendH_bounds S F false with ⟨hSFC, hSFQ, hSFS⟩
  rcases mkSendArm_recvH_bounds S F true with ⟨hRTC, hRTQ, hRTS⟩
  rcases mkSendArm_recvH_bounds S F false with ⟨hRFC, hRFQ, hRFS⟩
  rcases mkSendArm_ro_bounds S F with ⟨hRoC, hRtC, hRoQ, hRtQ, hRoS, hRtS⟩
  have hRevC : aRev.cost ≤ 30 := by
    have hA := aNoneAtomicE_cost_le (Γ := [.unit, mkSendShadowStTy, authQueryAtomicTy])
    change (aNoneAtomicE (Γ := [.unit, mkSendShadowStTy, authQueryAtomicTy])).cost + 1 + 1 + 1 ≤ 30
    omega
  have hRevS : aRev.size ≤ 30 := by
    have hA := aNoneAtomicE_size_le (Γ := [.unit, mkSendShadowStTy, authQueryAtomicTy])
    change (aNoneAtomicE (Γ := [.unit, mkSendShadowStTy, authQueryAtomicTy])).size + 1 + 1 + 1 ≤ 30
    omega
  have hMd : min F.K_on S.N_dh ≤ F.K_on := Nat.min_le_left _ _
  let B0 := 180500 + 15000 * F.K_on + 32768 * min F.K_on S.N_dh + 825 * F.K_ro + 8500 * bits F.K_cap
  have hEq : mkSendKindHandleCH S F =
      AuthCoreK.dispatchAuthQ (Expr.v1 : Expr pqAtomicOps [mkSendShadowStHTy, (authCodec S).Q] _)
        (AuthShadowWrapH.shadowArmC (sh := shA) a1) (AuthShadowWrapH.shadowArmC (sh := shA) a2)
        (AuthShadowWrapH.shadowArmC (sh := shA) a3) (AuthShadowWrapH.shadowArmC (sh := shA) a4)
        (mkSendArm_sendH S F true) (mkSendArm_sendH S F false)
        (mkSendArm_recvH S F true) (mkSendArm_recvH S F false)
        (AuthShadowWrapH.shadowArmC (sh := shA) aRo) (AuthShadowWrapH.shadowArmC (sh := shA) aRt)
        (AuthShadowWrapH.shadowArmC (sh := shA) aRev) (AuthShadowWrapH.shadowArmC (sh := shA) a12) := rfl
  refine ⟨?_, ?_, ?_⟩
  · have hD := dispatchAuthQ_cost_le (B := B0)
      (qE := (Expr.v1 : Expr pqAtomicOps [mkSendShadowStHTy, (authCodec S).Q] _))
      (AuthShadowWrapH.shadowArmC (sh := shA) a1) (AuthShadowWrapH.shadowArmC (sh := shA) a2)
      (AuthShadowWrapH.shadowArmC (sh := shA) a3) (AuthShadowWrapH.shadowArmC (sh := shA) a4)
      (mkSendArm_sendH S F true) (mkSendArm_sendH S F false)
      (mkSendArm_recvH S F true) (mkSendArm_recvH S F false)
      (AuthShadowWrapH.shadowArmC (sh := shA) aRo) (AuthShadowWrapH.shadowArmC (sh := shA) aRt)
      (AuthShadowWrapH.shadowArmC (sh := shA) aRev) (AuthShadowWrapH.shadowArmC (sh := shA) a12)
      (le_trans (shadowArmC_cost_le_of a1 h1C) (by omega))
      (le_trans (shadowArmC_cost_le_of a2 h2C) (by omega))
      (le_trans (shadowArmC_cost_le_of a3 h3C) (by omega))
      (le_trans (shadowArmC_cost_le_of a4 h4C) (by omega))
      (le_trans hSTC (by omega)) (le_trans hSFC (by omega))
      (le_trans hRTC (by omega)) (le_trans hRFC (by omega))
      (le_trans (shadowArmC_cost_le_of aRo hRoC) (by omega))
      (le_trans (shadowArmC_cost_le_of aRt hRtC) (by omega))
      (le_trans (shadowArmC_cost_le_of aRev hRevC) (by omega))
      (le_trans (shadowArmC_cost_le_of a12 h12C) (by omega))
    rw [hEq]; clear h1C h1Q h1S h2C h2Q h2S h3C h3Q h3S h4C h4Q h4S
      hSTC hSTQ hSTS hSFC hSFQ hSFS hRTC hRTQ hRTS hRFC hRFQ hRFS
      hRoC hRoQ hRoS hRtC hRtQ hRtS hRevC hRevS h12C h12Q h12S hMd
    simp only [Expr.cost, Expr.v1, B0] at hD ⊢; omega
  · have hD := dispatchAuthQ_queries_le
      (qE := (Expr.v1 : Expr pqAtomicOps [mkSendShadowStHTy, (authCodec S).Q] _))
      (AuthShadowWrapH.shadowArmC (sh := shA) a1) (AuthShadowWrapH.shadowArmC (sh := shA) a2)
      (AuthShadowWrapH.shadowArmC (sh := shA) a3) (AuthShadowWrapH.shadowArmC (sh := shA) a4)
      (mkSendArm_sendH S F true) (mkSendArm_sendH S F false)
      (mkSendArm_recvH S F true) (mkSendArm_recvH S F false)
      (AuthShadowWrapH.shadowArmC (sh := shA) aRo) (AuthShadowWrapH.shadowArmC (sh := shA) aRt)
      (AuthShadowWrapH.shadowArmC (sh := shA) aRev) (AuthShadowWrapH.shadowArmC (sh := shA) a12)
      authChalIfacePrimQueryWeight samplerZeroQueryWeight (Q := min F.K_on S.N_dh * 23 + 33)
      (le_trans (shadowArmC_queries_le_of (sh := shA) a1 authChalIfacePrimQueryWeight samplerZeroQueryWeight h1Q) (by omega))
      (le_trans (shadowArmC_queries_le_of (sh := shA) a2 authChalIfacePrimQueryWeight samplerZeroQueryWeight h2Q) (by omega))
      (le_trans (shadowArmC_queries_le_of (sh := shA) a3 authChalIfacePrimQueryWeight samplerZeroQueryWeight h3Q) (by omega))
      (le_trans (shadowArmC_queries_le_of (sh := shA) a4 authChalIfacePrimQueryWeight samplerZeroQueryWeight h4Q) (by omega))
      (le_trans hSTQ (by omega)) (le_trans hSFQ (by omega))
      (le_trans hRTQ (by omega)) (le_trans hRFQ (by omega))
      (le_trans (shadowArmC_queries_le_of (sh := shA) aRo authChalIfacePrimQueryWeight samplerZeroQueryWeight (le_of_eq hRoQ)) (by omega))
      (le_trans (shadowArmC_queries_le_of (sh := shA) aRt authChalIfacePrimQueryWeight samplerZeroQueryWeight (le_of_eq hRtQ)) (by omega))
      (shadowArmC_queries_le_of (sh := shA) aRev authChalIfacePrimQueryWeight samplerZeroQueryWeight (by simp [aRev, Comp.queries]))
      (le_trans (shadowArmC_queries_le_of (sh := shA) a12 authChalIfacePrimQueryWeight samplerZeroQueryWeight h12Q) (by omega))
    rw [hEq]; exact hD
  · have hD := dispatchAuthQ_size_le_of_arms
      (qE := (Expr.v1 : Expr pqAtomicOps [mkSendShadowStHTy, (authCodec S).Q] _))
      (AuthShadowWrapH.shadowArmC (sh := shA) a1) (AuthShadowWrapH.shadowArmC (sh := shA) a2)
      (AuthShadowWrapH.shadowArmC (sh := shA) a3) (AuthShadowWrapH.shadowArmC (sh := shA) a4)
      (mkSendArm_sendH S F true) (mkSendArm_sendH S F false)
      (mkSendArm_recvH S F true) (mkSendArm_recvH S F false)
      (AuthShadowWrapH.shadowArmC (sh := shA) aRo) (AuthShadowWrapH.shadowArmC (sh := shA) aRt)
      (AuthShadowWrapH.shadowArmC (sh := shA) aRev) (AuthShadowWrapH.shadowArmC (sh := shA) a12)
      (shadowArmC_size_le_of (sh := shA) a1 h1S)
      (shadowArmC_size_le_of (sh := shA) a2 h2S)
      (shadowArmC_size_le_of (sh := shA) a3 h3S)
      (shadowArmC_size_le_of (sh := shA) a4 h4S)
      hSTS hSFS hRTS hRFS
      (shadowArmC_size_le_of (sh := shA) aRo hRoS)
      (shadowArmC_size_le_of (sh := shA) aRt hRtS)
      (shadowArmC_size_le_of (sh := shA) aRev hRevS)
      (shadowArmC_size_le_of (sh := shA) a12 h12S)
    rw [hEq]; clear h1C h1Q h1S h2C h2Q h2S h3C h3Q h3S h4C h4Q h4S
      hSTC hSTQ hSTS hSFC hSFQ hSFS hRTC hRTQ hRTS hRFC hRFQ hRFS
      hRoC hRoQ hRoS hRtC hRtQ hRtS hRevC hRevS h12C h12Q h12S hMd
    simp only [Expr.size, Expr.v1] at hD ⊢; omega

theorem prfMkSend1KeyKindProgH_handleCost_le_RAM (S : Setup) (b : QueryBudget) :
    (prfMkSend1KeyKindProgH S b).handle.cost ≤ stepCostBudgetRAM S b := by
  dsimp only [prfMkSend1KeyKindProgH]
  set F := AuthKindFuels.ofBudget S b
  have hH := (mkSendKindHandleCH_bounds S F).1
  have hKon : F.K_on ≤ b.q_total := AuthKindFuels.K_on_le_q_total S b
  have hKro : F.K_ro ≤ b.q_total := AuthKindFuels.K_ro_le_q_total S b
  have hKdh : min F.K_on S.N_dh ≤ min b.q_total S.N_dh := by omega
  have hCap : bits F.K_cap ≤ b.q_total + 3 := ofBudget_bits_K_cap_le S b
  have hq2 : b.q_total ≤ b.q_total ^ 2 := by nlinarith
  have hMinQ : min b.q_total S.N_dh ≤ b.q_total := Nat.min_le_left _ _
  refine le_trans ?_ (stepCostBudget_ge_lead S b)
  omega

theorem prfMkSend1KeyKindProgH_totalCost_le_RAM (S : Setup) (b : QueryBudget) :
    (prfMkSend1KeyKindProgH S b).totalCost b.q_total ≤ stepCostBudgetRAM S b := by
  dsimp only [prfMkSend1KeyKindProgH, CostedReduction.totalCost]
  set F := AuthKindFuels.ofBudget S b
  have hInit := (mkSendKindInitCH_bounds S b).1
  have hLog := bits_min_send_le_log_sess S b
  have hHandle := (mkSendKindHandleCH_bounds S F).1
  have hFin := (mkSendKindFinishCH_bounds S F).1
  have hKon : F.K_on ≤ b.q_total := AuthKindFuels.K_on_le_q_total S b
  have hKro : F.K_ro ≤ b.q_total := AuthKindFuels.K_ro_le_q_total S b
  have hKdh : min F.K_on S.N_dh ≤ min b.q_total S.N_dh := by omega
  have hCap : bits F.K_cap ≤ b.q_total + 3 := ofBudget_bits_K_cap_le S b
  have hCodec : (authCodec S).codecCost = 32 := rfl
  rw [hCodec, Nat.max_eq_right (by omega)]
  have hStep : (mkSendKindHandleCH S F).cost + 32 ≤
      207100 + 24325 * b.q_total + 32768 * min b.q_total S.N_dh := by omega
  have hMul : b.q_total * ((mkSendKindHandleCH S F).cost + 32) ≤
      207100 * b.q_total + 24325 * b.q_total ^ 2 +
        32768 * (b.q_total * min b.q_total S.N_dh) := by
    calc b.q_total * ((mkSendKindHandleCH S F).cost + 32)
      _ ≤ b.q_total * (207100 + 24325 * b.q_total + 32768 * min b.q_total S.N_dh) :=
        Nat.mul_le_mul_left b.q_total hStep
      _ = 207100 * b.q_total + 24325 * b.q_total ^ 2 +
            32768 * (b.q_total * min b.q_total S.N_dh) := by ring
  have hKdhSq : (min F.K_on S.N_dh) ^ 2 ≤ (min b.q_total S.N_dh) ^ 2 := Nat.pow_le_pow_left hKdh 2
  have hKonSq : F.K_on ^ 2 ≤ b.q_total ^ 2 := Nat.pow_le_pow_left hKon 2
  refine le_trans ?_ (stepCostBudget_ge_lead S b)
  omega

theorem prfMkSend1KeyKindProgH_q_prim (S : Setup) (b : QueryBudget) :
    (prfMkSend1KeyKindProgH S b).totalQueries authChalIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤
      primQueryBudget S b := by
  dsimp only [prfMkSend1KeyKindProgH, CostedReduction.totalQueries]
  set F := AuthKindFuels.ofBudget S b
  have hInit := (mkSendKindInitCH_bounds S b).2.1
  have hH := (mkSendKindHandleCH_bounds S F).2.1
  have hFin := (mkSendKindFinishCH_bounds S F).2.1
  have hMin : min F.K_on S.N_dh ≤ S.N_dh := Nat.min_le_right _ _
  have hMul : b.q_total * (mkSendKindHandleCH S F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      b.q_total * (S.N_dh * 23 + 33) :=
    Nat.mul_le_mul_left b.q_total (by omega)
  unfold primQueryBudget
  nlinarith

theorem prfMkSend1KeyKindProgH_size_le (S : Setup) (b : QueryBudget) :
    (prfMkSend1KeyKindProgH S b).size ≤
      reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) := by
  dsimp only [prfMkSend1KeyKindProgH, CostedReduction.size]
  rcases ofBudget_size_bits_m5 S b with ⟨hkon, hkro, hsend, hmdh, havl⟩
  set F := AuthKindFuels.ofBudget S b
  have hInit := (mkSendKindInitCH_bounds S b).2.2
  have hH := (mkSendKindHandleCH_bounds S F).2.2
  have hFin := (mkSendKindFinishCH_bounds S F).2.2
  unfold reductionSizeBudget
  omega

end MkSendHBounds

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendHCost
