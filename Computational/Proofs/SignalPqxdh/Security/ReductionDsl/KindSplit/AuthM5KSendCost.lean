/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend -- proof-setup: allow-public-import
public import Computational.Proofs.LegacySpec.Pqxdh.Security.Auth.Headline -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.AtomicSizeHonest
import Computational.Proofs.ReductionDsl.KindedDispatch
import Computational.Proofs.SignalPqxdh.AtomicLift
import Computational.Proofs.SignalPqxdh.PqFixFacts
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendFix

/-!
# Syntactic Cost, Query, Size, Block, and Per-Kind Bounds for `ckSend` and `mkSend`

Proves all `Auth1KeyCostedReductionBounds` obligations (`totalCost`, `q_prim`, `size`,
`GRedBlockBounded`, and `CostBoundedByKind` against `stepCostBudgetSplit`) for
`prfCkSend1KeyKindProg` and `prfMkSend1KeyKindProg`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendCost

open _root_.SignalPqxdh (Setup QueryBudget authMaxMsgLen authMaxWireLen)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface pqChalIface B PSamp PTag
  chalIfacePrimQueryWeight)
open _root_.SignalPqxdh.Costed (authCodec pqAuthPrimIface pqPrfMkIface)
open _root_.SignalPqxdh.Security (stepCostBudget stepCostBudgetSplit primQueryBudget
  GRedBlockBounded authQueryKind authKindCounts
  authPrimIfacePrimQueryWeight authChalIfacePrimQueryWeight samplerZeroQueryWeight)
open _root_.ReductionDsl (Ty Var Expr Comp CostedReduction bits bits_mono reductionSizeBudget
  pqAtomicSig pqAtomicOps PB)
open _root_.Computational.Proofs.ReductionDsl.AtomicSizeHonest (pqAtomicSamplers_sizeHonest)
open _root_.Computational.Proofs.ReductionDsl.KindedDispatch (costBoundedByKind_fin2_of_armCosts)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (
  avlHeightCap)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  embedTy mapComp tlAuthPrim tlPrfMk aiAuthPrim aiPrfMk sampR64W
  mapComp_cost_two_mul_le mapComp_queries_le mapComp_size_le
  tlAuthPrim_primW tlAuthPrim_sizeLe tlPrfMk_primW tlPrfMk_sizeLe
  exprLitSize compLitSize pqOpLitSize
  one_le_pqAuthPrimIface_qCost one_le_pqAuthChalIface_qCost
  one_le_msgKeyPrfOracle_qCost one_le_pqAtomicSamplers_sCost
  gredBlockBounded_atomic_of_totalCost_le)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (
  PT Ext v bindV letV caseOptV eFind eCaseOpt eCaseSum
  natEq natLt nat2Eq sidEq isSomeE firstMsgADE saltBytesE sameSaltKeyE
  litB catB takeKB bytesBeq
  samplePrim sampleChal queryPrim queryDeriveMk liftPrimComp primW primWS
  sendQTy recvQTy msgKeysTy authRespTy preKeyBundleTy idealAuthSessionTy sessionIdTy
  peIkAPk pkbIkB pkbOpkB? pkmPqRatchetMsg pkmAeadCt
  iasSid iasSpqrSalt? iasDrKey iasRk1 iasMkSeed iasCk1_1 iasMsgKeys
  asRoCache asRootRoCache ahsBase aNone emptyAuthHybridStE emptyAuthStE ahsMk stMk
  bits_0 bits_1 bits_32 authMaxMsgLen_val authMaxWireLen_val
  cost_samplePrim cost_sampleChal cost_queryPrim cost_queryDeriveMk cost_letC queries_letC
  cost_liftPrimComp firstMsgADE_cost saltBytesE_cost sameSaltKeyE_cost sidEq_cost)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels roBothAvlTy emptyRoBothAvlE aNoneAtomicE
  authQueryAtomicTy authSendQAtomicTy authRecvQAtomicTy authRespAtomicTy)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCost (
  ofBudget_bits_K_cap_le)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase (
  dispatchAuthQ_v1_costAt_kind0_le dispatchAuthQ_v1_costAt_kind1_le
  dispatchAuthQ_cost_le dispatchAuthQ_queries_le dispatchAuthQ_size_le
  syncRoBothC_queries_zero syncRoBothC_cost_le syncRoBothC_size_le avl_split_budget_le)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (
  authM5StateTy RSM5 m5Hyb m5Base m5Irc m5Mkc m5Upd emptyAuthM5StateE m5RoCacheE m5RootRoCacheE
  roM5ShadowArmC roRootM5ShadowArmC liftM5Comp1 liftM5PrimChal1
  m5InitPrin1KeyB m5CorruptB m5GenSpkB m5GenOpkB m5RegisterB
  preparedM5SendTy pmsSid pmsUEntry pmsIsIdeal pmsBundle pmsEphAPk pmsSpqrCoins
  pmsDrKey pmsCk1_0 pmsMsgPlain m5PersistPreparedSendE finishAuthM5SendNoPE prepareAuthM5SendKC
  m5RecvSchedResTy preparedM5RecvTy pmrAd pmrMsg pmrMatched? pmrSameEph pmrHstDec pmrTag
  prepareAuthM5RecvKC finishAuthM5RecvKC evalMkSaltCacheKC evalRecvScheduleG3_7KC
  finalizeAuthM5ClosedKC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseCost (
  liftPrimComp_size liftPrimComp_litSize liftPrimComp_queries
  liftM5Comp1_cost_two_mul_le liftM5Comp1_size_le liftM5Comp1_queries_le
  liftM5PrimChal1_cost_two_mul_le liftM5PrimChal1_size_le liftM5PrimChal1_queries_le
  m5RoCacheE_cost m5RootRoCacheE_cost m5RoCacheE_size m5RootRoCacheE_size
  roM5ShadowArmC_queries_zero roM5ShadowArmC_cost_le roM5ShadowArmC_size_le
  roRootM5ShadowArmC_queries_zero roRootM5ShadowArmC_cost_le roRootM5ShadowArmC_size_le
  syncM5ShadowRespC_queries_zero syncM5ShadowRespC_cost_le syncM5ShadowRespC_size_le
  m5InitPrin1KeyB_cost_le m5CorruptB_cost_le m5GenSpkB_cost_le m5GenOpkB_cost_le m5RegisterB_cost_le
  m5InitPrin1KeyB_r64_eq m5CorruptB_r64_eq m5GenSpkB_r64_le m5GenOpkB_r64_eq m5RegisterB_r64_eq
  m5InitPrin1KeyB_prim_le m5CorruptB_prim_eq m5GenSpkB_prim_le m5GenOpkB_prim_le m5RegisterB_prim_le
  m5InitPrin1KeyB_size_le m5CorruptB_size_le m5GenSpkB_size_le m5GenOpkB_size_le m5RegisterB_size_le
  m5PersistPreparedSendE_cost finishAuthM5SendNoPE_cost
  m5PersistPreparedSendE_size_le finishAuthM5SendNoPE_size_le
  prepareAuthM5SendKC_cost_le prepareAuthM5SendKC_r64_eq prepareAuthM5SendKC_prim_le prepareAuthM5SendKC_size_le
  prepareAuthM5RecvKC_cost_le prepareAuthM5RecvKC_r64_eq prepareAuthM5RecvKC_prim_le prepareAuthM5RecvKC_size_le
  finishAuthM5RecvKC_cost_le finishAuthM5RecvKC_r64_eq finishAuthM5RecvKC_prim_le finishAuthM5RecvKC_size_le
  evalMkSaltCacheKC_cost_le evalMkSaltCacheKC_r64_eq evalMkSaltCacheKC_prim_eq evalMkSaltCacheKC_size_le
  evalRecvScheduleG3_7KC_cost_le evalRecvScheduleG3_7KC_r64_eq evalRecvScheduleG3_7KC_prim_le
  evalRecvScheduleG3_7KC_size_le
  finalizeAuthM5ClosedKC_cost_le finalizeAuthM5ClosedKC_r64_eq finalizeAuthM5ClosedKC_prim_le
  finalizeAuthM5ClosedKC_size_le)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend (
  ckSendStTy ckSendShadowStTy ckStSecb ckStIdx ckStCount ckStChal ckStMst ckStMk
  ckAtomMstE ckAtomSetMstE ckAtomRebuildShadowE
  sampleCkSendKC finishPreparedSendCkKC ckSendLegSendC ckSendLegRecvC ckSendInitDslK
  ckSendKindInitC syncCkSendShadowRespC ckSendBaseArmC
  ckSendArm_send ckSendArm_recv ckSendArm_roQuery ckSendArm_roRootQuery
  ckSendKindHandleC ckSendKindFinishC prfCkSend1KeyKindProg
  slotOfSidTy mkSendStTy mkSendShadowStTy mkStSecb mkStIdx mkStCount mkStSlots mkStMst mkStMk
  mkAtomMstE mkAtomSetMstE mkAtomRebuildShadowE
  sampleCkG3_7KC sampleMkSendChalKC finishPreparedSendMkChalKC
  evalTypeAMkChalKC evalTypeARecvMkChalKC evalRecvScheduleMkChalKC
  mkSendLegSendC mkSendLegRecvC mkSendInitDslK
  mkSendKindInitC syncMkSendShadowRespC mkSendBaseArmC
  mkSendArm_send mkSendArm_recv mkSendArm_roQuery mkSendArm_roRootQuery
  mkSendKindHandleC mkSendKindFinishC prfMkSend1KeyKindProg)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendFix (
  prfCkSend1KeyKindProg_fix prfMkSend1KeyKindProg_fix)

/-! ## Section 0: Shared Small Arithmetic & Budget Helpers -/

theorem emptyRoBothAvlE_size_le {Γ : List (Ty pqAtomicSig)} :
    (emptyRoBothAvlE (Γ := Γ)).size ≤ 500 := by
  have h : (emptyRoBothAvlE (Γ := Γ)).size = (emptyRoBothAvlE (Γ := [])).size := rfl
  rw [h]; decide

theorem emptyRoBothAvlE_cost_le {Γ : List (Ty pqAtomicSig)} :
    (emptyRoBothAvlE (Γ := Γ)).cost ≤ 600 := by
  have h : (emptyRoBothAvlE (Γ := Γ)).cost = (emptyRoBothAvlE (Γ := [])).cost := rfl
  rw [h]; decide

theorem aNoneAtomicE_cost_le {Γ : List (Ty pqAtomicSig)} :
    (aNoneAtomicE (Γ := Γ)).cost ≤ 20 := by
  have h : (aNoneAtomicE (Γ := Γ)).cost = (aNoneAtomicE (Γ := [])).cost := rfl
  rw [h]; decide

theorem aNoneAtomicE_size_le {Γ : List (Ty pqAtomicSig)} :
    (aNoneAtomicE (Γ := Γ)).size ≤ 20 := by
  have h : (aNoneAtomicE (Γ := Γ)).size = (aNoneAtomicE (Γ := [])).size := rfl
  rw [h]; decide

theorem bits_le_bits_stepCostBudget (S : Setup) (b : QueryBudget) {n : ℕ}
    (hn : n ≤ 65536 * (b.q_total + 1)) : bits n ≤ bits (stepCostBudget S b) := by
  apply bits_mono
  have h1 : 65536 * (b.q_total + 1) ≤ 2 ^ 16 * (b.q_total + 1) * (b.q_total + 1) :=
    Nat.le_mul_of_pos_right (2 ^ 16 * (b.q_total + 1)) (Nat.succ_pos b.q_total)
  have h2 : 2 ^ 16 * (b.q_total + 1) * (b.q_total + 1) ≤ stepCostBudget S b := by
    refine le_trans ?_ (_root_.SignalPqxdh.Security.le_stepCostBudget_of_lead_le
      _root_.SignalPqxdh.Security.two_pow_16_le_stepCostLead _ _)
    exact le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _)
      (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
  omega

theorem ofBudget_size_bits_m5 (S : Setup) (b : QueryBudget) :
    let F := AuthKindFuels.ofBudget S b
    let B := bits (stepCostBudget S b)
    bits F.K_on ≤ B ∧ bits F.K_ro ≤ B ∧
      bits (min b.q_total S.N_send_tot) ≤ B ∧
      bits (min F.K_on S.N_dh) ≤ B ∧
      bits (avlHeightCap F.K_cap) ≤ B := by
  dsimp only
  have hq : bits b.q_total ≤ bits (stepCostBudget S b) :=
    bits_le_bits_stepCostBudget S b (by omega)
  have hkon : bits (AuthKindFuels.ofBudget S b).K_on ≤ bits (stepCostBudget S b) :=
    (bits_mono (AuthKindFuels.K_on_le_q_total S b)).trans hq
  have hkro : bits (AuthKindFuels.ofBudget S b).K_ro ≤ bits (stepCostBudget S b) :=
    (bits_mono (AuthKindFuels.K_ro_le_q_total S b)).trans hq
  have hsend : bits (min b.q_total S.N_send_tot) ≤ bits (stepCostBudget S b) :=
    (bits_mono (Nat.min_le_left _ _)).trans hq
  have hmdh : bits (min (AuthKindFuels.ofBudget S b).K_on S.N_dh) ≤ bits (stepCostBudget S b) :=
    (bits_mono (Nat.min_le_left _ _)).trans hkon
  have havl : bits (avlHeightCap (AuthKindFuels.ofBudget S b).K_cap) ≤
      bits (stepCostBudget S b) := by
    have hbk := ofBudget_bits_K_cap_le S b
    exact bits_le_bits_stepCostBudget S b (by unfold avlHeightCap; omega)
  exact ⟨hkon, hkro, hsend, hmdh, havl⟩

theorem stepCostBudget_ge_lead (S : Setup) (b : QueryBudget) :
    498016 * b.q_total ^ 2 + 996032 * b.q_total + 498016 +
        32768 * (b.q_total * min b.q_total S.N_dh) + 32768 * min b.q_total S.N_dh +
        1024 * Nat.log 2 S.N_sess_tot + 2048 * (min b.q_total S.N_dh) ^ 2 ≤
      stepCostBudget S b := by
  refine le_trans ?_ (_root_.SignalPqxdh.Security.le_stepCostBudget_of_lead_le
    _root_.SignalPqxdh.Security.stepCostLead_floor_le S b)
  have hEq : 498016 * (b.q_total + 1) * (b.q_total + 1) +
        2 ^ 15 * (b.q_total + 1) * (min b.q_total S.N_dh + min b.q_total S.N_sess_tot) +
        2 ^ 10 * (b.q_total + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) +
        2 ^ 11 * min b.q_total S.N_dh ^ 2 +
        2 ^ 8 * min b.q_total S.N_dh * min b.q_total S.N_sess_tot =
      (498016 * b.q_total ^ 2 + 996032 * b.q_total + 498016 +
        32768 * (b.q_total * min b.q_total S.N_dh) + 32768 * min b.q_total S.N_dh +
        1024 * Nat.log 2 S.N_sess_tot + 2048 * (min b.q_total S.N_dh) ^ 2) +
      (32768 * (b.q_total * min b.q_total S.N_sess_tot) + 32768 * min b.q_total S.N_sess_tot +
        1024 * (b.q_total * Nat.log 2 S.N_dh) + 1024 * Nat.log 2 S.N_dh +
        1024 * (b.q_total * Nat.log 2 S.N_sess_tot) +
        256 * (min b.q_total S.N_dh * min b.q_total S.N_sess_tot)) := by ring
  rw [hEq]; exact Nat.le_add_right _ _

theorem bits_min_send_le_log_sess (S : Setup) (b : QueryBudget) :
    bits (min b.q_total S.N_send_tot) ≤ Nat.log 2 S.N_sess_tot + 2 := by
  have h1 : min b.q_total S.N_send_tot ≤ S.N_sess_tot :=
    le_trans (Nat.min_le_right _ _) (by unfold _root_.SignalPqxdh.Setup.N_sess_tot; omega)
  have h2 : bits (min b.q_total S.N_send_tot) ≤ bits S.N_sess_tot := bits_mono h1
  unfold bits at h2 ⊢
  omega

private theorem sampR64W_prim_bool : sampR64W (I := pqPrimIface) rfl PSamp.bool = 0 := rfl
private theorem sampR64W_prim_index (n : ℕ) : sampR64W (I := pqPrimIface) rfl (PSamp.index n) = 0 := rfl
private theorem sampR64W_prim_bytes32 : sampR64W (I := pqPrimIface) rfl PSamp.bytes32 = 0 := rfl
private theorem sampR64W_mk_bool :
    sampR64W (I := _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface) rfl PSamp.bool = 0 := rfl
private theorem sampR64W_mk_index (n : ℕ) :
    sampR64W (I := _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface) rfl (PSamp.index n) = 0 := rfl
private theorem sampR64W_mk_msgKeys80 :
    sampR64W (I := _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface) rfl PSamp.msgKeys80 = 0 := rfl

private abbrev spqrSendOutTy : PT :=
  .prod (B 32) (.prod (.opt (B 32)) (B authMaxWireLen))

private theorem pqxdhOps_opSize_inl (o : _root_.SignalPqxdh.LegacyCosted.BOp) :
    pqxdhOps.opSize (@Sum.inl _root_.SignalPqxdh.LegacyCosted.BOp _root_.SignalPqxdh.LegacyCosted.UOp o) = 0 := rfl

theorem firstMsgADE_size_le {Γ : List PT}
    (ikA ikB eph : Expr pqxdhOps Γ (B 32)) (pq : Expr pqxdhOps Γ (B authMaxWireLen)) :
    (firstMsgADE ikA ikB eph pq).size ≤ ikA.size + ikB.size + eph.size + 3 * pq.size + 120 ∧
    exprLitSize (firstMsgADE ikA ikB eph pq) ≤
      exprLitSize ikA + exprLitSize ikB + exprLitSize eph + 3 * exprLitSize pq + 20 := by
  have hL1 : ([68] : List UInt8).length = 1 := rfl
  have hL4 : ([16, 0, 24, 0] : List UInt8).length = 4 := rfl
  have hL0 : ([] : List UInt8).length = 0 := rfl
  simp only [firstMsgADE, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.encEC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesCons,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesVarint,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesLen,
    natEq, catB, litB, Expr.size, exprLitSize, pqOpLitSize,
    pqxdhOps, _root_.ReductionDsl.Ops.sum, _root_.SignalPqxdh.LegacyCosted.pqBytesOps,
    Sum.elim_inl, bits_0, hL1, hL4, hL0]
  omega

/-! ## Section 1: `prfCkSend1KeyKindProg` Cost, Query, Size, Block, and Per-Kind Bounds -/

section CkSendBounds

theorem sampleCkSendKC_cost_le {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (idx : Var Γ₁ .nat) (sc : Var Γ₂ .nat) (chalP : Var Γ₃ (.prod (B 32) (B 32)))
    (p : Var Γ₄ preparedM5SendTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (sampleCkSendKC idx sc chalP p (Δ := Δ)).cost ≤ 600 := by
  simp only [sampleCkSendKC, pmsIsIdeal, pmsCk1_0, natLt, natEq, bindV,
    cost_samplePrim, cost_queryPrim, PSamp.cost, _root_.SignalPqxdh.LegacyCosted.Ty.wd,
    PNat.val_ofNat, v, Comp.cost, Expr.cost]
  omega

theorem sampleCkSendKC_r64_eq {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (idx : Var Γ₁ .nat) (sc : Var Γ₂ .nat) (chalP : Var Γ₃ (.prod (B 32) (B 32)))
    (p : Var Γ₄ preparedM5SendTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (sampleCkSendKC idx sc chalP p (Δ := Δ)).queries (fun _ => 0) (sampR64W rfl) = 0 := by
  simp [sampleCkSendKC, bindV, samplePrim, queryPrim, Comp.queries, sampR64W_prim_bytes32]

theorem sampleCkSendKC_prim_le {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (idx : Var Γ₁ .nat) (sc : Var Γ₂ .nat) (chalP : Var Γ₃ (.prod (B 32) (B 32)))
    (p : Var Γ₄ preparedM5SendTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (sampleCkSendKC idx sc chalP p (Δ := Δ)).queries (fun _ => 1) (fun _ => 0) ≤ 2 := by
  simp [sampleCkSendKC, bindV, samplePrim, queryPrim, Comp.queries]

theorem sampleCkSendKC_size_le {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (idx : Var Γ₁ .nat) (sc : Var Γ₂ .nat) (chalP : Var Γ₃ (.prod (B 32) (B 32)))
    (p : Var Γ₄ preparedM5SendTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (sampleCkSendKC idx sc chalP p (Δ := Δ)).size ≤ 120 ∧
    compLitSize (sampleCkSendKC idx sc chalP p (Δ := Δ)) = 0 := by
  simp [sampleCkSendKC, pmsIsIdeal, pmsCk1_0, natLt, natEq, bindV, samplePrim, queryPrim,
    v, Comp.size, Expr.size, compLitSize, exprLitSize]

private theorem finishPreparedSendCkKC_cost_le {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (ckPair : Var Γ₂ (.prod (B 32) (B 32)))
    (mst : Var Γ₃ authM5StateTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (finishPreparedSendCkKC p ckPair mst (Δ := Δ)).cost ≤ 67000 := by
  have h1 := m5PersistPreparedSendE_cost
    (Γ := (PTag.spqrInitSend 1024 authMaxWireLen).cod :: Δ) (v mst) (v p)
  have h2 := finishAuthM5SendNoPE_cost
    (Γ := (PTag.aeadEnc 8318 authMaxMsgLen authMaxWireLen).cod :: B 8318 ::
      (PTag.deriveMsgKeys 32).cod :: B authMaxWireLen :: .opt (B 32) ::
      .prod (B 1024) (.prod (.opt (B 32)) (B authMaxWireLen)) ::
      (PTag.spqrInitSend 1024 authMaxWireLen).cod :: Δ)
    (v p) (.fst (v ckPair)) (.snd (v ckPair))
    (.var (.succ (.succ (.succ (.succ .zero)))))
    (.var (.succ (.succ (.succ .zero))))
    (.var (.succ (.succ .zero)))
    (.var (.succ .zero))
    (.var .zero)
    (pmsMsgPlain (v p)) (v mst)
  simp only [finishPreparedSendCkKC, letV, bindV, caseOptV, cost_letC, cost_queryPrim,
    firstMsgADE_cost, aNone, pmsDrKey, pmsSpqrCoins, pmsUEntry, pmsBundle, pmsEphAPk, pmsMsgPlain,
    peIkAPk, pkbIkB, _root_.SignalPqxdh.LegacyCosted.Ty.wd,
    v, Ext.wk, Comp.cost, Expr.cost, PNat.val_ofNat, authMaxMsgLen_val, authMaxWireLen_val]
    at h1 h2 ⊢
  omega

private theorem finishPreparedSendCkKC_r64_eq {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (ckPair : Var Γ₂ (.prod (B 32) (B 32)))
    (mst : Var Γ₃ authM5StateTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (finishPreparedSendCkKC p ckPair mst (Δ := Δ)).queries (fun _ => 0) (sampR64W rfl) = 0 := by
  simp [finishPreparedSendCkKC, letV, bindV, caseOptV, queryPrim, queries_letC, Comp.queries]

private theorem finishPreparedSendCkKC_prim_le {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (ckPair : Var Γ₂ (.prod (B 32) (B 32)))
    (mst : Var Γ₃ authM5StateTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (finishPreparedSendCkKC p ckPair mst (Δ := Δ)).queries primW primWS ≤ 3 := by
  simp [finishPreparedSendCkKC, letV, bindV, caseOptV, queryPrim, queries_letC, Comp.queries, primW]

private theorem finishPreparedSendCkKC_size_le {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (ckPair : Var Γ₂ (.prod (B 32) (B 32)))
    (mst : Var Γ₃ authM5StateTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (finishPreparedSendCkKC p ckPair mst (Δ := Δ)).size ≤ 1700 ∧
    compLitSize (finishPreparedSendCkKC p ckPair mst (Δ := Δ)) ≤ 50 := by
  have h1 := m5PersistPreparedSendE_size_le
    (Γ := (PTag.spqrInitSend 1024 authMaxWireLen).cod :: Δ) (v mst) (v p)
  have h2 := finishAuthM5SendNoPE_size_le
    (Γ := (PTag.aeadEnc 8318 authMaxMsgLen authMaxWireLen).cod :: B 8318 ::
      (PTag.deriveMsgKeys 32).cod :: B authMaxWireLen :: .opt (B 32) ::
      .prod (B 1024) (.prod (.opt (B 32)) (B authMaxWireLen)) ::
      (PTag.spqrInitSend 1024 authMaxWireLen).cod :: Δ)
    (v p) (.fst (v ckPair)) (.snd (v ckPair))
    (.var (.succ (.succ (.succ (.succ .zero)))))
    (.var (.succ (.succ (.succ .zero))))
    (.var (.succ (.succ .zero)))
    (.var (.succ .zero))
    (.var .zero)
    (pmsMsgPlain (v p)) (v mst)
  have hAd := firstMsgADE_size_le
    (Γ := (PTag.deriveMsgKeys 32).cod :: B authMaxWireLen :: .opt (B 32) ::
      .prod (B 1024) (.prod (.opt (B 32)) (B authMaxWireLen)) ::
      (PTag.spqrInitSend 1024 authMaxWireLen).cod :: Δ)
    (peIkAPk (pmsUEntry (v p))) (pkbIkB (pmsBundle (v p))) (pmsEphAPk (v p))
    (.var (.succ .zero))
  simp only [finishPreparedSendCkKC, letV, bindV, caseOptV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    queryPrim, aNone, pmsDrKey, pmsSpqrCoins, pmsUEntry, pmsBundle, pmsEphAPk, pmsMsgPlain,
    peIkAPk, pkbIkB, v, Ext.wk, Comp.size, Expr.size, compLitSize, exprLitSize]
    at h1 h2 hAd ⊢
  omega

private theorem ckSendLegSendC_bounds (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    (ckSendLegSendC S K_on K_ro opk).cost ≤
      105000 + K_on * 3600 + min K_on S.N_dh * 1900 + K_ro * 550 ∧
    (ckSendLegSendC S K_on K_ro opk).queries (fun _ => 0) (sampR64W rfl) = 0 ∧
    (ckSendLegSendC S K_on K_ro opk).queries primW primWS ≤ min K_on S.N_dh * 20 + 18 ∧
    (ckSendLegSendC S K_on K_ro opk).size ≤
      3400 + 8 * bits K_on + 12 * bits (min K_on S.N_dh) + 2 * bits K_ro ∧
    compLitSize (ckSendLegSendC S K_on K_ro opk) ≤ 180 := by
  let Γ0 : List PT := [.prod ckSendStTy sendQTy]
  let Γs : List PT := ckSendStTy :: Γ0
  let Γx : List PT := sendQTy :: Γs
  let Γsecb : List PT := .bool :: Γx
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
  let idxV : Var Γidx .nat := .zero
  let scV : Var Γsc .nat := .zero
  let chalV : Var Γchal (.prod (B 32) (B 32)) := .zero
  let mstV : Var Γmst authM5StateTy := .zero
  let pV : Var Γp preparedM5SendTy := .zero
  let ckV : Var Γck (.prod (B 32) (B 32)) := .zero
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hP := prepareAuthM5SendKC_cost_le true S K_on K_ro opk (.bool false) (Δ := Γbu) mstV xV
    have hS := sampleCkSendKC_cost_le (Δ := Γp) idxV scV chalV pV
    have hF := finishPreparedSendCkKC_cost_le (Δ := Γck) pV ckV mstV
    dsimp only [Γ0, Γs, Γx, Γsecb, Γidx, Γsc, Γchal, Γmst, Γsc', ΓsInc, Γbu, Γp?, Γp, Γck,
      xV, idxV, scV, chalV, mstV, pV, ckV] at hP hS hF
    cases opk <;>
      (simp only [ckSendLegSendC, letV, bindV, caseOptV, cost_letC,
        ckStSecb, ckStIdx, ckStCount, ckStChal, ckStMst, ckStMk, isSomeE, pkbOpkB?, aNone,
        Bool.false_eq_true, ↓reduceIte, v, Ext.wk, Comp.cost, Expr.cost, bits_1] at hP ⊢; omega)
  · cases opk <;>
      simp [ckSendLegSendC, letV, bindV, caseOptV, queries_letC, Comp.queries,
        prepareAuthM5SendKC_r64_eq, sampleCkSendKC_r64_eq, finishPreparedSendCkKC_r64_eq]
  · have hP := prepareAuthM5SendKC_prim_le true S K_on K_ro opk (.bool false) (Δ := Γbu) mstV xV
    have hS : (sampleCkSendKC (Δ := Γp) idxV scV chalV pV).queries primW primWS ≤ 2 :=
      sampleCkSendKC_prim_le (Δ := Γp) idxV scV chalV pV
    have hF := finishPreparedSendCkKC_prim_le (Δ := Γck) pV ckV mstV
    dsimp only [Γ0, Γs, Γx, Γsecb, Γidx, Γsc, Γchal, Γmst, Γsc', ΓsInc, Γbu, Γp?, Γp, Γck,
      xV, idxV, scV, chalV, mstV, pV, ckV] at hP hS hF
    cases opk <;>
      (simp only [ckSendLegSendC, letV, bindV, caseOptV, queries_letC, Comp.queries]; omega)
  · have hP := (prepareAuthM5SendKC_size_le true S K_on K_ro opk (.bool false) (Δ := Γbu) mstV xV).1
    have hS := (sampleCkSendKC_size_le (Δ := Γp) idxV scV chalV pV).1
    have hF := (finishPreparedSendCkKC_size_le (Δ := Γck) pV ckV mstV).1
    dsimp only [Γ0, Γs, Γx, Γsecb, Γidx, Γsc, Γchal, Γmst, Γsc', ΓsInc, Γbu, Γp?, Γp, Γck,
      xV, idxV, scV, chalV, mstV, pV, ckV] at hP hS hF
    cases opk <;>
      (simp only [ckSendLegSendC, letV, bindV, caseOptV,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
        ckStSecb, ckStIdx, ckStCount, ckStChal, ckStMst, ckStMk, isSomeE, pkbOpkB?, aNone,
        Bool.false_eq_true, ↓reduceIte, v, Ext.wk, Comp.size, Expr.size, bits_1] at hP ⊢; omega)
  · have hP := (prepareAuthM5SendKC_size_le true S K_on K_ro opk (.bool false) (Δ := Γbu) mstV xV).2
    have hS := (sampleCkSendKC_size_le (Δ := Γp) idxV scV chalV pV).2
    have hF := (finishPreparedSendCkKC_size_le (Δ := Γck) pV ckV mstV).2
    dsimp only [Γ0, Γs, Γx, Γsecb, Γidx, Γsc, Γchal, Γmst, Γsc', ΓsInc, Γbu, Γp?, Γp, Γck,
      xV, idxV, scV, chalV, mstV, pV, ckV] at hP hS hF
    cases opk <;>
      (simp only [ckSendLegSendC, letV, bindV, caseOptV,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
        ckStSecb, ckStIdx, ckStCount, ckStChal, ckStMst, ckStMk, isSomeE, pkbOpkB?, aNone,
        Bool.false_eq_true, ↓reduceIte, v, Ext.wk, compLitSize, exprLitSize] at hP ⊢; omega)

private theorem ckSendLegRecvC_bounds (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    (ckSendLegRecvC S K_on K_ro opk).cost ≤
      87000 + K_on * 470 + min K_on S.N_dh * 28200 + K_ro * 550 ∧
    (ckSendLegRecvC S K_on K_ro opk).queries (fun _ => 0) (sampR64W rfl) = 0 ∧
    (ckSendLegRecvC S K_on K_ro opk).queries primW primWS ≤ min K_on S.N_dh * 26 + 16 ∧
    (ckSendLegRecvC S K_on K_ro opk).size ≤
      5100 + 11 * bits K_on + 10 * bits (min K_on S.N_dh) + 2 * bits K_ro ∧
    compLitSize (ckSendLegRecvC S K_on K_ro opk) ≤ 150 := by
  let Γ0 : List PT := [.prod authM5StateTy recvQTy]
  let Γmst : List PT := authM5StateTy :: Γ0
  let Γx : List PT := recvQTy :: Γmst
  let Γp? : List PT := .opt preparedM5RecvTy :: Γx
  let Γp : List PT := preparedM5RecvTy :: Γp?
  let Γdec : List PT := authM5StateTy :: Γp
  let Γsr : List PT := m5RecvSchedResTy :: Γdec
  let Γtag : List PT := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvFinishTagTy :: Γsr
  let mstV : Var Γmst authM5StateTy := .zero
  let xV : Var Γx recvQTy := .zero
  let pV : Var Γp preparedM5RecvTy := .zero
  let decV : Var Γdec authM5StateTy := .zero
  let srV : Var Γsr m5RecvSchedResTy := .zero
  let tagV : Var Γtag _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvFinishTagTy := .zero
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hP := prepareAuthM5RecvKC_cost_le true S K_on opk (Δ := Γx) mstV xV
    have hS := evalRecvScheduleG3_7KC_cost_le K_on K_ro (Δ := Γdec) decV pV
    have hF := finishAuthM5RecvKC_cost_le true S K_on (Δ := Γtag) tagV (v srV)
    dsimp only [Γ0, Γmst, Γx, Γp?, Γp, Γdec, Γsr, Γtag, mstV, xV, pV, decV, srV, tagV] at hP hS hF
    simp only [ckSendLegRecvC, letV, bindV, caseOptV, cost_letC, m5Upd, m5Irc, m5Mkc,
      pmrHstDec, pmrTag, aNone, v, Ext.wk, Comp.cost, Expr.cost] at hF ⊢
    omega
  · simp [ckSendLegRecvC, letV, bindV, caseOptV, queries_letC, Comp.queries,
      prepareAuthM5RecvKC_r64_eq, evalRecvScheduleG3_7KC_r64_eq, finishAuthM5RecvKC_r64_eq]
  · have hP := prepareAuthM5RecvKC_prim_le true S K_on opk (Δ := Γx) mstV xV
    have hS := evalRecvScheduleG3_7KC_prim_le K_on K_ro (Δ := Γdec) decV pV
    have hF := finishAuthM5RecvKC_prim_le true S K_on (Δ := Γtag) tagV (v srV)
    dsimp only [Γ0, Γmst, Γx, Γp?, Γp, Γdec, Γsr, Γtag, mstV, xV, pV, decV, srV, tagV] at hP hS hF
    simp only [ckSendLegRecvC, letV, bindV, caseOptV, queries_letC, Comp.queries]
    omega
  · have hP := (prepareAuthM5RecvKC_size_le true S K_on opk (Δ := Γx) mstV xV).1
    have hS := (evalRecvScheduleG3_7KC_size_le K_on K_ro (Δ := Γdec) decV pV).1
    have hF := (finishAuthM5RecvKC_size_le true S K_on (Δ := Γtag) tagV (v srV)).1
    dsimp only [Γ0, Γmst, Γx, Γp?, Γp, Γdec, Γsr, Γtag, mstV, xV, pV, decV, srV, tagV] at hP hS hF
    simp only [ckSendLegRecvC, letV, bindV, caseOptV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      m5Upd, m5Irc, m5Mkc, pmrHstDec, pmrTag, aNone, v, Ext.wk, Comp.size, Expr.size] at hF ⊢
    omega
  · have hP := (prepareAuthM5RecvKC_size_le true S K_on opk (Δ := Γx) mstV xV).2
    have hS := (evalRecvScheduleG3_7KC_size_le K_on K_ro (Δ := Γdec) decV pV).2
    have hF := (finishAuthM5RecvKC_size_le true S K_on (Δ := Γtag) tagV (v srV)).2
    dsimp only [Γ0, Γmst, Γx, Γp?, Γp, Γdec, Γsr, Γtag, mstV, xV, pV, decV, srV, tagV] at hP hS hF
    simp only [ckSendLegRecvC, letV, bindV, caseOptV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      m5Upd, m5Irc, m5Mkc, pmrHstDec, pmrTag, aNone, v, Ext.wk, compLitSize, exprLitSize] at hF ⊢
    omega

theorem ckSendKindInitC_bounds (S : Setup) (b : QueryBudget) :
    (ckSendKindInitC S b).cost ≤ 800 + 2 * bits (min b.q_total S.N_send_tot) ∧
    (ckSendKindInitC S b).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight = 0 ∧
    (ckSendKindInitC S b).size ≤ 2000 + 20 * bits (min b.q_total S.N_send_tot) := by
  have hc : (ckSendInitDslK S b.q_total).cost ≤ 80 + bits (min b.q_total S.N_send_tot) := by
    simp only [ckSendInitDslK, bindV, ckStMk, emptyAuthM5StateE, emptyAuthHybridStE,
      emptyAuthStE, ahsMk, stMk, cost_samplePrim, PSamp.cost, PSamp.ty,
      _root_.SignalPqxdh.LegacyCosted.Ty.wd, v, Comp.cost, Expr.cost, bits_0]
    omega
  have hr64 : (ckSendInitDslK S b.q_total).queries (fun _ => 0) (sampR64W rfl) = 0 := by
    simp [ckSendInitDslK, bindV, samplePrim, Comp.queries, sampR64W_prim_bool, sampR64W_prim_index]
  have hq : (ckSendInitDslK S b.q_total).queries primW primWS = 0 := by
    simp [ckSendInitDslK, bindV, samplePrim, Comp.queries, primWS]
  have hs : (ckSendInitDslK S b.q_total).size ≤ 140 + 2 * bits (min b.q_total S.N_send_tot) := by
    simp only [ckSendInitDslK, bindV, ckStMk, emptyAuthM5StateE, emptyAuthHybridStE,
      emptyAuthStE, ahsMk, stMk, samplePrim, v, Comp.size, Expr.size, bits_0]
    omega
  have hl : compLitSize (ckSendInitDslK S b.q_total) = 0 := by
    simp [ckSendInitDslK, bindV, ckStMk, emptyAuthM5StateE, emptyAuthHybridStE,
      emptyAuthStE, ahsMk, stMk, samplePrim, v, compLitSize, exprLitSize]
  have hmC := mapComp_cost_two_mul_le tlAuthPrim (ckSendInitDslK S b.q_total)
  have hmQ := mapComp_queries_le tlAuthPrim primW primWS authPrimIfacePrimQueryWeight
    tlAuthPrim_primW (ckSendInitDslK S b.q_total)
  have hmS := mapComp_size_le tlAuthPrim tlAuthPrim_sizeLe (ckSendInitDslK S b.q_total)
  have heC := emptyRoBothAvlE_cost_le (Γ := [embedTy (.prod .unit ckSendStTy), .prod (PB 32) (PB 32)])
  have heS := emptyRoBothAvlE_size_le (Γ := [embedTy (.prod .unit ckSendStTy), .prod (PB 32) (PB 32)])
  refine ⟨?_, ?_, ?_⟩
  · unfold ckSendKindInitC
    simp only [Comp.cost, Expr.cost, Expr.v0]
    rw [hr64] at hmC; omega
  · unfold ckSendKindInitC
    simp only [Comp.queries, Nat.add_zero]
    change (mapComp tlAuthPrim (ckSendInitDslK S b.q_total)).queries
      authPrimIfacePrimQueryWeight (fun _ => 0) = 0
    rw [hq] at hmQ; exact Nat.eq_zero_of_le_zero hmQ
  · unfold ckSendKindInitC
    simp only [Comp.size, Expr.size, Expr.v0]; omega

theorem syncCkSendShadowRespC_bounds (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (rsE : Expr pqAtomicOps Γ (.prod authRespAtomicTy (embedTy ckSendStTy)))
    (roE : Expr pqAtomicOps Γ roBothAvlTy) :
    (syncCkSendShadowRespC cap rsE roE).cost ≤ 8500 * bits cap + 2100 + rsE.cost + roE.cost ∧
    (syncCkSendShadowRespC cap rsE roE).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight = 0 ∧
    (syncCkSendShadowRespC cap rsE roE).size ≤ 3900 + 4 * bits (avlHeightCap cap) + rsE.size + roE.size := by
  let Γ' : List (Ty pqAtomicSig) := (.prod (.prod authRespAtomicTy (embedTy ckSendStTy)) roBothAvlTy) :: Γ
  let mE : Expr pqAtomicOps Γ' _ := ckAtomMstE (.snd (.fst .v0))
  have hSC := syncRoBothC_cost_le (I := pqAuthPrimIface) cap (m5RoCacheE mE) (m5RootRoCacheE mE) (.snd .v0)
  have hSQ := syncRoBothC_queries_zero (I := pqAuthPrimIface) authPrimIfacePrimQueryWeight
    samplerZeroQueryWeight cap (m5RoCacheE mE) (m5RootRoCacheE mE) (.snd .v0)
  have hSS := syncRoBothC_size_le (I := pqAuthPrimIface) cap (m5RoCacheE mE) (m5RootRoCacheE mE) (.snd .v0)
  have hRC := m5RoCacheE_cost mE
  have hRtC := m5RootRoCacheE_cost mE
  have hRS := m5RoCacheE_size mE
  have hRtS := m5RootRoCacheE_size mE
  dsimp only [mE, Γ'] at hSC hSQ hSS hRC hRtC hRS hRtS
  refine ⟨?_, ?_, ?_⟩
  · unfold syncCkSendShadowRespC
    simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v1, ckAtomMstE] at hSC hRC hRtC ⊢; omega
  · unfold syncCkSendShadowRespC
    simp only [Comp.queries, Nat.zero_add, Nat.add_zero]
    exact hSQ
  · unfold syncCkSendShadowRespC
    simp only [Comp.size, Expr.size, Expr.v0, Expr.v1, ckAtomMstE] at hSS hRS hRtS ⊢; omega

theorem ckSendBaseArmC_bounds (S : Setup) {arg : PT}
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
      (fun _ => 1) (fun _ => 0) ≤ Q)
    (hSz : (step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (.zero : Var [authM5StateTy, .prod authM5StateTy arg] authM5StateTy)
      (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] arg)).size ≤ Sz)
    (hLt : compLitSize (step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (.zero : Var [authM5StateTy, .prod authM5StateTy arg] authM5StateTy)
      (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] arg)) ≤ Lt) :
    2 * (ckSendBaseArmC S step).cost ≤ 3 * C + 78 * R + 120 ∧
    (ckSendBaseArmC S step).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q ∧
    (ckSendBaseArmC S step).size ≤ 10 * Sz + Lt + 150 := by
  let body : Comp pqxdhOps pqPrimIface [.prod authM5StateTy arg] RSM5 :=
    letV (.fst (.var .zero)) fun mst => letV (.snd (.var (.succ .zero))) fun x => step mst x
  have hBodyC : body.cost ≤ C + 8 := by
    simp only [body, letV, cost_letC, Expr.cost]; omega
  have hBodyR : body.queries (fun _ => 0) (sampR64W rfl) ≤ R := by
    simp only [body, letV, queries_letC]; exact hR
  have hBodyQ : body.queries primW primWS ≤ Q := by
    simp only [body, letV, queries_letC]; exact hQ
  have hBodyS : body.size ≤ Sz + 8 := by
    simp only [body, letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      Comp.size, Expr.size]; omega
  have hBodyL : compLitSize body ≤ Lt := by
    simp only [body, letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      compLitSize, exprLitSize]; omega
  have hbC := liftM5Comp1_cost_two_mul_le tlAuthPrim body
    (.pair (ckAtomMstE (.fst (.v1 : Expr pqAtomicOps [embedTy arg, ckSendShadowStTy, authQueryAtomicTy] _))) .v0)
  have hbQ := liftM5Comp1_queries_le tlAuthPrim primW primWS authPrimIfacePrimQueryWeight
    tlAuthPrim_primW body
    (.pair (ckAtomMstE (.fst (.v1 : Expr pqAtomicOps [embedTy arg, ckSendShadowStTy, authQueryAtomicTy] _))) .v0)
  have hbS := liftM5Comp1_size_le tlAuthPrim tlAuthPrim_sizeLe body
    (.pair (ckAtomMstE (.fst (.v1 : Expr pqAtomicOps [embedTy arg, ckSendShadowStTy, authQueryAtomicTy] _))) .v0)
  refine ⟨?_, ?_, ?_⟩
  · change 2 * ((liftM5Comp1 tlAuthPrim body
      (.pair (ckAtomMstE (.fst .v1)) .v0)).cost + _ + 1) ≤ _
    simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2, ckAtomMstE] at hbC ⊢
    omega
  · change (liftM5Comp1 tlAuthPrim body
      (.pair (ckAtomMstE (.fst .v1)) .v0)).queries authPrimIfacePrimQueryWeight (fun _ => 0) + 0 ≤ Q
    omega
  · change (liftM5Comp1 tlAuthPrim body
      (.pair (ckAtomMstE (.fst .v1)) .v0)).size + _ + 1 ≤ _
    simp only [Comp.size, Expr.size, Expr.v0, Expr.v1, Expr.v2, ckAtomMstE] at hbS ⊢
    omega

private theorem ckSendArm_send_bounds (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (ckSendArm_send S F opk).cost ≤
      160000 + 5400 * F.K_on + 2850 * min F.K_on S.N_dh + 825 * F.K_ro + 8500 * bits F.K_cap ∧
    (ckSendArm_send S F opk).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      min F.K_on S.N_dh * 20 + 18 ∧
    (ckSendArm_send S F opk).size ≤
      39000 + 80 * bits F.K_on + 120 * bits (min F.K_on S.N_dh) + 20 * bits F.K_ro +
        4 * bits (avlHeightCap F.K_cap) := by
  rcases ckSendLegSendC_bounds S F.K_on F.K_ro opk with ⟨hC, hR, hP, hS, hL⟩
  have hlC := liftM5Comp1_cost_two_mul_le tlAuthPrim (ckSendLegSendC S F.K_on F.K_ro opk)
    (.pair (.fst (.v1 : Expr pqAtomicOps [authSendQAtomicTy, ckSendShadowStTy, authQueryAtomicTy] _)) .v0)
  have hlQ := liftM5Comp1_queries_le tlAuthPrim primW primWS authPrimIfacePrimQueryWeight
    tlAuthPrim_primW (ckSendLegSendC S F.K_on F.K_ro opk)
    (.pair (.fst (.v1 : Expr pqAtomicOps [authSendQAtomicTy, ckSendShadowStTy, authQueryAtomicTy] _)) .v0)
  have hlS := liftM5Comp1_size_le tlAuthPrim tlAuthPrim_sizeLe (ckSendLegSendC S F.K_on F.K_ro opk)
    (.pair (.fst (.v1 : Expr pqAtomicOps [authSendQAtomicTy, ckSendShadowStTy, authQueryAtomicTy] _)) .v0)
  refine ⟨?_, ?_, ?_⟩
  · unfold ckSendArm_send
    simp only [Comp.cost]
    refine (Nat.add_le_add_right (Nat.add_le_add (le_refl _) (syncCkSendShadowRespC_bounds _ _ _).1) 1).trans ?_
    simp only [Expr.cost, Expr.v0, Expr.v1, Expr.v2] at hlC ⊢
    rw [hR] at hlC; omega
  · unfold ckSendArm_send
    simp only [Comp.queries]
    have hSyQ : (syncCkSendShadowRespC F.K_cap
        (.v0 : Expr pqAtomicOps [embedTy (.prod authRespTy ckSendStTy), authSendQAtomicTy,
          ckSendShadowStTy, authQueryAtomicTy] _)
        (.snd .v2)).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight = 0 :=
      (syncCkSendShadowRespC_bounds F.K_cap _ _).2.1
    exact (Nat.add_le_add (hlQ.trans hP) (le_of_eq hSyQ)).trans (by omega)
  · unfold ckSendArm_send
    simp only [Comp.size]
    refine (Nat.add_le_add_right (Nat.add_le_add (le_refl _) (syncCkSendShadowRespC_bounds _ _ _).2.2) 1).trans ?_
    simp only [Expr.size, Expr.v0, Expr.v1, Expr.v2] at hlS ⊢; omega

private theorem ckSendArm_recv_bounds (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (ckSendArm_recv S F opk).cost ≤
      133000 + 705 * F.K_on + 42300 * min F.K_on S.N_dh + 825 * F.K_ro + 8500 * bits F.K_cap ∧
    (ckSendArm_recv S F opk).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      min F.K_on S.N_dh * 26 + 16 ∧
    (ckSendArm_recv S F opk).size ≤
      56000 + 110 * bits F.K_on + 100 * bits (min F.K_on S.N_dh) + 20 * bits F.K_ro +
        4 * bits (avlHeightCap F.K_cap) := by
  rcases ckSendLegRecvC_bounds S F.K_on F.K_ro opk with ⟨hC, hR, hP, hS, hL⟩
  have hlC := liftM5Comp1_cost_two_mul_le tlAuthPrim (ckSendLegRecvC S F.K_on F.K_ro opk)
    (.pair (ckAtomMstE (.fst (.v1 : Expr pqAtomicOps [authRecvQAtomicTy, ckSendShadowStTy, authQueryAtomicTy] _))) .v0)
  have hlQ := liftM5Comp1_queries_le tlAuthPrim primW primWS authPrimIfacePrimQueryWeight
    tlAuthPrim_primW (ckSendLegRecvC S F.K_on F.K_ro opk)
    (.pair (ckAtomMstE (.fst (.v1 : Expr pqAtomicOps [authRecvQAtomicTy, ckSendShadowStTy, authQueryAtomicTy] _))) .v0)
  have hlS := liftM5Comp1_size_le tlAuthPrim tlAuthPrim_sizeLe (ckSendLegRecvC S F.K_on F.K_ro opk)
    (.pair (ckAtomMstE (.fst (.v1 : Expr pqAtomicOps [authRecvQAtomicTy, ckSendShadowStTy, authQueryAtomicTy] _))) .v0)
  have hSyC := syncM5ShadowRespC_cost_le (I := pqAuthPrimIface)
    (Γ := [embedTy RSM5, authRecvQAtomicTy, ckSendShadowStTy, authQueryAtomicTy]) F.K_cap .v0 (.snd .v2)
  have hSyQ := syncM5ShadowRespC_queries_zero (I := pqAuthPrimIface)
    (Γ := [embedTy RSM5, authRecvQAtomicTy, ckSendShadowStTy, authQueryAtomicTy])
    authPrimIfacePrimQueryWeight samplerZeroQueryWeight F.K_cap .v0 (.snd .v2)
  have hSyS := syncM5ShadowRespC_size_le (I := pqAuthPrimIface)
    (Γ := [embedTy RSM5, authRecvQAtomicTy, ckSendShadowStTy, authQueryAtomicTy]) F.K_cap .v0 (.snd .v2)
  refine ⟨?_, ?_, ?_⟩
  · unfold ckSendArm_recv
    simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3, ckAtomMstE] at hlC hSyC ⊢
    rw [hR] at hlC; omega
  · unfold ckSendArm_recv
    simp only [Comp.queries, Nat.add_zero]
    rw [hSyQ, Nat.add_zero]
    exact hlQ.trans hP
  · unfold ckSendArm_recv
    simp only [Comp.size, Expr.size, Expr.v0, Expr.v1, Expr.v2, Expr.v3, ckAtomMstE] at hlS hSyS ⊢
    omega

theorem ckSendArm_ro_bounds (S : Setup) (F : AuthKindFuels) :
    (ckSendArm_roQuery S F).cost ≤ 4420 * bits F.K_cap + 1600 ∧
    (ckSendArm_roRootQuery S F).cost ≤ 4420 * bits F.K_cap + 1600 ∧
    (ckSendArm_roQuery S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight = 0 ∧
    (ckSendArm_roRootQuery S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight = 0 ∧
    (ckSendArm_roQuery S F).size ≤ 2500 + 2 * bits (avlHeightCap F.K_cap) ∧
    (ckSendArm_roRootQuery S F).size ≤ 2500 + 2 * bits (avlHeightCap F.K_cap) := by
  have h1C := roM5ShadowArmC_cost_le aiAuthPrim true F.K_cap
    (Γ := [PB 192, ckSendShadowStTy, authQueryAtomicTy]) (.pair (ckAtomMstE (.fst .v1)) (.snd .v1)) .v0
  have h2C := roRootM5ShadowArmC_cost_le aiAuthPrim true F.K_cap
    (Γ := [.prod (PB 32) (PB 32), ckSendShadowStTy, authQueryAtomicTy]) (.pair (ckAtomMstE (.fst .v1)) (.snd .v1)) .v0
  have h1Q := roM5ShadowArmC_queries_zero aiAuthPrim true authPrimIfacePrimQueryWeight F.K_cap
    (Γ := [PB 192, ckSendShadowStTy, authQueryAtomicTy]) (.pair (ckAtomMstE (.fst .v1)) (.snd .v1)) .v0
  have h2Q := roRootM5ShadowArmC_queries_zero aiAuthPrim true authPrimIfacePrimQueryWeight F.K_cap
    (Γ := [.prod (PB 32) (PB 32), ckSendShadowStTy, authQueryAtomicTy]) (.pair (ckAtomMstE (.fst .v1)) (.snd .v1)) .v0
  have h1S := roM5ShadowArmC_size_le aiAuthPrim true F.K_cap
    (Γ := [PB 192, ckSendShadowStTy, authQueryAtomicTy]) (.pair (ckAtomMstE (.fst .v1)) (.snd .v1)) .v0
  have h2S := roRootM5ShadowArmC_size_le aiAuthPrim true F.K_cap
    (Γ := [.prod (PB 32) (PB 32), ckSendShadowStTy, authQueryAtomicTy]) (.pair (ckAtomMstE (.fst .v1)) (.snd .v1)) .v0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold ckSendArm_roQuery
    simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2, ckAtomMstE] at h1C ⊢; omega
  · unfold ckSendArm_roRootQuery
    simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2, ckAtomMstE] at h2C ⊢; omega
  · unfold ckSendArm_roQuery
    simp only [Comp.queries, Nat.add_zero]
    exact h1Q
  · unfold ckSendArm_roRootQuery
    simp only [Comp.queries, Nat.add_zero]
    exact h2Q
  · unfold ckSendArm_roQuery
    simp only [Comp.size, Expr.size, Expr.v0, Expr.v1, Expr.v2, ckAtomMstE] at h1S ⊢; omega
  · unfold ckSendArm_roRootQuery
    simp only [Comp.size, Expr.size, Expr.v0, Expr.v1, Expr.v2, ckAtomMstE] at h2S ⊢; omega

theorem ckSendKindFinishC_bounds (S : Setup) (F : AuthKindFuels) :
    (ckSendKindFinishC S F).cost ≤
      300 + min F.K_on S.N_dh * 630 + min F.K_on S.N_dh ^ 2 * 1632 +
        F.K_on * 150 + F.K_on ^ 2 * 14267 ∧
    (ckSendKindFinishC S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      min F.K_on S.N_dh * 5 ∧
    (ckSendKindFinishC S F).size ≤
      6600 + 80 * bits F.K_on + 100 * bits (min F.K_on S.N_dh) := by
  have hC := finalizeAuthM5ClosedKC_cost_le true S F.K_on
  have hR := finalizeAuthM5ClosedKC_r64_eq true S F.K_on
  have hP := finalizeAuthM5ClosedKC_prim_le true S F.K_on
  have hS := finalizeAuthM5ClosedKC_size_le true S F.K_on
  have hlC := liftM5Comp1_cost_two_mul_le tlAuthPrim (finalizeAuthM5ClosedKC true S F.K_on)
    (Γ := [ckSendShadowStTy, .bool]) (.pair (ckAtomMstE (.fst .v0)) (.pair .v1 (.fst (.fst .v0))))
  have hlQ := liftM5Comp1_queries_le tlAuthPrim primW primWS authPrimIfacePrimQueryWeight
    tlAuthPrim_primW (finalizeAuthM5ClosedKC true S F.K_on)
    (Γ := [ckSendShadowStTy, .bool]) (.pair (ckAtomMstE (.fst .v0)) (.pair .v1 (.fst (.fst .v0))))
  have hlS := liftM5Comp1_size_le tlAuthPrim tlAuthPrim_sizeLe
    (finalizeAuthM5ClosedKC true S F.K_on)
    (Γ := [ckSendShadowStTy, .bool]) (.pair (ckAtomMstE (.fst .v0)) (.pair .v1 (.fst (.fst .v0))))
  refine ⟨?_, ?_, ?_⟩
  · unfold ckSendKindFinishC
    simp only [Expr.cost, Expr.v0, Expr.v1, ckAtomMstE] at hlC ⊢
    rw [hR] at hlC; omega
  · unfold ckSendKindFinishC; exact hlQ.trans hP
  · unfold ckSendKindFinishC
    simp only [Expr.size, Expr.v0, Expr.v1, ckAtomMstE] at hlS ⊢; omega

private theorem ckSendKindHandleC_allBounds (S : Setup) (F : AuthKindFuels) :
    (∀ s q, authQueryKind q = 0 →
      (ckSendKindHandleC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
        160100 + 15000 * F.K_on + 32768 * min F.K_on S.N_dh + 825 * F.K_ro + 8500 * bits F.K_cap) ∧
    (∀ s q, authQueryKind q = 1 →
      (ckSendKindHandleC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
        4420 * bits F.K_cap + 1650) ∧
    (ckSendKindHandleC S F).cost ≤
      160100 + 15000 * F.K_on + 32768 * min F.K_on S.N_dh + 825 * F.K_ro + 8500 * bits F.K_cap ∧
    (ckSendKindHandleC S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      min F.K_on S.N_dh * 26 + 18 ∧
    (ckSendKindHandleC S F).size ≤
      220000 + 480 * bits F.K_on + 440 * bits (min F.K_on S.N_dh) + 80 * bits F.K_ro +
        20 * bits (avlHeightCap F.K_cap) := by
  rcases ckSendBaseArmC_bounds S (fun mst u => m5InitPrin1KeyB true F.K_on mst u)
    (m5InitPrin1KeyB_cost_le true F.K_on _ _) (by rw [m5InitPrin1KeyB_r64_eq])
    (m5InitPrin1KeyB_prim_le true F.K_on _ _) (m5InitPrin1KeyB_size_le true F.K_on _ _).1
    (m5InitPrin1KeyB_size_le true F.K_on _ _).2 with ⟨h1C, h1Q, h1S⟩
  rcases ckSendBaseArmC_bounds S (fun mst u => m5CorruptB true F.K_on mst u)
    (m5CorruptB_cost_le true F.K_on _ _) (by rw [m5CorruptB_r64_eq])
    (Q := 0) (by change Comp.queries primW primWS _ ≤ 0; rw [m5CorruptB_prim_eq]) (m5CorruptB_size_le true F.K_on _ _).1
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
  rcases ckSendArm_send_bounds S F true with ⟨hS1C, hS1Q, hS1S⟩
  rcases ckSendArm_send_bounds S F false with ⟨hS0C, hS0Q, hS0S⟩
  rcases ckSendArm_recv_bounds S F true with ⟨hR1C, hR1Q, hR1S⟩
  rcases ckSendArm_recv_bounds S F false with ⟨hR0C, hR0Q, hR0S⟩
  rcases ckSendArm_ro_bounds S F with ⟨hRoC, hRtC, hRoQ, hRtQ, hRoS, hRtS⟩
  have hRevC : (Comp.ret (I := pqAuthPrimIface)
      (.pair aNoneAtomicE (.v1 : Expr pqAtomicOps [.unit, ckSendShadowStTy, authQueryAtomicTy] _) :
        Expr pqAtomicOps [.unit, ckSendShadowStTy, authQueryAtomicTy]
          (.prod (authCodec S).R ckSendShadowStTy))).cost ≤ 30 := by
    have hA := aNoneAtomicE_cost_le (Γ := [.unit, ckSendShadowStTy, authQueryAtomicTy])
    change (aNoneAtomicE (Γ := [.unit, ckSendShadowStTy, authQueryAtomicTy])).cost + 1 + 1 + 1 ≤ 30
    omega
  have hRevS : (Comp.ret (I := pqAuthPrimIface)
      (.pair aNoneAtomicE (.v1 : Expr pqAtomicOps [.unit, ckSendShadowStTy, authQueryAtomicTy] _) :
        Expr pqAtomicOps [.unit, ckSendShadowStTy, authQueryAtomicTy]
          (.prod (authCodec S).R ckSendShadowStTy))).size ≤ 30 := by
    have hA := aNoneAtomicE_size_le (Γ := [.unit, ckSendShadowStTy, authQueryAtomicTy])
    change (aNoneAtomicE (Γ := [.unit, ckSendShadowStTy, authQueryAtomicTy])).size + 1 + 1 + 1 ≤ 30
    omega
  have hMd : min F.K_on S.N_dh ≤ F.K_on := Nat.min_le_left _ _
  let B0 := 160000 + 15000 * F.K_on + 32768 * min F.K_on S.N_dh + 825 * F.K_ro + 8500 * bits F.K_cap
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s q hk
    unfold ckSendKindHandleC
    refine (dispatchAuthQ_v1_costAt_kind0_le (S := S) (B₀ := B0)
      _ _ _ _ _ _ _ _ _ _ _ _ s q .nil hk
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
      (by exact hRevC.trans (by omega)) (by omega)).trans (by omega)
  · intro s q hk
    unfold ckSendKindHandleC
    refine (dispatchAuthQ_v1_costAt_kind1_le (S := S) (B₁ := 4420 * bits F.K_cap + 1600)
      _ _ _ _ _ _ _ _ _ _ _ _ s q .nil hk hRoC hRtC).trans (by omega)
  · have hD := dispatchAuthQ_cost_le (B := B0)
      (qE := (.var (.succ .zero) : Expr pqAtomicOps [ckSendShadowStTy, authQueryAtomicTy] _))
      (armInitPrin := ckSendBaseArmC S (fun mst u => m5InitPrin1KeyB true F.K_on mst u))
      (armCorrupt := ckSendBaseArmC S (fun mst u => m5CorruptB true F.K_on mst u))
      (armGenSpk := ckSendBaseArmC S (fun mst x => m5GenSpkB true F.K_on mst x))
      (armGenOpk := ckSendBaseArmC S (fun mst x => m5GenOpkB true F.K_on mst x))
      (armSendOpk := ckSendArm_send S F true) (armSendNoOpk := ckSendArm_send S F false)
      (armRecvOpk := ckSendArm_recv S F true) (armRecvNoOpk := ckSendArm_recv S F false)
      (armRo := ckSendArm_roQuery S F) (armRoRoot := ckSendArm_roRootQuery S F)
      (armRevealDh := .ret (.pair aNoneAtomicE .v1))
      (armRegister := ckSendBaseArmC S (fun mst sk => m5RegisterB true mst sk))
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by exact hRevC.trans (by omega)) (by omega)
    simp only [Expr.cost] at hD
    unfold ckSendKindHandleC
    exact hD.trans (by omega)
  · have hD := dispatchAuthQ_queries_le
      (qE := (.var (.succ .zero) : Expr pqAtomicOps [ckSendShadowStTy, authQueryAtomicTy] _))
      (armInitPrin := ckSendBaseArmC S (fun mst u => m5InitPrin1KeyB true F.K_on mst u))
      (armCorrupt := ckSendBaseArmC S (fun mst u => m5CorruptB true F.K_on mst u))
      (armGenSpk := ckSendBaseArmC S (fun mst x => m5GenSpkB true F.K_on mst x))
      (armGenOpk := ckSendBaseArmC S (fun mst x => m5GenOpkB true F.K_on mst x))
      (armSendOpk := ckSendArm_send S F true) (armSendNoOpk := ckSendArm_send S F false)
      (armRecvOpk := ckSendArm_recv S F true) (armRecvNoOpk := ckSendArm_recv S F false)
      (armRo := ckSendArm_roQuery S F) (armRoRoot := ckSendArm_roRootQuery S F)
      (armRevealDh := .ret (.pair aNoneAtomicE .v1))
      (armRegister := ckSendBaseArmC S (fun mst sk => m5RegisterB true mst sk))
      authPrimIfacePrimQueryWeight samplerZeroQueryWeight
      (Q := min F.K_on S.N_dh * 26 + 18)
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by simp [Comp.queries]) (by omega)
    exact hD
  · have hD := dispatchAuthQ_size_le
      (qE := (.var (.succ .zero) : Expr pqAtomicOps [ckSendShadowStTy, authQueryAtomicTy] _))
      (armInitPrin := ckSendBaseArmC S (fun mst u => m5InitPrin1KeyB true F.K_on mst u))
      (armCorrupt := ckSendBaseArmC S (fun mst u => m5CorruptB true F.K_on mst u))
      (armGenSpk := ckSendBaseArmC S (fun mst x => m5GenSpkB true F.K_on mst x))
      (armGenOpk := ckSendBaseArmC S (fun mst x => m5GenOpkB true F.K_on mst x))
      (armSendOpk := ckSendArm_send S F true) (armSendNoOpk := ckSendArm_send S F false)
      (armRecvOpk := ckSendArm_recv S F true) (armRecvNoOpk := ckSendArm_recv S F false)
      (armRo := ckSendArm_roQuery S F) (armRoRoot := ckSendArm_roRootQuery S F)
      (armRevealDh := .ret (.pair aNoneAtomicE .v1))
      (armRegister := ckSendBaseArmC S (fun mst sk => m5RegisterB true mst sk))
    simp only [Expr.size] at hD
    exact hD.trans (by omega)

theorem prfCkSend1KeyKindProg_totalCost_le_stepCostBudget (S : Setup) (b : QueryBudget) :
    (prfCkSend1KeyKindProg S b).totalCost b.q_total ≤ stepCostBudget S b := by
  dsimp only [prfCkSend1KeyKindProg, CostedReduction.totalCost]
  set F := AuthKindFuels.ofBudget S b
  have hInit := (ckSendKindInitC_bounds S b).1
  have hLog := bits_min_send_le_log_sess S b
  have hHandle := (ckSendKindHandleC_allBounds S F).2.2.1
  have hFin := (ckSendKindFinishC_bounds S F).1
  have hKon : F.K_on ≤ b.q_total := AuthKindFuels.K_on_le_q_total S b
  have hKro : F.K_ro ≤ b.q_total := AuthKindFuels.K_ro_le_q_total S b
  have hKdh : min F.K_on S.N_dh ≤ min b.q_total S.N_dh := by omega
  have hCap : bits F.K_cap ≤ b.q_total + 3 := ofBudget_bits_K_cap_le S b
  have hCodec : (authCodec S).codecCost = 32 := rfl
  rw [hCodec, Nat.max_eq_right (by omega)]
  have hStep : (ckSendKindHandleC S F).cost + 32 ≤
      185700 + 24325 * b.q_total + 32768 * min b.q_total S.N_dh := by omega
  have hMul : b.q_total * ((ckSendKindHandleC S F).cost + 32) ≤
      185700 * b.q_total + 24325 * b.q_total ^ 2 +
        32768 * (b.q_total * min b.q_total S.N_dh) := by
    calc b.q_total * ((ckSendKindHandleC S F).cost + 32)
      _ ≤ b.q_total * (185700 + 24325 * b.q_total + 32768 * min b.q_total S.N_dh) :=
        Nat.mul_le_mul_left b.q_total hStep
      _ = 185700 * b.q_total + 24325 * b.q_total ^ 2 +
            32768 * (b.q_total * min b.q_total S.N_dh) := by ring
  have hKdhSq : (min F.K_on S.N_dh) ^ 2 ≤ (min b.q_total S.N_dh) ^ 2 := Nat.pow_le_pow_left hKdh 2
  have hKonSq : F.K_on ^ 2 ≤ b.q_total ^ 2 := Nat.pow_le_pow_left hKon 2
  refine le_trans ?_ (stepCostBudget_ge_lead S b)
  omega

theorem prfCkSend1KeyKindProg_q_prim (S : Setup) (b : QueryBudget) :
    (prfCkSend1KeyKindProg S b).totalQueries authPrimIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤
      primQueryBudget S b := by
  dsimp only [prfCkSend1KeyKindProg, CostedReduction.totalQueries]
  set F := AuthKindFuels.ofBudget S b
  have hInit := (ckSendKindInitC_bounds S b).2.1
  have hH := (ckSendKindHandleC_allBounds S F).2.2.2.1
  have hFin := (ckSendKindFinishC_bounds S F).2.1
  have hMin : min F.K_on S.N_dh ≤ S.N_dh := Nat.min_le_right _ _
  have hMul : b.q_total * (ckSendKindHandleC S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      b.q_total * (S.N_dh * 26 + 18) :=
    Nat.mul_le_mul_left b.q_total (by omega)
  unfold primQueryBudget
  nlinarith

theorem prfCkSend1KeyKindProg_size_le (S : Setup) (b : QueryBudget) :
    (prfCkSend1KeyKindProg S b).size ≤
      reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) := by
  dsimp only [prfCkSend1KeyKindProg, CostedReduction.size]
  rcases ofBudget_size_bits_m5 S b with ⟨hkon, hkro, hsend, hmdh, havl⟩
  set F := AuthKindFuels.ofBudget S b
  have hInit := (ckSendKindInitC_bounds S b).2.2
  have hH := (ckSendKindHandleC_allBounds S F).2.2.2.2
  have hFin := (ckSendKindFinishC_bounds S F).2.2
  unfold reductionSizeBudget
  omega

theorem prfCkSend1KeyKindProg_blocks (S : Setup) (b : QueryBudget) (ℓ : ℕ) :
    GRedBlockBounded S b ℓ (prfCkSend1KeyKindProg S b) :=
  gredBlockBounded_atomic_of_totalCost_le
    ((rfl : pqAuthPrimIface.smp = _root_.ReductionDsl.pqAtomicSamplers) ▸
      pqAtomicSamplers_sizeHonest)
    one_le_pqAuthPrimIface_qCost one_le_pqAtomicSamplers_sCost S b ℓ (prfCkSend1KeyKindProg S b)
    (prfCkSend1KeyKindProg_totalCost_le_stepCostBudget S b)
    (prfCkSend1KeyKindProg_size_le S b)
    (_root_.Computational.Proofs.SignalPqxdh.PqFixFacts.pqIoF_auth_prim S)
    (_root_.Computational.Proofs.SignalPqxdh.PqFixFacts.pqAtomicSamplers_fixHonest S b)
    (prfCkSend1KeyKindProg_fix S b)

theorem prfCkSend1KeyKindProg_costByKind (S : Setup) (b : QueryBudget) :
    (prfCkSend1KeyKindProg S b).CostBoundedByKind authQueryKind (authKindCounts b)
      (stepCostBudgetSplit S b (b.q_ro + b.q_roRoot)) := by
  refine costBoundedByKind_fin2_of_armCosts (prfCkSend1KeyKindProg S b) authQueryKind (authKindCounts b)
    (ckSendKindHandleC_allBounds S (AuthKindFuels.ofBudget S b)).1
    (ckSendKindHandleC_allBounds S (AuthKindFuels.ofBudget S b)).2.1 ?_
  dsimp only [prfCkSend1KeyKindProg]
  set F := AuthKindFuels.ofBudget S b
  have hInit := (ckSendKindInitC_bounds S b).1
  have hLog := bits_min_send_le_log_sess S b
  have hFin := (ckSendKindFinishC_bounds S F).1
  have hKon : F.K_on = F.M_on := AuthKindFuels.K_on_eq_M_on S b
  have hKdh : min F.K_on S.N_dh = F.M_dh := AuthKindFuels.min_K_on_N_dh S b
  have hKro : F.K_ro ≤ F.M_off + F.M_on := AuthKindFuels.K_ro_le_sum S b
  have hAvl : F.M_off * (4420 * bits F.K_cap + 1750) +
      F.M_on * (8500 * bits F.K_cap + 2100) ≤
      2 ^ 13 * (F.M_off + F.M_on) * (bits F.K_cap + 4) + 924 * F.M_on ^ 2 + 308 * F.M_on :=
    avl_split_budget_le F.M_on F.M_off
  have hQ0 : authKindCounts b 0 = F.M_on := rfl
  have hQ1 : authKindCounts b 1 = F.M_off := rfl
  have hCodec : (authCodec S).codecCost = 32 := rfl
  rw [hQ0, hQ1, hCodec, Nat.max_eq_right (by omega), Nat.max_eq_right (by omega)]
  rw [hKdh, hKon] at hFin ⊢
  have hOn : F.M_on * (160100 + 15000 * F.M_on + 32768 * F.M_dh + 825 * F.K_ro +
        8500 * bits F.K_cap + 32) ≤
      F.M_on * (158032 + 15825 * F.M_on + 32768 * F.M_dh + 825 * F.M_off +
        (8500 * bits F.K_cap + 2100)) :=
    Nat.mul_le_mul_left F.M_on (by omega)
  have hOff : F.M_off * (4420 * bits F.K_cap + 1650 + 32) ≤
      F.M_off * (4420 * bits F.K_cap + 1750) :=
    Nat.mul_le_mul_left F.M_off (by omega)
  refine le_trans ?_ (_root_.SignalPqxdh.Security.le_stepCostBudgetSplit_of_lead_le
    _root_.SignalPqxdh.Security.stepCostLead_floor_le _ _ _)
  change (ckSendKindInitC S b).cost + _ + _ + (ckSendKindFinishC S F).cost ≤
    498016 * (F.M_on + 1) * (F.M_on + 1) +
      2 ^ 15 * (F.M_on + 1) * (F.M_dh + F.M_sess) +
      2 ^ 10 * (F.M_on + F.M_off + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) +
      2 ^ 13 * (F.M_off + F.M_on) * (bits F.K_cap + 4) +
      2 ^ 13 * F.M_off * F.M_on +
      2 ^ 11 * F.M_dh ^ 2 + 2 ^ 8 * F.M_dh * F.M_sess
  nlinarith

end CkSendBounds

/-! ## Section 2: `prfMkSend1KeyKindProg` Cost, Query, Size, Block, and Per-Kind Bounds -/

section MkSendBounds

private abbrev mkPrimW : _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface.Tag → ℕ :=
  chalIfacePrimQueryWeight

private theorem cost_pqPrfMk_eq {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps aiPrfMk.toIface Γ t) :
    @Comp.cost _ _ _ _ pqPrfMkIface Γ t c = c.cost := rfl

private theorem size_pqPrfMk_eq {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps aiPrfMk.toIface Γ t) :
    @Comp.size _ _ _ _ pqPrfMkIface Γ t c = c.size := rfl

private theorem liftPrimComp_queries_r64_mk {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    @Comp.queries _ _ _ _ _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface
      (fun _ => 0) (sampR64W (I := _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface) rfl) Γ t
      (liftPrimComp (C := _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle) c) =
    c.queries (fun _ => 0) (sampR64W rfl) :=
  liftPrimComp_queries (C := _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle) _ _ c

private theorem liftPrimComp_queries_mkPrim_mk {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    @Comp.queries _ _ _ _ _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface
      mkPrimW primWS Γ t
      (liftPrimComp (C := _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle) c) =
    c.queries primW primWS :=
  liftPrimComp_queries (C := _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle) _ _ c

private theorem liftPrimComp_size_mk {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    @Comp.size _ _ _ _ _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Γ t
      (liftPrimComp (C := _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle) c) =
    c.size :=
  liftPrimComp_size (C := _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle) c

private theorem liftPrimComp_litSize_mk {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    @compLitSize _ _ _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Γ t
      (liftPrimComp (C := _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle) c) =
    compLitSize c :=
  liftPrimComp_litSize (C := _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle) c

theorem mapComp_tlPrfMk_cost_le {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Γ t) :
    2 * (Comp.cost (O := pqAtomicOps) (I := pqPrfMkIface) (mapComp tlPrfMk c)) ≤
      3 * c.cost + 78 * c.queries (fun _ => 0) (sampR64W rfl) :=
  mapComp_cost_two_mul_le tlPrfMk c

theorem mapComp_tlPrfMk_queries_le {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Γ t) :
    (Comp.queries (O := pqAtomicOps) (I := pqPrfMkIface)
      authChalIfacePrimQueryWeight samplerZeroQueryWeight (mapComp tlPrfMk c)) ≤
      c.queries chalIfacePrimQueryWeight (fun _ => 0) :=
  mapComp_queries_le tlPrfMk mkPrimW primWS authChalIfacePrimQueryWeight tlPrfMk_primW c

theorem mapComp_tlPrfMk_size_le {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Γ t) :
    (Comp.size (O := pqAtomicOps) (I := pqPrfMkIface) (mapComp tlPrfMk c)) ≤
      10 * c.size + compLitSize c :=
  mapComp_size_le tlPrfMk tlPrfMk_sizeLe c

theorem liftM5Comp1_tlPrfMk_cost_le {a r : PT}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) :
    2 * (@Comp.cost _ _ _ _ pqPrfMkIface Γ (embedTy r) (liftM5Comp1 tlPrfMk c e)) ≤
      2 * e.cost + 4 + 3 * c.cost + 78 * c.queries (fun _ => 0) (sampR64W rfl) :=
  liftM5Comp1_cost_two_mul_le tlPrfMk c e

theorem liftM5Comp1_tlPrfMk_queries_le {a r : PT}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) :
    (@Comp.queries _ _ _ _ pqPrfMkIface authChalIfacePrimQueryWeight samplerZeroQueryWeight
      Γ (embedTy r) (liftM5Comp1 tlPrfMk c e)) ≤
      c.queries chalIfacePrimQueryWeight (fun _ => 0) :=
  liftM5Comp1_queries_le tlPrfMk mkPrimW primWS authChalIfacePrimQueryWeight tlPrfMk_primW c e

theorem liftM5Comp1_tlPrfMk_size_le {a r : PT}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) :
    (@Comp.size _ _ _ _ pqPrfMkIface Γ (embedTy r) (liftM5Comp1 tlPrfMk c e)) ≤
      e.size + 2 + 10 * c.size + compLitSize c :=
  liftM5Comp1_size_le tlPrfMk tlPrfMk_sizeLe c e

theorem liftM5PrimChal1_tlPrfMk_cost_le {a r : PT}
    (c : Comp pqxdhOps pqPrimIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) :
    2 * (@Comp.cost _ _ _ _ pqPrfMkIface Γ (embedTy r) (liftM5PrimChal1 tlPrfMk c e)) ≤
      2 * e.cost + 4 + 3 * c.cost + 78 * c.queries (fun _ => 0) (sampR64W rfl) :=
  liftM5PrimChal1_cost_two_mul_le tlPrfMk c e

theorem liftM5PrimChal1_tlPrfMk_queries_le {a r : PT}
    (c : Comp pqxdhOps pqPrimIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) :
    (@Comp.queries _ _ _ _ pqPrfMkIface authChalIfacePrimQueryWeight samplerZeroQueryWeight
      Γ (embedTy r) (liftM5PrimChal1 tlPrfMk c e)) ≤
      c.queries (fun _ => 1) (fun _ => 0) :=
  liftM5PrimChal1_queries_le tlPrfMk mkPrimW primWS authChalIfacePrimQueryWeight tlPrfMk_primW c e

theorem liftM5PrimChal1_tlPrfMk_size_le {a r : PT}
    (c : Comp pqxdhOps pqPrimIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) :
    (@Comp.size _ _ _ _ pqPrfMkIface Γ (embedTy r) (liftM5PrimChal1 tlPrfMk c e)) ≤
      e.size + 2 + 10 * c.size + compLitSize c :=
  liftM5PrimChal1_size_le tlPrfMk tlPrfMk_sizeLe c e

theorem sampleCkG3_7KC_bounds {Γ₁ Γ₂ Δ : List PT}
    (isIdeal : Var Γ₁ .bool) (ck1_0 : Var Γ₂ (B 32)) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (sampleCkG3_7KC isIdeal ck1_0 (Δ := Δ)).cost ≤ 600 ∧
    (sampleCkG3_7KC isIdeal ck1_0 (Δ := Δ)).queries (fun _ => 0) (sampR64W rfl) = 0 ∧
    (sampleCkG3_7KC isIdeal ck1_0 (Δ := Δ)).queries (fun _ => 1) (fun _ => 0) ≤ 2 ∧
    (sampleCkG3_7KC isIdeal ck1_0 (Δ := Δ)).size ≤ 60 ∧
    compLitSize (sampleCkG3_7KC isIdeal ck1_0 (Δ := Δ)) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [sampleCkG3_7KC, bindV, cost_samplePrim, cost_queryPrim,
      PSamp.cost, _root_.SignalPqxdh.LegacyCosted.Ty.wd, PNat.val_ofNat,
      v, Comp.cost, Expr.cost]
    omega
  · simp [sampleCkG3_7KC, bindV, samplePrim, queryPrim, Comp.queries, sampR64W_prim_bytes32]
  · simp [sampleCkG3_7KC, bindV, samplePrim, queryPrim, Comp.queries]
  · simp [sampleCkG3_7KC, bindV, samplePrim, queryPrim, v, Comp.size, Expr.size]
  · simp [sampleCkG3_7KC, bindV, samplePrim, queryPrim, v, compLitSize, exprLitSize]

theorem sampleMkSendChalKC_bounds {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    (idx : Var Γ₁ .nat) (sc : Var Γ₂ .nat) (isIdeal : Var Γ₃ .bool)
    (mkSeed : Var Γ₄ (B 32)) (salt? : Var Γ₅ (.opt (B 32)))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] :
    (sampleMkSendChalKC idx sc isIdeal mkSeed salt? (Δ := Δ)).cost ≤ 700 ∧
    (sampleMkSendChalKC idx sc isIdeal mkSeed salt? (Δ := Δ)).queries (fun _ => 0) (sampR64W rfl) = 0 ∧
    (sampleMkSendChalKC idx sc isIdeal mkSeed salt? (Δ := Δ)).queries chalIfacePrimQueryWeight (fun _ => 0) ≤ 1 ∧
    (sampleMkSendChalKC idx sc isIdeal mkSeed salt? (Δ := Δ)).size ≤ 80 ∧
    compLitSize (sampleMkSendChalKC idx sc isIdeal mkSeed salt? (Δ := Δ)) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [sampleMkSendChalKC, natLt, natEq, cost_sampleChal, PSamp.cost,
      cost_queryDeriveMk, cost_liftPrimComp, cost_queryPrim,
      _root_.SignalPqxdh.LegacyCosted.Ty.wd, PNat.val_ofNat, v, Comp.cost, Expr.cost]
    omega
  · simp [sampleMkSendChalKC, sampleChal, queryDeriveMk, liftPrimComp, queryPrim, Comp.queries,
      sampR64W_mk_msgKeys80]
  · simp [sampleMkSendChalKC, sampleChal, queryDeriveMk, liftPrimComp, queryPrim, Comp.queries,
      chalIfacePrimQueryWeight]
  · simp [sampleMkSendChalKC, natLt, natEq, sampleChal, queryDeriveMk, liftPrimComp, queryPrim,
      v, Comp.size, Expr.size]
  · simp [sampleMkSendChalKC, natLt, natEq, sampleChal, queryDeriveMk, liftPrimComp, queryPrim,
      v, compLitSize, exprLitSize]

private theorem finishPreparedSendMkChalKC_bounds {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (s : Var Γ₁ mkSendStTy) (p : Var Γ₂ preparedM5SendTy)
    (mkSeed : Var Γ₃ (B 32)) (ck1_1 : Var Γ₄ (B 32))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (finishPreparedSendMkChalKC s p mkSeed ck1_1 (Δ := Δ)).cost ≤ 68000 ∧
    (finishPreparedSendMkChalKC s p mkSeed ck1_1 (Δ := Δ)).queries (fun _ => 0) (sampR64W rfl) = 0 ∧
    (finishPreparedSendMkChalKC s p mkSeed ck1_1 (Δ := Δ)).queries mkPrimW primWS ≤ 3 ∧
    (finishPreparedSendMkChalKC s p mkSeed ck1_1 (Δ := Δ)).size ≤ 1900 ∧
    compLitSize (finishPreparedSendMkChalKC s p mkSeed ck1_1 (Δ := Δ)) ≤ 60 := by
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
    have hFin := finishAuthM5SendNoPE_cost (Γ := Γct) (v p) (v mkSeed) (v ck1_1)
      (v saltV) (v pqV) (v mkV) (v adV) (v ctV) (pmsMsgPlain (v p)) (v mstV)
    dsimp only [Γsecb, Γidx, Γsc, Γslots, Γmst, Γsc', Γsp?, Γsp, Γsalt, Γpq, Γid, Γmk, Γad, Γct,
      idxV, scV, mstV, saltV, pqV, idV, mkV, adV, ctV] at hMk hPers hFin
    simp only [finishPreparedSendMkChalKC, letV, bindV, caseOptV, cost_letC, cost_liftPrimComp,
      cost_queryPrim, firstMsgADE_cost, aNone,
      mkStSecb, mkStIdx, mkStCount, mkStSlots, mkStMst, mkStMk,
      pmsSid, pmsDrKey, pmsSpqrCoins, pmsUEntry, pmsBundle, pmsEphAPk, pmsIsIdeal, pmsMsgPlain,
      peIkAPk, pkbIkB, _root_.SignalPqxdh.LegacyCosted.Ty.wd,
      v, Ext.wk, Comp.cost, Expr.cost, PNat.val_ofNat, authMaxMsgLen_val, authMaxWireLen_val,
      bits_1] at hPers hFin ⊢
    omega
  · simp [finishPreparedSendMkChalKC, letV, bindV, caseOptV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      liftPrimComp, queryPrim, Comp.queries, (sampleMkSendChalKC_bounds _ _ _ _ _).2.1]
  · have hMk : (sampleMkSendChalKC (Δ := Γid) idxV scV idV mkSeed saltV).queries mkPrimW primWS ≤ 1 :=
      (sampleMkSendChalKC_bounds (Δ := Γid) idxV scV idV mkSeed saltV).2.2.1
    dsimp only [Γsecb, Γidx, Γsc, Γslots, Γmst, Γsc', Γsp?, Γsp, Γsalt, Γpq, Γid,
      idxV, scV, saltV, idV] at hMk
    simp only [finishPreparedSendMkChalKC, letV, bindV, caseOptV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      queryPrim, liftPrimComp, Comp.queries, mkPrimW, chalIfacePrimQueryWeight] at hMk ⊢
    omega
  · have hMk := (sampleMkSendChalKC_bounds (Δ := Γid) idxV scV idV mkSeed saltV).2.2.2.1
    have hPers := (m5PersistPreparedSendE_size_le (Γ := Γsp?) (v mstV) (v p)).1
    have hFin := (finishAuthM5SendNoPE_size_le (Γ := Γct) (v p) (v mkSeed) (v ck1_1)
      (v saltV) (v pqV) (v mkV) (v adV) (v ctV) (pmsMsgPlain (v p)) (v mstV)).1
    have hAd := (firstMsgADE_size_le (Γ := Γmk)
      (peIkAPk (pmsUEntry (v p))) (pkbIkB (pmsBundle (v p))) (pmsEphAPk (v p)) (v pqV)).1
    dsimp only [Γsecb, Γidx, Γsc, Γslots, Γmst, Γsc', Γsp?, Γsp, Γsalt, Γpq, Γid, Γmk, Γad, Γct,
      idxV, scV, mstV, saltV, pqV, idV, mkV, adV, ctV] at hMk hPers hFin hAd
    simp only [finishPreparedSendMkChalKC, letV, bindV, caseOptV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      queryPrim, liftPrimComp, aNone, mkStSecb, mkStIdx, mkStCount, mkStSlots, mkStMst, mkStMk,
      pmsSid, pmsDrKey, pmsSpqrCoins, pmsUEntry, pmsBundle, pmsEphAPk, pmsIsIdeal, pmsMsgPlain,
      peIkAPk, pkbIkB, v, Ext.wk, Comp.size, Expr.size, bits_1] at hPers hFin hAd ⊢
    omega
  · have hMk := (sampleMkSendChalKC_bounds (Δ := Γid) idxV scV idV mkSeed saltV).2.2.2.2
    have hPers := (m5PersistPreparedSendE_size_le (Γ := Γsp?) (v mstV) (v p)).2
    have hFin := (finishAuthM5SendNoPE_size_le (Γ := Γct) (v p) (v mkSeed) (v ck1_1)
      (v saltV) (v pqV) (v mkV) (v adV) (v ctV) (pmsMsgPlain (v p)) (v mstV)).2
    have hAd := (firstMsgADE_size_le (Γ := Γmk)
      (peIkAPk (pmsUEntry (v p))) (pkbIkB (pmsBundle (v p))) (pmsEphAPk (v p)) (v pqV)).2
    dsimp only [Γsecb, Γidx, Γsc, Γslots, Γmst, Γsc', Γsp?, Γsp, Γsalt, Γpq, Γid, Γmk, Γad, Γct,
      idxV, scV, mstV, saltV, pqV, idV, mkV, adV, ctV] at hMk hPers hFin hAd
    simp only [finishPreparedSendMkChalKC, letV, bindV, caseOptV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      queryPrim, liftPrimComp, aNone, mkStSecb, mkStIdx, mkStCount, mkStSlots, mkStMst, mkStMk,
      pmsSid, pmsDrKey, pmsSpqrCoins, pmsUEntry, pmsBundle, pmsEphAPk, pmsIsIdeal, pmsMsgPlain,
      peIkAPk, pkbIkB, v, Ext.wk, compLitSize, exprLitSize] at hPers hFin hAd ⊢
    omega

theorem evalTypeAMkChalKC_bounds (K_on : ℕ) {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    (idx : Var Γ₁ .nat) (slots : Var Γ₂ slotOfSidTy) (mst : Var Γ₃ authM5StateTy)
    (sess : Var Γ₄ idealAuthSessionTy) (salt? : Var Γ₅ (.opt (B 32)))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] :
    (evalTypeAMkChalKC K_on idx slots mst sess salt? (Δ := Δ)).cost ≤ 1200 + K_on * 240 ∧
    (evalTypeAMkChalKC K_on idx slots mst sess salt? (Δ := Δ)).queries (fun _ => 0) (sampR64W rfl) = 0 ∧
    (evalTypeAMkChalKC K_on idx slots mst sess salt? (Δ := Δ)).queries chalIfacePrimQueryWeight (fun _ => 0) ≤ 1 ∧
    (evalTypeAMkChalKC K_on idx slots mst sess salt? (Δ := Δ)).size ≤ 650 + 2 * bits K_on ∧
    compLitSize (evalTypeAMkChalKC K_on idx slots mst sess salt? (Δ := Δ)) ≤ 200 := by
  let Δ' : List PT := .nat :: (.prod sessionIdTy .nat) :: Δ
  have hCacheC := evalMkSaltCacheKC_cost_le K_on
    (m5Mkc (v (Δ := Δ') mst)) (iasSid (v (Δ := Δ') sess)) (saltBytesE (v (Δ := Δ') salt?))
  have hCacheR := evalMkSaltCacheKC_r64_eq K_on
    (m5Mkc (v (Δ := Δ') mst)) (iasSid (v (Δ := Δ') sess)) (saltBytesE (v (Δ := Δ') salt?))
  have hCacheP := evalMkSaltCacheKC_prim_eq K_on
    (m5Mkc (v (Δ := Δ') mst)) (iasSid (v (Δ := Δ') sess)) (saltBytesE (v (Δ := Δ') salt?))
  have hCacheS := evalMkSaltCacheKC_size_le K_on
    (m5Mkc (v (Δ := Δ') mst)) (iasSid (v (Δ := Δ') sess)) (saltBytesE (v (Δ := Δ') salt?))
  dsimp only [Δ'] at hCacheC hCacheR hCacheP hCacheS
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold evalTypeAMkChalKC
    simp only [letV, bindV, caseOptV, cost_letC, cost_liftPrimComp, eFind, sidEq_cost, natEq, natLt,
      sameSaltKeyE_cost, saltBytesE_cost, cost_queryDeriveMk, cost_queryPrim,
      m5Mkc, iasSid, iasSpqrSalt?, iasMkSeed, iasMsgKeys,
      _root_.SignalPqxdh.LegacyCosted.Ty.wd, v, Ext.wk, Comp.cost, Expr.cost, PNat.val_ofNat]
      at hCacheC ⊢
    omega
  · unfold evalTypeAMkChalKC
    simp only [letV, bindV, caseOptV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      queryDeriveMk, queryPrim, liftPrimComp_queries_r64_mk, liftPrimComp, Comp.queries,
      hCacheR, max_self, Nat.add_zero]
  · change (evalTypeAMkChalKC K_on idx slots mst sess salt? (Δ := Δ)).queries mkPrimW primWS ≤ 1
    unfold evalTypeAMkChalKC
    simp only [letV, bindV, caseOptV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      queryDeriveMk, queryPrim, liftPrimComp_queries_mkPrim_mk, liftPrimComp, Comp.queries,
      hCacheP, mkPrimW, chalIfacePrimQueryWeight]
    omega
  · unfold evalTypeAMkChalKC
    simp only [letV, bindV, caseOptV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      queryDeriveMk, queryPrim, liftPrimComp_size_mk, liftPrimComp, eFind, sidEq,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet2,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.nat3Eq,
      nat2Eq, natEq, natLt,
      sameSaltKeyE, saltBytesE, bytesBeq, eCaseOpt, eCaseSum, takeKB, catB, litB,
      m5Mkc, iasSid, iasSpqrSalt?, iasMkSeed, iasMsgKeys,
      v, Ext.wk, Comp.size, Expr.size, pqxdhOps_opSize_inl] at hCacheS ⊢
    omega
  · unfold evalTypeAMkChalKC
    have hL32 : (List.replicate 32 (0 : UInt8)).length = 32 := List.length_replicate
    simp only [letV, bindV, caseOptV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      queryDeriveMk, queryPrim, liftPrimComp_litSize_mk, liftPrimComp, eFind, sidEq,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet2,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.nat3Eq,
      nat2Eq, natEq, natLt,
      sameSaltKeyE, saltBytesE, bytesBeq, eCaseOpt, eCaseSum, takeKB, catB, litB,
      m5Mkc, iasSid, iasSpqrSalt?, iasMkSeed, iasMsgKeys,
      v, Ext.wk, compLitSize, exprLitSize, pqOpLitSize, hL32] at hCacheS ⊢
    omega

theorem evalRecvScheduleMkChalKC_bounds (K_on K_ro : ℕ) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (idx : Var Γ₁ .nat) (slots : Var Γ₂ slotOfSidTy)
    (mst : Var Γ₃ authM5StateTy) (p : Var Γ₄ preparedM5RecvTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (evalRecvScheduleMkChalKC K_on K_ro idx slots mst p (Δ := Δ)).cost ≤
      52500 + K_on * 250 + K_ro * 550 ∧
    (evalRecvScheduleMkChalKC K_on K_ro idx slots mst p (Δ := Δ)).queries (fun _ => 0) (sampR64W rfl) = 0 ∧
    (evalRecvScheduleMkChalKC K_on K_ro idx slots mst p (Δ := Δ)).queries chalIfacePrimQueryWeight (fun _ => 0) ≤ 5 ∧
    (evalRecvScheduleMkChalKC K_on K_ro idx slots mst p (Δ := Δ)).size ≤
      3500 + 4 * bits K_on + 4 * bits K_ro ∧
    compLitSize (evalRecvScheduleMkChalKC K_on K_ro idx slots mst p (Δ := Δ)) ≤ 240 := by
  let Γdec : List PT := authM5StateTy :: Δ
  let Γsess : List PT := idealAuthSessionTy :: Γdec
  let Γst : List PT := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authStateTy :: Γsess
  let spRTy : PT := .prod (B 32) (.opt (B 32))
  let Γsp? : List PT := (PTag.spqrInitRecv 32 authMaxWireLen).cod :: Γst
  let Γsp : List PT := spRTy :: Γsp?
  let Γsalt : List PT := .opt (B 32) :: Γsp
  let decV : Var Γdec authM5StateTy := .zero
  let sessV : Var Γsess idealAuthSessionTy := .zero
  let saltV : Var Γsalt (.opt (B 32)) := .zero
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hG1 := evalRecvScheduleG3_7KC_cost_le K_on K_ro (Δ := Γdec) decV p
    have hG2 := evalRecvScheduleG3_7KC_cost_le K_on K_ro (Δ := Γsess) decV p
    have hAMk := (evalTypeAMkChalKC_bounds K_on (Δ := Γsalt) idx slots mst sessV saltV).1
    dsimp only [Γdec, Γsess, Γst, spRTy, Γsp?, Γsp, Γsalt, decV, sessV, saltV] at hG1 hG2 hAMk
    simp only [evalRecvScheduleMkChalKC, evalTypeARecvMkChalKC, letV, bindV, caseOptV,
      cost_letC, cost_liftPrimComp, cost_queryPrim,
      m5Upd, m5Base, m5Hyb, ahsBase, m5Irc, m5Mkc, pmrHstDec, pmrMatched?, pmrSameEph, pmrAd, pmrMsg,
      pkmPqRatchetMsg, pkmAeadCt, iasDrKey, iasRk1, iasCk1_1, asRoCache, asRootRoCache,
      _root_.SignalPqxdh.LegacyCosted.Ty.wd, v, Ext.wk, Comp.cost, Expr.cost,
      PNat.val_ofNat, authMaxWireLen_val]
    omega
  · simp [evalRecvScheduleMkChalKC, evalTypeARecvMkChalKC, letV, bindV, caseOptV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      queryPrim, liftPrimComp_queries_r64_mk, liftPrimComp, Comp.queries,
      evalRecvScheduleG3_7KC_r64_eq, (evalTypeAMkChalKC_bounds K_on _ _ _ _ _).2.1]
  · change (evalRecvScheduleMkChalKC K_on K_ro idx slots mst p (Δ := Δ)).queries mkPrimW primWS ≤ 5
    have hG1 := evalRecvScheduleG3_7KC_prim_le K_on K_ro (Δ := Γdec) decV p
    have hG2 := evalRecvScheduleG3_7KC_prim_le K_on K_ro (Δ := Γsess) decV p
    have hAMk : (evalTypeAMkChalKC K_on (Δ := Γsalt) idx slots mst sessV saltV).queries mkPrimW primWS ≤ 1 :=
      (evalTypeAMkChalKC_bounds K_on (Δ := Γsalt) idx slots mst sessV saltV).2.2.1
    dsimp only [Γdec, Γsess, Γst, spRTy, Γsp?, Γsp, Γsalt, decV, sessV, saltV] at hG1 hG2 hAMk
    simp only [evalRecvScheduleMkChalKC, evalTypeARecvMkChalKC, letV, bindV, caseOptV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      queryPrim, liftPrimComp_queries_mkPrim_mk, liftPrimComp, Comp.queries,
      mkPrimW, chalIfacePrimQueryWeight] at hAMk ⊢
    omega
  · have hG1 := (evalRecvScheduleG3_7KC_size_le K_on K_ro (Δ := Γdec) decV p).1
    have hG2 := (evalRecvScheduleG3_7KC_size_le K_on K_ro (Δ := Γsess) decV p).1
    have hAMk := (evalTypeAMkChalKC_bounds K_on (Δ := Γsalt) idx slots mst sessV saltV).2.2.2.1
    dsimp only [Γdec, Γsess, Γst, spRTy, Γsp?, Γsp, Γsalt, decV, sessV, saltV] at hG1 hG2 hAMk
    simp only [evalRecvScheduleMkChalKC, evalTypeARecvMkChalKC, letV, bindV, caseOptV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      queryPrim, liftPrimComp_size_mk, liftPrimComp,
      m5Upd, m5Base, m5Hyb, ahsBase, m5Irc, m5Mkc, pmrHstDec, pmrMatched?, pmrSameEph, pmrAd, pmrMsg,
      pkmPqRatchetMsg, pkmAeadCt, iasDrKey, iasRk1, iasCk1_1, asRoCache, asRootRoCache,
      v, Ext.wk, Comp.size, Expr.size]
    omega
  · have hG1 := (evalRecvScheduleG3_7KC_size_le K_on K_ro (Δ := Γdec) decV p).2
    have hG2 := (evalRecvScheduleG3_7KC_size_le K_on K_ro (Δ := Γsess) decV p).2
    have hAMk := (evalTypeAMkChalKC_bounds K_on (Δ := Γsalt) idx slots mst sessV saltV).2.2.2.2
    dsimp only [Γdec, Γsess, Γst, spRTy, Γsp?, Γsp, Γsalt, decV, sessV, saltV] at hG1 hG2 hAMk
    simp only [evalRecvScheduleMkChalKC, evalTypeARecvMkChalKC, letV, bindV, caseOptV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      queryPrim, liftPrimComp_litSize_mk, liftPrimComp,
      m5Upd, m5Base, m5Hyb, ahsBase, m5Irc, m5Mkc, pmrHstDec, pmrMatched?, pmrSameEph, pmrAd, pmrMsg,
      pkmPqRatchetMsg, pkmAeadCt, iasDrKey, iasRk1, iasCk1_1, asRoCache, asRootRoCache,
      v, Ext.wk, compLitSize, exprLitSize]
    omega

private theorem mkSendLegSendC_bounds (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    (mkSendLegSendC S K_on K_ro opk).cost ≤
      106000 + K_on * 3600 + min K_on S.N_dh * 1900 + K_ro * 550 ∧
    (mkSendLegSendC S K_on K_ro opk).queries (fun _ => 0) (sampR64W rfl) = 0 ∧
    (mkSendLegSendC S K_on K_ro opk).queries mkPrimW primWS ≤ min K_on S.N_dh * 20 + 18 ∧
    (mkSendLegSendC S K_on K_ro opk).size ≤
      3600 + 8 * bits K_on + 12 * bits (min K_on S.N_dh) + 2 * bits K_ro ∧
    compLitSize (mkSendLegSendC S K_on K_ro opk) ≤ 180 := by
  let Γ0 : List PT := [.prod mkSendStTy sendQTy]
  let Γs : List PT := mkSendStTy :: Γ0
  let Γx : List PT := sendQTy :: Γs
  let Γsecb : List PT := .bool :: Γx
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
  let mstV : Var Γmst authM5StateTy := .zero
  let pV : Var Γp preparedM5SendTy := .zero
  let idV : Var Γid .bool := .zero
  let ck0V : Var Γck0 (B 32) := .zero
  let msV : Var Γms (B 32) := .zero
  let c1V : Var Γc1 (B 32) := .zero
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hP := prepareAuthM5SendKC_cost_le true S K_on K_ro opk (.bool false) (Δ := Γbu) mstV xV
    have hCk := (sampleCkG3_7KC_bounds (Δ := Γck0) idV ck0V).1
    have hF := (finishPreparedSendMkChalKC_bounds (Δ := Γc1) sV pV msV c1V).1
    dsimp only [Γ0, Γs, Γx, Γsecb, Γidx, Γsc, Γslots, Γmst, Γsc', ΓsInc, Γbu, Γp?, Γp,
      Γid, Γck0, Γckp, Γms, Γc1, sV, xV, mstV, pV, idV, ck0V, msV, c1V] at hP hCk hF
    cases opk <;>
      (simp only [mkSendLegSendC, letV, bindV, caseOptV, cost_letC, cost_liftPrimComp,
        mkStSecb, mkStIdx, mkStCount, mkStSlots, mkStMst, mkStMk,
        pmsIsIdeal, pmsCk1_0, isSomeE, pkbOpkB?, aNone,
        Bool.false_eq_true, ↓reduceIte, v, Ext.wk, Comp.cost, Expr.cost, bits_1] at hP ⊢; omega)
  · cases opk <;>
      simp [mkSendLegSendC, letV, bindV, caseOptV,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.queries,
        liftPrimComp_queries_r64_mk, prepareAuthM5SendKC_r64_eq, (sampleCkG3_7KC_bounds _ _).2.1,
        (finishPreparedSendMkChalKC_bounds _ _ _ _).2.1]
  · have hP := prepareAuthM5SendKC_prim_le true S K_on K_ro opk (.bool false) (Δ := Γbu) mstV xV
    have hCk : (sampleCkG3_7KC (Δ := Γck0) idV ck0V).queries primW primWS ≤ 2 :=
      (sampleCkG3_7KC_bounds (Δ := Γck0) idV ck0V).2.2.1
    have hF := (finishPreparedSendMkChalKC_bounds (Δ := Γc1) sV pV msV c1V).2.2.1
    dsimp only [Γ0, Γs, Γx, Γsecb, Γidx, Γsc, Γslots, Γmst, Γsc', ΓsInc, Γbu, Γp?, Γp,
      Γid, Γck0, Γckp, Γms, Γc1, sV, xV, mstV, pV, idV, ck0V, msV, c1V] at hP hCk hF
    cases opk <;>
      (simp only [mkSendLegSendC, letV, bindV, caseOptV,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
        Comp.queries, liftPrimComp_queries_mkPrim_mk]; omega)
  · have hP := (prepareAuthM5SendKC_size_le true S K_on K_ro opk (.bool false) (Δ := Γbu) mstV xV).1
    have hCk := (sampleCkG3_7KC_bounds (Δ := Γck0) idV ck0V).2.2.2.1
    have hF := (finishPreparedSendMkChalKC_bounds (Δ := Γc1) sV pV msV c1V).2.2.2.1
    dsimp only [Γ0, Γs, Γx, Γsecb, Γidx, Γsc, Γslots, Γmst, Γsc', ΓsInc, Γbu, Γp?, Γp,
      Γid, Γck0, Γckp, Γms, Γc1, sV, xV, mstV, pV, idV, ck0V, msV, c1V] at hP hCk hF
    cases opk <;>
      (simp only [mkSendLegSendC, letV, bindV, caseOptV,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
        liftPrimComp_size_mk, mkStSecb, mkStIdx, mkStCount, mkStSlots, mkStMst, mkStMk,
        pmsIsIdeal, pmsCk1_0, isSomeE, pkbOpkB?, aNone,
        Bool.false_eq_true, ↓reduceIte, v, Ext.wk, Comp.size, Expr.size, bits_1] at hP ⊢; omega)
  · have hP := (prepareAuthM5SendKC_size_le true S K_on K_ro opk (.bool false) (Δ := Γbu) mstV xV).2
    have hCk := (sampleCkG3_7KC_bounds (Δ := Γck0) idV ck0V).2.2.2.2
    have hF := (finishPreparedSendMkChalKC_bounds (Δ := Γc1) sV pV msV c1V).2.2.2.2
    dsimp only [Γ0, Γs, Γx, Γsecb, Γidx, Γsc, Γslots, Γmst, Γsc', ΓsInc, Γbu, Γp?, Γp,
      Γid, Γck0, Γckp, Γms, Γc1, sV, xV, mstV, pV, idV, ck0V, msV, c1V] at hP hCk hF
    cases opk <;>
      (simp only [mkSendLegSendC, letV, bindV, caseOptV,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
        liftPrimComp_litSize_mk, mkStSecb, mkStIdx, mkStCount, mkStSlots, mkStMst, mkStMk,
        pmsIsIdeal, pmsCk1_0, isSomeE, pkbOpkB?, aNone,
        Bool.false_eq_true, ↓reduceIte, v, Ext.wk, compLitSize, exprLitSize] at hP ⊢; omega)

private theorem mkSendLegRecvC_bounds (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    (mkSendLegRecvC S K_on K_ro opk).cost ≤
      88000 + K_on * 570 + min K_on S.N_dh * 28200 + K_ro * 550 ∧
    (mkSendLegRecvC S K_on K_ro opk).queries (fun _ => 0) (sampR64W rfl) = 0 ∧
    (mkSendLegRecvC S K_on K_ro opk).queries mkPrimW primWS ≤ min K_on S.N_dh * 26 + 16 ∧
    (mkSendLegRecvC S K_on K_ro opk).size ≤
      7500 + 14 * bits K_on + 10 * bits (min K_on S.N_dh) + 4 * bits K_ro ∧
    compLitSize (mkSendLegRecvC S K_on K_ro opk) ≤ 400 := by
  let Γ0 : List PT := [.prod mkSendStTy recvQTy]
  let Γs : List PT := mkSendStTy :: Γ0
  let Γx : List PT := recvQTy :: Γs
  let Γsecb : List PT := .bool :: Γx
  let Γidx : List PT := .nat :: Γsecb
  let Γsc : List PT := .nat :: Γidx
  let Γslots : List PT := slotOfSidTy :: Γsc
  let Γmst : List PT := authM5StateTy :: Γslots
  let Γp? : List PT := .opt preparedM5RecvTy :: Γmst
  let Γp : List PT := preparedM5RecvTy :: Γp?
  let Γsr : List PT := m5RecvSchedResTy :: Γp
  let Γtag : List PT := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvFinishTagTy :: Γsr
  let xV : Var Γx recvQTy := .zero
  let idxV : Var Γidx .nat := .zero
  let slotsV : Var Γslots slotOfSidTy := .zero
  let mstV : Var Γmst authM5StateTy := .zero
  let pV : Var Γp preparedM5RecvTy := .zero
  let srV : Var Γsr m5RecvSchedResTy := .zero
  let tagV : Var Γtag _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvFinishTagTy := .zero
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hP := prepareAuthM5RecvKC_cost_le true S K_on opk (Δ := Γmst) mstV xV
    have hS := (evalRecvScheduleMkChalKC_bounds K_on K_ro (Δ := Γp) idxV slotsV mstV pV).1
    have hF := finishAuthM5RecvKC_cost_le true S K_on (Δ := Γtag) tagV (v srV)
    dsimp only [Γ0, Γs, Γx, Γsecb, Γidx, Γsc, Γslots, Γmst, Γp?, Γp, Γsr, Γtag,
      xV, idxV, slotsV, mstV, pV, srV, tagV] at hP hS hF
    simp only [mkSendLegRecvC, letV, bindV, caseOptV, cost_letC, cost_liftPrimComp,
      mkStSecb, mkStIdx, mkStCount, mkStSlots, mkStMst, mkStMk, pmrTag, aNone,
      v, Ext.wk, Comp.cost, Expr.cost] at hF ⊢
    omega
  · simp [mkSendLegRecvC, letV, bindV, caseOptV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.queries,
      liftPrimComp_queries_r64_mk, prepareAuthM5RecvKC_r64_eq,
      (evalRecvScheduleMkChalKC_bounds K_on K_ro _ _ _ _).2.1, finishAuthM5RecvKC_r64_eq]
  · have hP := prepareAuthM5RecvKC_prim_le true S K_on opk (Δ := Γmst) mstV xV
    have hS : (evalRecvScheduleMkChalKC K_on K_ro (Δ := Γp) idxV slotsV mstV pV).queries mkPrimW primWS ≤ 5 :=
      (evalRecvScheduleMkChalKC_bounds K_on K_ro (Δ := Γp) idxV slotsV mstV pV).2.2.1
    have hF := finishAuthM5RecvKC_prim_le true S K_on (Δ := Γtag) tagV (v srV)
    dsimp only [Γ0, Γs, Γx, Γsecb, Γidx, Γsc, Γslots, Γmst, Γp?, Γp, Γsr, Γtag,
      xV, idxV, slotsV, mstV, pV, srV, tagV] at hP hS hF
    simp only [mkSendLegRecvC, letV, bindV, caseOptV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      Comp.queries, liftPrimComp_queries_mkPrim_mk]
    omega
  · have hP := (prepareAuthM5RecvKC_size_le true S K_on opk (Δ := Γmst) mstV xV).1
    have hS := (evalRecvScheduleMkChalKC_bounds K_on K_ro (Δ := Γp) idxV slotsV mstV pV).2.2.2.1
    have hF := (finishAuthM5RecvKC_size_le true S K_on (Δ := Γtag) tagV (v srV)).1
    dsimp only [Γ0, Γs, Γx, Γsecb, Γidx, Γsc, Γslots, Γmst, Γp?, Γp, Γsr, Γtag,
      xV, idxV, slotsV, mstV, pV, srV, tagV] at hP hS hF
    simp only [mkSendLegRecvC, letV, bindV, caseOptV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      liftPrimComp_size_mk, mkStSecb, mkStIdx, mkStCount, mkStSlots, mkStMst, mkStMk, pmrTag, aNone,
      v, Ext.wk, Comp.size, Expr.size] at hF ⊢
    omega
  · have hP := (prepareAuthM5RecvKC_size_le true S K_on opk (Δ := Γmst) mstV xV).2
    have hS := (evalRecvScheduleMkChalKC_bounds K_on K_ro (Δ := Γp) idxV slotsV mstV pV).2.2.2.2
    have hF := (finishAuthM5RecvKC_size_le true S K_on (Δ := Γtag) tagV (v srV)).2
    dsimp only [Γ0, Γs, Γx, Γsecb, Γidx, Γsc, Γslots, Γmst, Γp?, Γp, Γsr, Γtag,
      xV, idxV, slotsV, mstV, pV, srV, tagV] at hP hS hF
    simp only [mkSendLegRecvC, letV, bindV, caseOptV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      liftPrimComp_litSize_mk, mkStSecb, mkStIdx, mkStCount, mkStSlots, mkStMst, mkStMk, pmrTag, aNone,
      v, Ext.wk, compLitSize, exprLitSize] at hF ⊢
    omega

theorem mkSendKindInitC_bounds (S : Setup) (b : QueryBudget) :
    (mkSendKindInitC S b).cost ≤ 800 + 2 * bits (min b.q_total S.N_send_tot) ∧
    (mkSendKindInitC S b).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight = 0 ∧
    (mkSendKindInitC S b).size ≤ 2000 + 20 * bits (min b.q_total S.N_send_tot) := by
  have hc : (mkSendInitDslK S b.q_total).cost ≤ 80 + bits (min b.q_total S.N_send_tot) := by
    simp only [mkSendInitDslK, bindV, mkStMk, emptyAuthM5StateE, emptyAuthHybridStE,
      emptyAuthStE, ahsMk, stMk, cost_sampleChal, PSamp.cost, PSamp.ty,
      _root_.SignalPqxdh.LegacyCosted.Ty.wd, v, Comp.cost, Expr.cost, bits_0]
    omega
  have hr64 : (mkSendInitDslK S b.q_total).queries (fun _ => 0) (sampR64W rfl) = 0 := by
    simp [mkSendInitDslK, bindV, sampleChal, Comp.queries, sampR64W_mk_bool, sampR64W_mk_index]
  have hq : (mkSendInitDslK S b.q_total).queries chalIfacePrimQueryWeight (fun _ => 0) = 0 := by
    simp [mkSendInitDslK, bindV, sampleChal, Comp.queries]
  have hs : (mkSendInitDslK S b.q_total).size ≤ 140 + 2 * bits (min b.q_total S.N_send_tot) := by
    simp only [mkSendInitDslK, bindV, mkStMk, emptyAuthM5StateE, emptyAuthHybridStE,
      emptyAuthStE, ahsMk, stMk, sampleChal, v, Comp.size, Expr.size, bits_0]
    omega
  have hl : compLitSize (mkSendInitDslK S b.q_total) = 0 := by
    simp [mkSendInitDslK, bindV, mkStMk, emptyAuthM5StateE, emptyAuthHybridStE,
      emptyAuthStE, ahsMk, stMk, sampleChal, v, compLitSize, exprLitSize]
  have hmC := mapComp_tlPrfMk_cost_le (mkSendInitDslK S b.q_total)
  have hmQ := mapComp_tlPrfMk_queries_le (mkSendInitDslK S b.q_total)
  have hmS := mapComp_tlPrfMk_size_le (mkSendInitDslK S b.q_total)
  have heC := emptyRoBothAvlE_cost_le (Γ := [embedTy (.prod .unit mkSendStTy), .unit])
  have heS := emptyRoBothAvlE_size_le (Γ := [embedTy (.prod .unit mkSendStTy), .unit])
  refine ⟨?_, ?_, ?_⟩
  · unfold mkSendKindInitC
    simp only [Comp.cost, Expr.cost, Expr.v0]
    rw [hr64] at hmC; omega
  · unfold mkSendKindInitC
    simp only [Comp.queries, Nat.add_zero]
    rw [hq] at hmQ; exact Nat.eq_zero_of_le_zero hmQ
  · unfold mkSendKindInitC
    simp only [Comp.size, Expr.size, Expr.v0]; omega

theorem syncMkSendShadowRespC_bounds (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (rsE : Expr pqAtomicOps Γ (.prod authRespAtomicTy (embedTy mkSendStTy)))
    (roE : Expr pqAtomicOps Γ roBothAvlTy) :
    (syncMkSendShadowRespC cap rsE roE).cost ≤ 8500 * bits cap + 2100 + rsE.cost + roE.cost ∧
    (syncMkSendShadowRespC cap rsE roE).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight = 0 ∧
    (syncMkSendShadowRespC cap rsE roE).size ≤ 3900 + 4 * bits (avlHeightCap cap) + rsE.size + roE.size := by
  let Γ' : List (Ty pqAtomicSig) := (.prod (.prod authRespAtomicTy (embedTy mkSendStTy)) roBothAvlTy) :: Γ
  let mE : Expr pqAtomicOps Γ' _ := mkAtomMstE (.snd (.fst .v0))
  have hSC := syncRoBothC_cost_le (I := pqPrfMkIface) cap (m5RoCacheE mE) (m5RootRoCacheE mE) (.snd .v0)
  have hSQ := syncRoBothC_queries_zero (I := pqPrfMkIface) authChalIfacePrimQueryWeight
    samplerZeroQueryWeight cap (m5RoCacheE mE) (m5RootRoCacheE mE) (.snd .v0)
  have hSS := syncRoBothC_size_le (I := pqPrfMkIface) cap (m5RoCacheE mE) (m5RootRoCacheE mE) (.snd .v0)
  have hRC := m5RoCacheE_cost mE
  have hRtC := m5RootRoCacheE_cost mE
  have hRS := m5RoCacheE_size mE
  have hRtS := m5RootRoCacheE_size mE
  dsimp only [mE, Γ'] at hSC hSQ hSS hRC hRtC hRS hRtS
  refine ⟨?_, ?_, ?_⟩
  · unfold syncMkSendShadowRespC
    simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v1, mkAtomMstE] at hSC hRC hRtC ⊢; omega
  · unfold syncMkSendShadowRespC
    simp only [Comp.queries, Nat.zero_add, Nat.add_zero]
    exact hSQ
  · unfold syncMkSendShadowRespC
    simp only [Comp.size, Expr.size, Expr.v0, Expr.v1, mkAtomMstE] at hSS hRS hRtS ⊢; omega

theorem mkSendBaseArmC_bounds (S : Setup) {arg : PT}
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
      (fun _ => 1) (fun _ => 0) ≤ Q)
    (hSz : (step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (.zero : Var [authM5StateTy, .prod authM5StateTy arg] authM5StateTy)
      (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] arg)).size ≤ Sz)
    (hLt : compLitSize (step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (.zero : Var [authM5StateTy, .prod authM5StateTy arg] authM5StateTy)
      (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] arg)) ≤ Lt) :
    2 * (mkSendBaseArmC S step).cost ≤ 3 * C + 78 * R + 120 ∧
    (mkSendBaseArmC S step).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q ∧
    (mkSendBaseArmC S step).size ≤ 10 * Sz + Lt + 150 := by
  let body : Comp pqxdhOps pqPrimIface [.prod authM5StateTy arg] RSM5 :=
    letV (.fst (.var .zero)) fun mst => letV (.snd (.var (.succ .zero))) fun x => step mst x
  have hBodyC : body.cost ≤ C + 8 := by
    simp only [body, letV, cost_letC, Expr.cost]; omega
  have hBodyR : body.queries (fun _ => 0) (sampR64W rfl) ≤ R := by
    simp only [body, letV, queries_letC]; exact hR
  have hBodyQ : body.queries primW primWS ≤ Q := by
    simp only [body, letV, queries_letC]; exact hQ
  have hBodyS : body.size ≤ Sz + 8 := by
    simp only [body, letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      Comp.size, Expr.size]; omega
  have hBodyL : compLitSize body ≤ Lt := by
    simp only [body, letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      compLitSize, exprLitSize]; omega
  have hbC := liftM5PrimChal1_tlPrfMk_cost_le body
    (.pair (mkAtomMstE (.fst (.v1 : Expr pqAtomicOps [embedTy arg, mkSendShadowStTy, authQueryAtomicTy] _))) .v0)
  have hbQ := liftM5PrimChal1_tlPrfMk_queries_le body
    (.pair (mkAtomMstE (.fst (.v1 : Expr pqAtomicOps [embedTy arg, mkSendShadowStTy, authQueryAtomicTy] _))) .v0)
  have hbS := liftM5PrimChal1_tlPrfMk_size_le body
    (.pair (mkAtomMstE (.fst (.v1 : Expr pqAtomicOps [embedTy arg, mkSendShadowStTy, authQueryAtomicTy] _))) .v0)
  refine ⟨?_, ?_, ?_⟩
  · unfold mkSendBaseArmC
    dsimp only [body] at hBodyC hBodyR hbC
    simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2, mkAtomMstE] at hbC ⊢
    omega
  · unfold mkSendBaseArmC
    simp only [Comp.queries, Nat.add_zero]
    exact hbQ.trans hBodyQ
  · unfold mkSendBaseArmC
    dsimp only [body] at hBodyS hBodyL hbS
    simp only [Comp.size, Expr.size, Expr.v0, Expr.v1, Expr.v2, mkAtomMstE] at hbS ⊢
    omega

private theorem mkSendArm_send_bounds (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (mkSendArm_send S F opk).cost ≤
      162000 + 5400 * F.K_on + 2850 * min F.K_on S.N_dh + 825 * F.K_ro + 8500 * bits F.K_cap ∧
    (mkSendArm_send S F opk).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      min F.K_on S.N_dh * 20 + 18 ∧
    (mkSendArm_send S F opk).size ≤
      41000 + 80 * bits F.K_on + 120 * bits (min F.K_on S.N_dh) + 20 * bits F.K_ro +
        4 * bits (avlHeightCap F.K_cap) := by
  rcases mkSendLegSendC_bounds S F.K_on F.K_ro opk with ⟨hC, hR, hP, hS, hL⟩
  have hlC := liftM5Comp1_tlPrfMk_cost_le (mkSendLegSendC S F.K_on F.K_ro opk)
    (.pair (.fst (.v1 : Expr pqAtomicOps [authSendQAtomicTy, mkSendShadowStTy, authQueryAtomicTy] _)) .v0)
  have hlQ := liftM5Comp1_tlPrfMk_queries_le (mkSendLegSendC S F.K_on F.K_ro opk)
    (.pair (.fst (.v1 : Expr pqAtomicOps [authSendQAtomicTy, mkSendShadowStTy, authQueryAtomicTy] _)) .v0)
  have hlS := liftM5Comp1_tlPrfMk_size_le (mkSendLegSendC S F.K_on F.K_ro opk)
    (.pair (.fst (.v1 : Expr pqAtomicOps [authSendQAtomicTy, mkSendShadowStTy, authQueryAtomicTy] _)) .v0)
  refine ⟨?_, ?_, ?_⟩
  · unfold mkSendArm_send
    simp only [Comp.cost]
    refine (Nat.add_le_add_right (Nat.add_le_add (le_refl _) (syncMkSendShadowRespC_bounds _ _ _).1) 1).trans ?_
    simp only [Expr.cost, Expr.v0, Expr.v1, Expr.v2] at hlC ⊢
    rw [hR] at hlC; omega
  · unfold mkSendArm_send
    simp only [Comp.queries]
    have hSyQ : (syncMkSendShadowRespC F.K_cap
        (.v0 : Expr pqAtomicOps [embedTy (.prod authRespTy mkSendStTy), authSendQAtomicTy,
          mkSendShadowStTy, authQueryAtomicTy] _)
        (.snd .v2)).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight = 0 :=
      (syncMkSendShadowRespC_bounds F.K_cap _ _).2.1
    exact (Nat.add_le_add (hlQ.trans hP) (le_of_eq hSyQ)).trans (by omega)
  · unfold mkSendArm_send
    simp only [Comp.size]
    refine (Nat.add_le_add_right (Nat.add_le_add (le_refl _) (syncMkSendShadowRespC_bounds _ _ _).2.2) 1).trans ?_
    simp only [Expr.size, Expr.v0, Expr.v1, Expr.v2] at hlS ⊢; omega

private theorem mkSendArm_recv_bounds (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (mkSendArm_recv S F opk).cost ≤
      134500 + 855 * F.K_on + 42300 * min F.K_on S.N_dh + 825 * F.K_ro + 8500 * bits F.K_cap ∧
    (mkSendArm_recv S F opk).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      min F.K_on S.N_dh * 26 + 16 ∧
    (mkSendArm_recv S F opk).size ≤
      80000 + 140 * bits F.K_on + 100 * bits (min F.K_on S.N_dh) + 40 * bits F.K_ro +
        4 * bits (avlHeightCap F.K_cap) := by
  rcases mkSendLegRecvC_bounds S F.K_on F.K_ro opk with ⟨hC, hR, hP, hS, hL⟩
  have hlC := liftM5Comp1_tlPrfMk_cost_le (mkSendLegRecvC S F.K_on F.K_ro opk)
    (.pair (.fst (.v1 : Expr pqAtomicOps [authRecvQAtomicTy, mkSendShadowStTy, authQueryAtomicTy] _)) .v0)
  have hlQ := liftM5Comp1_tlPrfMk_queries_le (mkSendLegRecvC S F.K_on F.K_ro opk)
    (.pair (.fst (.v1 : Expr pqAtomicOps [authRecvQAtomicTy, mkSendShadowStTy, authQueryAtomicTy] _)) .v0)
  have hlS := liftM5Comp1_tlPrfMk_size_le (mkSendLegRecvC S F.K_on F.K_ro opk)
    (.pair (.fst (.v1 : Expr pqAtomicOps [authRecvQAtomicTy, mkSendShadowStTy, authQueryAtomicTy] _)) .v0)
  refine ⟨?_, ?_, ?_⟩
  · unfold mkSendArm_recv
    simp only [Comp.cost]
    refine (Nat.add_le_add_right (Nat.add_le_add (le_refl _) (syncMkSendShadowRespC_bounds _ _ _).1) 1).trans ?_
    simp only [Expr.cost, Expr.v0, Expr.v1, Expr.v2] at hlC ⊢
    rw [hR] at hlC; omega
  · unfold mkSendArm_recv
    simp only [Comp.queries]
    have hSyQ : (syncMkSendShadowRespC F.K_cap
        (.v0 : Expr pqAtomicOps [embedTy (.prod authRespTy mkSendStTy), authRecvQAtomicTy,
          mkSendShadowStTy, authQueryAtomicTy] _)
        (.snd .v2)).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight = 0 :=
      (syncMkSendShadowRespC_bounds F.K_cap _ _).2.1
    exact (Nat.add_le_add (hlQ.trans hP) (le_of_eq hSyQ)).trans (by omega)
  · unfold mkSendArm_recv
    simp only [Comp.size]
    refine (Nat.add_le_add_right (Nat.add_le_add (le_refl _) (syncMkSendShadowRespC_bounds _ _ _).2.2) 1).trans ?_
    simp only [Expr.size, Expr.v0, Expr.v1, Expr.v2] at hlS ⊢; omega

theorem mkSendArm_ro_bounds (S : Setup) (F : AuthKindFuels) :
    (mkSendArm_roQuery S F).cost ≤ 4420 * bits F.K_cap + 1600 ∧
    (mkSendArm_roRootQuery S F).cost ≤ 4420 * bits F.K_cap + 1600 ∧
    (mkSendArm_roQuery S F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight = 0 ∧
    (mkSendArm_roRootQuery S F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight = 0 ∧
    (mkSendArm_roQuery S F).size ≤ 2500 + 2 * bits (avlHeightCap F.K_cap) ∧
    (mkSendArm_roRootQuery S F).size ≤ 2500 + 2 * bits (avlHeightCap F.K_cap) := by
  have h1C := roM5ShadowArmC_cost_le aiPrfMk true F.K_cap
    (Γ := [PB 192, mkSendShadowStTy, authQueryAtomicTy]) (.pair (mkAtomMstE (.fst .v1)) (.snd .v1)) .v0
  have h2C := roRootM5ShadowArmC_cost_le aiPrfMk true F.K_cap
    (Γ := [.prod (PB 32) (PB 32), mkSendShadowStTy, authQueryAtomicTy]) (.pair (mkAtomMstE (.fst .v1)) (.snd .v1)) .v0
  have h1Q := roM5ShadowArmC_queries_zero aiPrfMk true authChalIfacePrimQueryWeight F.K_cap
    (Γ := [PB 192, mkSendShadowStTy, authQueryAtomicTy]) (.pair (mkAtomMstE (.fst .v1)) (.snd .v1)) .v0
  have h2Q := roRootM5ShadowArmC_queries_zero aiPrfMk true authChalIfacePrimQueryWeight F.K_cap
    (Γ := [.prod (PB 32) (PB 32), mkSendShadowStTy, authQueryAtomicTy]) (.pair (mkAtomMstE (.fst .v1)) (.snd .v1)) .v0
  have h1S := roM5ShadowArmC_size_le aiPrfMk true F.K_cap
    (Γ := [PB 192, mkSendShadowStTy, authQueryAtomicTy]) (.pair (mkAtomMstE (.fst .v1)) (.snd .v1)) .v0
  have h2S := roRootM5ShadowArmC_size_le aiPrfMk true F.K_cap
    (Γ := [.prod (PB 32) (PB 32), mkSendShadowStTy, authQueryAtomicTy]) (.pair (mkAtomMstE (.fst .v1)) (.snd .v1)) .v0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold mkSendArm_roQuery
    simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2, mkAtomMstE, cost_pqPrfMk_eq] at h1C ⊢; omega
  · unfold mkSendArm_roRootQuery
    simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2, mkAtomMstE, cost_pqPrfMk_eq] at h2C ⊢; omega
  · unfold mkSendArm_roQuery
    simp only [Comp.queries, Nat.add_zero]
    exact h1Q
  · unfold mkSendArm_roRootQuery
    simp only [Comp.queries, Nat.add_zero]
    exact h2Q
  · unfold mkSendArm_roQuery
    simp only [Comp.size, Expr.size, Expr.v0, Expr.v1, Expr.v2, mkAtomMstE, size_pqPrfMk_eq] at h1S ⊢; omega
  · unfold mkSendArm_roRootQuery
    simp only [Comp.size, Expr.size, Expr.v0, Expr.v1, Expr.v2, mkAtomMstE, size_pqPrfMk_eq] at h2S ⊢; omega

theorem mkSendKindFinishC_bounds (S : Setup) (F : AuthKindFuels) :
    (mkSendKindFinishC S F).cost ≤
      300 + min F.K_on S.N_dh * 630 + min F.K_on S.N_dh ^ 2 * 1632 +
        F.K_on * 150 + F.K_on ^ 2 * 14267 ∧
    (mkSendKindFinishC S F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      min F.K_on S.N_dh * 5 ∧
    (mkSendKindFinishC S F).size ≤
      6600 + 80 * bits F.K_on + 100 * bits (min F.K_on S.N_dh) := by
  have hC := finalizeAuthM5ClosedKC_cost_le true S F.K_on
  have hR := finalizeAuthM5ClosedKC_r64_eq true S F.K_on
  have hP := finalizeAuthM5ClosedKC_prim_le true S F.K_on
  have hS := finalizeAuthM5ClosedKC_size_le true S F.K_on
  have hlC := liftM5PrimChal1_tlPrfMk_cost_le (finalizeAuthM5ClosedKC true S F.K_on)
    (Γ := [mkSendShadowStTy, .bool]) (.pair (mkAtomMstE (.fst .v0)) (.pair .v1 (.fst (.fst .v0))))
  have hlQ := liftM5PrimChal1_tlPrfMk_queries_le (finalizeAuthM5ClosedKC true S F.K_on)
    (Γ := [mkSendShadowStTy, .bool]) (.pair (mkAtomMstE (.fst .v0)) (.pair .v1 (.fst (.fst .v0))))
  have hlS := liftM5PrimChal1_tlPrfMk_size_le (finalizeAuthM5ClosedKC true S F.K_on)
    (Γ := [mkSendShadowStTy, .bool]) (.pair (mkAtomMstE (.fst .v0)) (.pair .v1 (.fst (.fst .v0))))
  refine ⟨?_, ?_, ?_⟩
  · unfold mkSendKindFinishC
    simp only [Expr.cost, Expr.v0, Expr.v1, mkAtomMstE] at hlC ⊢
    rw [hR] at hlC; omega
  · unfold mkSendKindFinishC
    exact hlQ.trans hP
  · unfold mkSendKindFinishC
    simp only [Expr.size, Expr.v0, Expr.v1, mkAtomMstE] at hlS ⊢; omega

private theorem mkSendKindHandleC_allBounds (S : Setup) (F : AuthKindFuels) :
    (∀ s q, authQueryKind q = 0 →
      (mkSendKindHandleC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
        162100 + 15000 * F.K_on + 32768 * min F.K_on S.N_dh + 825 * F.K_ro + 8500 * bits F.K_cap) ∧
    (∀ s q, authQueryKind q = 1 →
      (mkSendKindHandleC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
        4420 * bits F.K_cap + 1650) ∧
    (mkSendKindHandleC S F).cost ≤
      162100 + 15000 * F.K_on + 32768 * min F.K_on S.N_dh + 825 * F.K_ro + 8500 * bits F.K_cap ∧
    (mkSendKindHandleC S F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      min F.K_on S.N_dh * 26 + 18 ∧
    (mkSendKindHandleC S F).size ≤
      275000 + 540 * bits F.K_on + 440 * bits (min F.K_on S.N_dh) + 120 * bits F.K_ro +
        20 * bits (avlHeightCap F.K_cap) := by
  rcases mkSendBaseArmC_bounds S (fun mst u => m5InitPrin1KeyB true F.K_on mst u)
    (m5InitPrin1KeyB_cost_le true F.K_on _ _) (by rw [m5InitPrin1KeyB_r64_eq])
    (m5InitPrin1KeyB_prim_le true F.K_on _ _) (m5InitPrin1KeyB_size_le true F.K_on _ _).1
    (m5InitPrin1KeyB_size_le true F.K_on _ _).2 with ⟨h1C, h1Q, h1S⟩
  rcases mkSendBaseArmC_bounds S (fun mst u => m5CorruptB true F.K_on mst u)
    (m5CorruptB_cost_le true F.K_on _ _) (by rw [m5CorruptB_r64_eq])
    (Q := 0) (by change Comp.queries primW primWS _ ≤ 0; rw [m5CorruptB_prim_eq]) (m5CorruptB_size_le true F.K_on _ _).1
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
  rcases mkSendArm_send_bounds S F true with ⟨hS1C, hS1Q, hS1S⟩
  rcases mkSendArm_send_bounds S F false with ⟨hS0C, hS0Q, hS0S⟩
  rcases mkSendArm_recv_bounds S F true with ⟨hR1C, hR1Q, hR1S⟩
  rcases mkSendArm_recv_bounds S F false with ⟨hR0C, hR0Q, hR0S⟩
  rcases mkSendArm_ro_bounds S F with ⟨hRoC, hRtC, hRoQ, hRtQ, hRoS, hRtS⟩
  have hRevC : (Comp.ret (I := pqPrfMkIface)
      (.pair aNoneAtomicE (.v1 : Expr pqAtomicOps [.unit, mkSendShadowStTy, authQueryAtomicTy] _) :
        Expr pqAtomicOps [.unit, mkSendShadowStTy, authQueryAtomicTy]
          (.prod (authCodec S).R mkSendShadowStTy))).cost ≤ 30 := by
    have hA := aNoneAtomicE_cost_le (Γ := [.unit, mkSendShadowStTy, authQueryAtomicTy])
    change (aNoneAtomicE (Γ := [.unit, mkSendShadowStTy, authQueryAtomicTy])).cost + 1 + 1 + 1 ≤ 30
    omega
  have hRevS : (Comp.ret (I := pqPrfMkIface)
      (.pair aNoneAtomicE (.v1 : Expr pqAtomicOps [.unit, mkSendShadowStTy, authQueryAtomicTy] _) :
        Expr pqAtomicOps [.unit, mkSendShadowStTy, authQueryAtomicTy]
          (.prod (authCodec S).R mkSendShadowStTy))).size ≤ 30 := by
    have hA := aNoneAtomicE_size_le (Γ := [.unit, mkSendShadowStTy, authQueryAtomicTy])
    change (aNoneAtomicE (Γ := [.unit, mkSendShadowStTy, authQueryAtomicTy])).size + 1 + 1 + 1 ≤ 30
    omega
  have hMd : min F.K_on S.N_dh ≤ F.K_on := Nat.min_le_left _ _
  let B0 := 162000 + 15000 * F.K_on + 32768 * min F.K_on S.N_dh + 825 * F.K_ro + 8500 * bits F.K_cap
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s q hk
    unfold mkSendKindHandleC
    refine (dispatchAuthQ_v1_costAt_kind0_le (S := S) (B₀ := B0)
      _ _ _ _ _ _ _ _ _ _ _ _ s q .nil hk
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
      (by exact hRevC.trans (by omega)) (by omega)).trans (by omega)
  · intro s q hk
    unfold mkSendKindHandleC
    refine (dispatchAuthQ_v1_costAt_kind1_le (S := S) (B₁ := 4420 * bits F.K_cap + 1600)
      _ _ _ _ _ _ _ _ _ _ _ _ s q .nil hk hRoC hRtC).trans (by omega)
  · have hD := dispatchAuthQ_cost_le (B := B0)
      (qE := (.var (.succ .zero) : Expr pqAtomicOps [mkSendShadowStTy, authQueryAtomicTy] _))
      (armInitPrin := mkSendBaseArmC S (fun mst u => m5InitPrin1KeyB true F.K_on mst u))
      (armCorrupt := mkSendBaseArmC S (fun mst u => m5CorruptB true F.K_on mst u))
      (armGenSpk := mkSendBaseArmC S (fun mst x => m5GenSpkB true F.K_on mst x))
      (armGenOpk := mkSendBaseArmC S (fun mst x => m5GenOpkB true F.K_on mst x))
      (armSendOpk := mkSendArm_send S F true) (armSendNoOpk := mkSendArm_send S F false)
      (armRecvOpk := mkSendArm_recv S F true) (armRecvNoOpk := mkSendArm_recv S F false)
      (armRo := mkSendArm_roQuery S F) (armRoRoot := mkSendArm_roRootQuery S F)
      (armRevealDh := .ret (.pair aNoneAtomicE .v1))
      (armRegister := mkSendBaseArmC S (fun mst sk => m5RegisterB true mst sk))
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by exact hRevC.trans (by omega)) (by omega)
    simp only [Expr.cost] at hD
    unfold mkSendKindHandleC
    exact hD.trans (by omega)
  · have hD := dispatchAuthQ_queries_le
      (qE := (.var (.succ .zero) : Expr pqAtomicOps [mkSendShadowStTy, authQueryAtomicTy] _))
      (armInitPrin := mkSendBaseArmC S (fun mst u => m5InitPrin1KeyB true F.K_on mst u))
      (armCorrupt := mkSendBaseArmC S (fun mst u => m5CorruptB true F.K_on mst u))
      (armGenSpk := mkSendBaseArmC S (fun mst x => m5GenSpkB true F.K_on mst x))
      (armGenOpk := mkSendBaseArmC S (fun mst x => m5GenOpkB true F.K_on mst x))
      (armSendOpk := mkSendArm_send S F true) (armSendNoOpk := mkSendArm_send S F false)
      (armRecvOpk := mkSendArm_recv S F true) (armRecvNoOpk := mkSendArm_recv S F false)
      (armRo := mkSendArm_roQuery S F) (armRoRoot := mkSendArm_roRootQuery S F)
      (armRevealDh := .ret (.pair aNoneAtomicE .v1))
      (armRegister := mkSendBaseArmC S (fun mst sk => m5RegisterB true mst sk))
      authChalIfacePrimQueryWeight samplerZeroQueryWeight
      (Q := min F.K_on S.N_dh * 26 + 18)
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by simp [Comp.queries]) (by omega)
    exact hD
  · have hD := dispatchAuthQ_size_le
      (qE := (.var (.succ .zero) : Expr pqAtomicOps [mkSendShadowStTy, authQueryAtomicTy] _))
      (armInitPrin := mkSendBaseArmC S (fun mst u => m5InitPrin1KeyB true F.K_on mst u))
      (armCorrupt := mkSendBaseArmC S (fun mst u => m5CorruptB true F.K_on mst u))
      (armGenSpk := mkSendBaseArmC S (fun mst x => m5GenSpkB true F.K_on mst x))
      (armGenOpk := mkSendBaseArmC S (fun mst x => m5GenOpkB true F.K_on mst x))
      (armSendOpk := mkSendArm_send S F true) (armSendNoOpk := mkSendArm_send S F false)
      (armRecvOpk := mkSendArm_recv S F true) (armRecvNoOpk := mkSendArm_recv S F false)
      (armRo := mkSendArm_roQuery S F) (armRoRoot := mkSendArm_roRootQuery S F)
      (armRevealDh := .ret (.pair aNoneAtomicE .v1))
      (armRegister := mkSendBaseArmC S (fun mst sk => m5RegisterB true mst sk))
    simp only [Expr.size] at hD
    exact hD.trans (by omega)

theorem prfMkSend1KeyKindProg_totalCost_le_stepCostBudget (S : Setup) (b : QueryBudget) :
    (prfMkSend1KeyKindProg S b).totalCost b.q_total ≤ stepCostBudget S b := by
  dsimp only [prfMkSend1KeyKindProg, CostedReduction.totalCost]
  set F := AuthKindFuels.ofBudget S b
  have hInit := (mkSendKindInitC_bounds S b).1
  have hLog := bits_min_send_le_log_sess S b
  have hHandle := (mkSendKindHandleC_allBounds S F).2.2.1
  have hFin := (mkSendKindFinishC_bounds S F).1
  have hKon : F.K_on ≤ b.q_total := AuthKindFuels.K_on_le_q_total S b
  have hKro : F.K_ro ≤ b.q_total := AuthKindFuels.K_ro_le_q_total S b
  have hKdh : min F.K_on S.N_dh ≤ min b.q_total S.N_dh := by omega
  have hCap : bits F.K_cap ≤ b.q_total + 3 := ofBudget_bits_K_cap_le S b
  have hCodec : (authCodec S).codecCost = 32 := rfl
  rw [hCodec, Nat.max_eq_right (by omega)]
  have hStep : (mkSendKindHandleC S F).cost + 32 ≤
      187700 + 24325 * b.q_total + 32768 * min b.q_total S.N_dh := by omega
  have hMul : b.q_total * ((mkSendKindHandleC S F).cost + 32) ≤
      187700 * b.q_total + 24325 * b.q_total ^ 2 +
        32768 * (b.q_total * min b.q_total S.N_dh) := by
    calc b.q_total * ((mkSendKindHandleC S F).cost + 32)
      _ ≤ b.q_total * (187700 + 24325 * b.q_total + 32768 * min b.q_total S.N_dh) :=
        Nat.mul_le_mul_left b.q_total hStep
      _ = 187700 * b.q_total + 24325 * b.q_total ^ 2 +
            32768 * (b.q_total * min b.q_total S.N_dh) := by ring
  have hKdhSq : (min F.K_on S.N_dh) ^ 2 ≤ (min b.q_total S.N_dh) ^ 2 := Nat.pow_le_pow_left hKdh 2
  have hKonSq : F.K_on ^ 2 ≤ b.q_total ^ 2 := Nat.pow_le_pow_left hKon 2
  refine le_trans ?_ (stepCostBudget_ge_lead S b)
  omega

theorem prfMkSend1KeyKindProg_q_prim (S : Setup) (b : QueryBudget) :
    (prfMkSend1KeyKindProg S b).totalQueries authChalIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤
      primQueryBudget S b := by
  dsimp only [prfMkSend1KeyKindProg, CostedReduction.totalQueries]
  set F := AuthKindFuels.ofBudget S b
  have hInit := (mkSendKindInitC_bounds S b).2.1
  have hH := (mkSendKindHandleC_allBounds S F).2.2.2.1
  have hFin := (mkSendKindFinishC_bounds S F).2.1
  have hMin : min F.K_on S.N_dh ≤ S.N_dh := Nat.min_le_right _ _
  have hMul : b.q_total * (mkSendKindHandleC S F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      b.q_total * (S.N_dh * 26 + 18) :=
    Nat.mul_le_mul_left b.q_total (by omega)
  unfold primQueryBudget
  nlinarith

theorem prfMkSend1KeyKindProg_size_le (S : Setup) (b : QueryBudget) :
    (prfMkSend1KeyKindProg S b).size ≤
      reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) := by
  dsimp only [prfMkSend1KeyKindProg, CostedReduction.size]
  rcases ofBudget_size_bits_m5 S b with ⟨hkon, hkro, hsend, hmdh, havl⟩
  set F := AuthKindFuels.ofBudget S b
  have hInit := (mkSendKindInitC_bounds S b).2.2
  have hH := (mkSendKindHandleC_allBounds S F).2.2.2.2
  have hFin := (mkSendKindFinishC_bounds S F).2.2
  unfold reductionSizeBudget
  omega

theorem prfMkSend1KeyKindProg_blocks (S : Setup) (b : QueryBudget) (ℓ : ℕ) :
    GRedBlockBounded S b ℓ (prfMkSend1KeyKindProg S b) :=
  gredBlockBounded_atomic_of_totalCost_le
    ((rfl : pqPrfMkIface.smp = _root_.ReductionDsl.pqAtomicSamplers) ▸
      pqAtomicSamplers_sizeHonest)
    (one_le_pqAuthChalIface_qCost one_le_msgKeyPrfOracle_qCost)
    one_le_pqAtomicSamplers_sCost S b ℓ (prfMkSend1KeyKindProg S b)
    (prfMkSend1KeyKindProg_totalCost_le_stepCostBudget S b)
    (prfMkSend1KeyKindProg_size_le S b)
    (_root_.Computational.Proofs.SignalPqxdh.PqFixFacts.pqIoF_auth_msgKeyPrf S)
    (_root_.Computational.Proofs.SignalPqxdh.PqFixFacts.pqAtomicSamplers_fixHonest S b)
    (prfMkSend1KeyKindProg_fix S b)

theorem prfMkSend1KeyKindProg_costByKind (S : Setup) (b : QueryBudget) :
    (prfMkSend1KeyKindProg S b).CostBoundedByKind authQueryKind (authKindCounts b)
      (stepCostBudgetSplit S b (b.q_ro + b.q_roRoot)) := by
  refine costBoundedByKind_fin2_of_armCosts (prfMkSend1KeyKindProg S b) authQueryKind (authKindCounts b)
    (mkSendKindHandleC_allBounds S (AuthKindFuels.ofBudget S b)).1
    (mkSendKindHandleC_allBounds S (AuthKindFuels.ofBudget S b)).2.1 ?_
  dsimp only [prfMkSend1KeyKindProg]
  set F := AuthKindFuels.ofBudget S b
  have hInit := (mkSendKindInitC_bounds S b).1
  have hLog := bits_min_send_le_log_sess S b
  have hFin := (mkSendKindFinishC_bounds S F).1
  have hKon : F.K_on = F.M_on := AuthKindFuels.K_on_eq_M_on S b
  have hKdh : min F.K_on S.N_dh = F.M_dh := AuthKindFuels.min_K_on_N_dh S b
  have hKro : F.K_ro ≤ F.M_off + F.M_on := AuthKindFuels.K_ro_le_sum S b
  have hAvl : F.M_off * (4420 * bits F.K_cap + 1750) +
      F.M_on * (8500 * bits F.K_cap + 2100) ≤
      2 ^ 13 * (F.M_off + F.M_on) * (bits F.K_cap + 4) + 924 * F.M_on ^ 2 + 308 * F.M_on :=
    avl_split_budget_le F.M_on F.M_off
  have hQ0 : authKindCounts b 0 = F.M_on := rfl
  have hQ1 : authKindCounts b 1 = F.M_off := rfl
  have hCodec : (authCodec S).codecCost = 32 := rfl
  rw [hQ0, hQ1, hCodec, Nat.max_eq_right (by omega), Nat.max_eq_right (by omega)]
  rw [hKdh, hKon] at hFin ⊢
  have hOn : F.M_on * (162100 + 15000 * F.M_on + 32768 * F.M_dh + 825 * F.K_ro +
        8500 * bits F.K_cap + 32) ≤
      F.M_on * (160032 + 15825 * F.M_on + 32768 * F.M_dh + 825 * F.M_off +
        (8500 * bits F.K_cap + 2100)) :=
    Nat.mul_le_mul_left F.M_on (by omega)
  have hOff : F.M_off * (4420 * bits F.K_cap + 1650 + 32) ≤
      F.M_off * (4420 * bits F.K_cap + 1750) :=
    Nat.mul_le_mul_left F.M_off (by omega)
  refine le_trans ?_ (_root_.SignalPqxdh.Security.le_stepCostBudgetSplit_of_lead_le
    _root_.SignalPqxdh.Security.stepCostLead_floor_le _ _ _)
  change (mkSendKindInitC S b).cost + _ + _ + (mkSendKindFinishC S F).cost ≤
    498016 * (F.M_on + 1) * (F.M_on + 1) +
      2 ^ 15 * (F.M_on + 1) * (F.M_dh + F.M_sess) +
      2 ^ 10 * (F.M_on + F.M_off + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) +
      2 ^ 13 * (F.M_off + F.M_on) * (bits F.K_cap + 4) +
      2 ^ 13 * F.M_off * F.M_on +
      2 ^ 11 * F.M_dh ^ 2 + 2 ^ 8 * F.M_dh * F.M_sess
  nlinarith

end MkSendBounds

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendCost
