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
import Computational.Proofs.WordRAM.Compile.Auto.AstMetric
meta import Computational.Proofs.WordRAM.Compile.Auto.AstTactic
meta import Lean

/-!
# Syntactic Cost, Query, Size, Block, and Per-Kind Bounds for `ckSend` and `mkSend`

Proves all `Auth1KeyCostedReductionBounds` obligations (`totalCost`, `q_prim`, `size`,
`GRedBlockBounded`, and `CostBoundedByKind` against `stepCostBudgetSplit`) for
`prfCkSend1KeyKindProg` and `prfMkSend1KeyKindProg`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendCost

open Computational.Proofs.WordRAM.Compile.Auto.AstMetric (AstCostSpec astCompM astExprM astCompW astExprW sqWeightSpec)

private meta def isNatLikeType (ty : Lean.Expr) : Bool :=
  let h := ty.cleanupAnnotations.getAppFn
  h.isConstOf ``Nat || h.isConstOf ``Int || h.isConstOf ``Fin

private meta partial def isArithProp (ty : Lean.Expr) : Bool :=
  let ty := ty.cleanupAnnotations
  let h := ty.getAppFn
  if h.isConstOf ``Eq || h.isConstOf ``Ne || h.isConstOf ``LE.le ||
     h.isConstOf ``LT.lt || h.isConstOf ``GE.ge || h.isConstOf ``GT.gt then
    let args := ty.getAppArgs
    args.size >= 1 && isNatLikeType args[0]!
  else if h.isConstOf ``Not then
    let args := ty.getAppArgs
    args.size == 1 && isArithProp args[0]!
  else if h.isConstOf ``And || h.isConstOf ``Or then
    let args := ty.getAppArgs
    args.size == 2 && (isArithProp args[0]! || isArithProp args[1]!)
  else false

private meta def hasRamAccess (e : Lean.Expr) : Bool :=
  (e.find? fun t => match t with
    | .const n _ => let s := n.getString!; s == "mem" || s == "regs" || s == "update"
    | _ => false).isSome

private meta def fvarsOverlap (a b : Lean.FVarIdSet) : Bool :=
  a.any fun fv => b.contains fv

private meta def fvarsSubset (a b : Lean.FVarIdSet) : Bool :=
  a.all fun fv => b.contains fv

private meta def pmOmegaCore (g : Lean.MVarId) : Lean.MetaM Unit := do
  if (← Lean.Meta.withReducibleAndInstances do
      let saved ← Lean.saveState
      try g.assumption; return true
      catch _ => Lean.restoreState saved; return false) then
    return
  if (← Lean.Meta.withReducible do
      let saved ← Lean.saveState
      try g.refl; return true
      catch _ => Lean.restoreState saved; return false) then
    return
  let isFalseGoal := (← Lean.instantiateMVars (← g.getType)).cleanupAnnotations.isConstOf ``False
  let g ← if isFalseGoal then pure g else do
    let some g' ← g.falseOrByContra | return
    pure g'
  g.withContext do
    let type ← g.getType
    let lctx ← Lean.getLCtx
    let tryFacts (facts : List Lean.Expr) : Lean.MetaM Bool := do
      let saved ← Lean.saveState
      try
        let g' ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar type
        Lean.Elab.Tactic.Omega.omega facts g'.mvarId! {}
        let prf ← Lean.instantiateMVars g'
        g.assign prf
        return true
      catch _ =>
        Lean.restoreState saved
        return false
    let mut negFVar? : Option Lean.FVarId := none
    if !isFalseGoal then
      for decl in lctx do
        if decl.isImplementationDetail then continue
        negFVar? := some decl.fvarId
    let mut cands : Array (Lean.Expr × Lean.FVarIdSet × Bool × Bool) := #[]
    for decl in lctx do
      if decl.isImplementationDetail then continue
      if some decl.fvarId == negFVar? then continue
      let ty ← Lean.instantiateMVars decl.type
      if !isArithProp ty then continue
      if !(← Lean.Meta.isProp ty) then continue
      let fvs := (Lean.collectFVars {} ty).fvarSet
      let isAnd := ty.cleanupAnnotations.getAppFn.isConstOf ``And
      let isRam := hasRamAccess ty
      cands := cands.push (decl.toExpr, fvs, !isAnd, !isRam)
    if let some negFVar := negFVar? then
      let negExpr := Lean.mkFVar negFVar
      let negTy ← Lean.instantiateMVars (← Lean.Meta.inferType negExpr)
      if (← tryFacts [negExpr]) then return
      let goalRam := hasRamAccess negTy
      let seed0 := (Lean.collectFVars {} negTy).fvarSet
      let mut t1s : Array Lean.Expr := #[negExpr]
      let mut t1a : Array Lean.Expr := #[negExpr]
      let mut t1b : Array Lean.Expr := #[negExpr]
      let mut fvs1 := seed0
      for (e, fvs, nonAnd, nonRam) in cands do
        if (nonRam || goalRam) && fvarsOverlap fvs seed0 then
          t1b := t1b.push e
          if nonAnd then
            t1a := t1a.push e
            if fvarsSubset fvs seed0 then t1s := t1s.push e
          fvs1 := fvs.foldl (init := fvs1) fun acc fv => acc.insert fv
      if t1s.size > 1 && t1s.size < t1a.size && (← tryFacts t1s.toList) then return
      if t1a.size > 1 && (← tryFacts t1a.toList) then return
      if t1b.size > t1a.size && (← tryFacts t1b.toList) then return
      let mut t2 : Array Lean.Expr := #[negExpr]
      for (e, fvs, _, nonRam) in cands do
        if (nonRam || goalRam) && fvarsOverlap fvs fvs1 then
          t2 := t2.push e
      if t2.size > t1b.size && (← tryFacts t2.toList) then return
      let mut t3 : Array Lean.Expr := #[negExpr]
      for (e, _, _, nonRam) in cands do
        if nonRam then t3 := t3.push e
      if t3.size > t2.size && (← tryFacts t3.toList) then return
      let mut t4 : Array Lean.Expr := #[negExpr]
      for (e, _, _, _) in cands do
        t4 := t4.push e
      if (← tryFacts t4.toList) then return
    else
      let mut t3 : Array Lean.Expr := #[]
      for (e, _, _, nonRam) in cands do
        if nonRam then t3 := t3.push e
      if t3.size > 0 && (← tryFacts t3.toList) then return
      let mut t4 : Array Lean.Expr := #[]
      for (e, _, _, _) in cands do
        t4 := t4.push e
      if t4.size > 0 && (← tryFacts t4.toList) then return
    let allHyps := (← Lean.getLocalHyps).toList
    let g' ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar type
    Lean.Elab.Tactic.Omega.omega allHyps g'.mvarId! {}
    let prf ← Lean.instantiateMVars g'
    g.assign prf

local syntax (name := pmOmegaTac) "pm_omega" : tactic

@[local tactic pmOmegaTac]
private meta def elabPmOmega : Lean.Elab.Tactic.Tactic
  | `(tactic| pm_omega) => Lean.Elab.Tactic.liftMetaFinishingTactic pmOmegaCore
  | _ => Lean.Elab.throwUnsupportedSyntax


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
  pm_omega

theorem ofBudget_size_bits_m5 (S : Setup) (b : QueryBudget) :
    let F := AuthKindFuels.ofBudget S b
    let B := bits (stepCostBudget S b)
    bits F.K_on ≤ B ∧ bits F.K_ro ≤ B ∧
      bits (min b.q_total S.N_send_tot) ≤ B ∧
      bits (min F.K_on S.N_dh) ≤ B ∧
      bits (avlHeightCap F.K_cap) ≤ B := by
  dsimp only
  have hq : bits b.q_total ≤ bits (stepCostBudget S b) :=
    bits_le_bits_stepCostBudget S b (by pm_omega)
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
    exact bits_le_bits_stepCostBudget S b (by unfold avlHeightCap; pm_omega)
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
    le_trans (Nat.min_le_right _ _) (by unfold _root_.SignalPqxdh.Setup.N_sess_tot; pm_omega)
  have h2 : bits (min b.q_total S.N_send_tot) ≤ bits S.N_sess_tot := bits_mono h1
  unfold bits at h2 ⊢
  pm_omega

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

private def sizeSpec {ι : Type} {T : OracleSpec ι} (I : ReductionDsl.Iface pqSig T) :
    AstCostSpec pqSig pqxdhOps I where
  cVar := 1; cUnit := 1; cBool := 1; cNat := bits; cNone := 1; cNil := 1
  cOp := fun o => pqxdhOps.opSize o + 1
  cNot := 1; cFst := 1; cSnd := 1; cInl := 1; cInr := 1; cSome := 1; cLen := 1; cTconst := 1
  cMulK := bits; cDivK := bits; cModK := bits
  cAdd := 1; cSub := 1; cLt := 1; cEqN := 1; cAnd := 1; cPair := 1; cCons := 1
  cTake := 1; cTget := 1; cLetE := 1
  cAppendL := fun k => bits k + 1; cFindB := fun k => bits k + 1
  cAnyB := fun k => bits k + 1; cMapB := fun k => bits k + 1
  cIte := 1; cCaseOpt := 1; cCaseSum := 1; cTset := 1; cFoldrB := fun k => bits k + 1
  cRet := 1; cBind := 1; cCIte := 1; cCCaseOpt := 1; cCCaseSum := 1
  cSample := fun _ => 1; cQuery := fun _ => 1
  cIter := fun k => bits k + 1; cFindM := fun k => bits k + 1
  cAnyM := fun k => bits k + 1; cMapM := fun k => bits k + 1
  cConsumeFirstM := fun k => bits k + 1; cFoldM := fun k => bits k + 1

private theorem expr_size_eq_astM {ι : Type} {T : OracleSpec ι} (I : ReductionDsl.Iface pqSig T)
    {Γ : List PT} {t : PT} (e : Expr pqxdhOps Γ t) :
    e.size = astExprM (sizeSpec I) e := by
  induction e <;> simp only [Expr.size, astExprM, *] <;> dsimp only [sizeSpec] <;> pm_omega

private theorem comp_size_eq_astM {ι : Type} {T : OracleSpec ι} {I : ReductionDsl.Iface pqSig T}
    {Γ : List PT} {t : PT} (c : Comp pqxdhOps I Γ t) :
    c.size = astCompM (sizeSpec I) c := by
  induction c <;> simp only [Comp.size, astCompM, ← expr_size_eq_astM I, *] <;>
    dsimp only [sizeSpec] <;> pm_omega

private def litSpec {ι : Type} {T : OracleSpec ι} (I : ReductionDsl.Iface pqSig T) :
    AstCostSpec pqSig pqxdhOps I where
  cVar := 0; cUnit := 0; cBool := 0; cNat := fun _ => 0; cNone := 0; cNil := 0
  cOp := pqOpLitSize
  cNot := 0; cFst := 0; cSnd := 0; cInl := 0; cInr := 0; cSome := 0; cLen := 0; cTconst := 0
  cMulK := fun _ => 0; cDivK := fun _ => 0; cModK := fun _ => 0
  cAdd := 0; cSub := 0; cLt := 0; cEqN := 0; cAnd := 0; cPair := 0; cCons := 0
  cTake := 0; cTget := 0; cLetE := 0
  cAppendL := fun _ => 0; cFindB := fun _ => 0; cAnyB := fun _ => 0; cMapB := fun _ => 0
  cIte := 0; cCaseOpt := 0; cCaseSum := 0; cTset := 0; cFoldrB := fun _ => 0
  cRet := 0; cBind := 0; cCIte := 0; cCCaseOpt := 0; cCCaseSum := 0
  cSample := fun _ => 0; cQuery := fun _ => 0
  cIter := fun _ => 0; cFindM := fun _ => 0; cAnyM := fun _ => 0; cMapM := fun _ => 0
  cConsumeFirstM := fun _ => 0; cFoldM := fun _ => 0

private theorem expr_lit_eq_astM {ι : Type} {T : OracleSpec ι} (I : ReductionDsl.Iface pqSig T)
    {Γ : List PT} {t : PT} (e : Expr pqxdhOps Γ t) :
    exprLitSize e = astExprM (litSpec I) e := by
  induction e <;> simp only [exprLitSize, astExprM, *] <;> dsimp only [litSpec] at * <;> pm_omega

private theorem comp_lit_le_astM {ι : Type} {T : OracleSpec ι} {I : ReductionDsl.Iface pqSig T}
    {Γ : List PT} {t : PT} (c : Comp pqxdhOps I Γ t) :
    compLitSize c ≤ astCompM (litSpec I) c := by
  induction c <;> simp only [compLitSize, astCompM, ← expr_lit_eq_astM I, *] <;>
    dsimp only [litSpec] at * <;> pm_omega

private def costSpec {ι : Type} {T : OracleSpec ι} (I : ReductionDsl.Iface pqSig T) :
    AstCostSpec pqSig pqxdhOps I where
  cVar := 1; cUnit := 1; cBool := 1; cNat := bits; cNone := 1; cNil := 1
  cOp := pqxdhOps.cost
  cNot := 1; cFst := 1; cSnd := 1; cInl := 1; cInr := 1; cSome := 1; cLen := 1; cTconst := 1
  cMulK := bits; cDivK := bits; cModK := bits
  cAdd := 1; cSub := 1; cLt := 1; cEqN := 1; cAnd := 1; cPair := 1; cCons := 1
  cTake := 1; cTget := 64; cLetE := 1
  cAppendL := fun k => k + 1; cFindB := fun k => k + 1
  cAnyB := fun k => k + 1; cMapB := fun k => k + 1
  cIte := 1; cCaseOpt := 1; cCaseSum := 1; cTset := 128; cFoldrB := fun k => k + 1
  cRet := 1; cBind := 1; cCIte := 1; cCCaseOpt := 1; cCCaseSum := 1
  cSample := I.smp.sCost; cQuery := I.qCost
  cIter := fun k => k + 1; cFindM := fun k => k + 1
  cAnyM := fun k => k + 1; cMapM := fun k => k + 1
  cConsumeFirstM := fun k => k + 1; cFoldM := fun k => k + 1

private theorem expr_cost_eq_astW {ι : Type} {T : OracleSpec ι} (I : ReductionDsl.Iface pqSig T)
    {Γ : List PT} {t : PT} (e : Expr pqxdhOps Γ t) :
    e.cost = astExprW (costSpec I) e := by
  induction e <;>
    simp only [Expr.cost, astExprW, *] <;>
    dsimp only [costSpec] <;>
    (try rw [Nat.mul_add, Nat.mul_one]) <;> pm_omega

private theorem comp_cost_eq_astW {ι : Type} {T : OracleSpec ι} {I : ReductionDsl.Iface pqSig T}
    {Γ : List PT} {t : PT} (c : Comp pqxdhOps I Γ t) :
    c.cost = astCompW (costSpec I) c := by
  induction c <;>
    simp only [Comp.cost, astCompW, ← expr_cost_eq_astW I, *] <;>
    dsimp only [costSpec] <;>
    (try rw [Nat.mul_add, Nat.mul_one]) <;> pm_omega

private theorem expr_sqWeight_zero {ι : Type} {T : OracleSpec ι} (I : ReductionDsl.Iface pqSig T)
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    {Γ : List PT} {t : PT} (e : Expr pqxdhOps Γ t) :
    astExprW (sqWeightSpec I ws w) e = 0 := by
  induction e <;> simp only [astExprW, *] <;> dsimp only [sqWeightSpec] <;> pm_omega

private theorem comp_queries_eq_astW {ι : Type} {T : OracleSpec ι} {I : ReductionDsl.Iface pqSig T}
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    {Γ : List PT} {t : PT} (c : Comp pqxdhOps I Γ t) :
    c.queries w ws = astCompW (sqWeightSpec I ws w) c := by
  induction c <;>
    simp only [Comp.queries, astCompW, expr_sqWeight_zero, *] <;>
    dsimp only [sqWeightSpec] <;> simp only [Nat.zero_add, Nat.add_zero]

private theorem astW_cost_liftPrimComp {C : _root_.SignalPqxdh.LegacyCosted.ChallengerOracle}
    {Γ : List PT} {t : PT} (c : Comp pqxdhOps pqPrimIface Γ t) :
    astCompW (costSpec (pqChalIface C)) (liftPrimComp (C := C) c) =
      astCompW (costSpec pqPrimIface) c := by
  rw [← comp_cost_eq_astW, ← comp_cost_eq_astW, cost_liftPrimComp]

private theorem astM_size_liftPrimComp {C : _root_.SignalPqxdh.LegacyCosted.ChallengerOracle}
    {Γ : List PT} {t : PT} (c : Comp pqxdhOps pqPrimIface Γ t) :
    astCompM (sizeSpec (pqChalIface C)) (liftPrimComp (C := C) c) =
      astCompM (sizeSpec pqPrimIface) c := by
  rw [← comp_size_eq_astM, ← comp_size_eq_astM, liftPrimComp_size]

private theorem astM_lit_liftPrimComp {C : _root_.SignalPqxdh.LegacyCosted.ChallengerOracle}
    {Γ : List PT} {t : PT} (c : Comp pqxdhOps pqPrimIface Γ t) :
    astCompM (litSpec (pqChalIface C)) (liftPrimComp (C := C) c) =
      astCompM (litSpec pqPrimIface) c := by
  have he : ∀ {Δ u} (e : Expr pqxdhOps Δ u),
      astExprM (litSpec (pqChalIface C)) e = astExprM (litSpec pqPrimIface) e := fun e =>
    (expr_lit_eq_astM (pqChalIface C) e).symm.trans (expr_lit_eq_astM pqPrimIface e)
  induction c with
  | ret a | sample _ a | query _ a => exact congrArg (0 + ·) (he a)
  | bind _ _ ih1 ih2 => simp only [liftPrimComp, astCompM, ih1, ih2]; rfl
  | ite e _ _ ih1 ih2 | caseOpt e _ _ ih1 ih2 | caseSum e _ _ ih1 ih2 =>
    simp only [liftPrimComp, astCompM, ih1, ih2]; rw [he e]; rfl
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
    simp only [liftPrimComp, astCompM, ih]; rw [he e]; rfl
  | consumeFirstM _ e1 _ e2 ih | foldM _ e1 e2 _ ih =>
    simp only [liftPrimComp, astCompM, ih]; rw [he e1, he e2]; rfl

private theorem astW_q_liftPrimComp_r64 {C : _root_.SignalPqxdh.LegacyCosted.ChallengerOracle}
    {Γ : List PT} {t : PT} (c : Comp pqxdhOps pqPrimIface Γ t) :
    astCompW (sqWeightSpec (pqChalIface C) (sampR64W (I := pqChalIface C) rfl) (fun _ => 0))
      (liftPrimComp (C := C) c) =
    astCompW (sqWeightSpec pqPrimIface (sampR64W (I := pqPrimIface) rfl) (fun _ => 0)) c := by
  rw [← comp_queries_eq_astW, ← comp_queries_eq_astW]
  exact liftPrimComp_queries (C := C) _ _ c

private theorem astW_q_liftPrimComp_chalPrim {C : _root_.SignalPqxdh.LegacyCosted.ChallengerOracle}
    {Γ : List PT} {t : PT} (c : Comp pqxdhOps pqPrimIface Γ t) :
    astCompW (sqWeightSpec (pqChalIface C) (fun _ => 0) chalIfacePrimQueryWeight)
      (liftPrimComp (C := C) c) =
    astCompW (sqWeightSpec pqPrimIface primWS primW) c := by
  erw [← comp_queries_eq_astW, ← comp_queries_eq_astW]
  exact liftPrimComp_queries (C := C) _ _ c

private theorem pqxdhOps_opSize_inl (o : _root_.SignalPqxdh.LegacyCosted.BOp) :
    pqxdhOps.opSize (@Sum.inl _root_.SignalPqxdh.LegacyCosted.BOp _root_.SignalPqxdh.LegacyCosted.UOp o) = 0 := rfl

theorem firstMsgADE_size_le {Γ : List PT}
    (ikA ikB eph : Expr pqxdhOps Γ (B 32)) (pq : Expr pqxdhOps Γ (B authMaxWireLen)) :
    (firstMsgADE ikA ikB eph pq).size ≤ ikA.size + ikB.size + eph.size + 3 * pq.size + 120 ∧
    exprLitSize (firstMsgADE ikA ikB eph pq) ≤
      exprLitSize ikA + exprLitSize ikB + exprLitSize eph + 3 * exprLitSize pq + 20 := by
  constructor
  · rw [expr_size_eq_astM pqPrimIface, expr_size_eq_astM pqPrimIface ikA,
      expr_size_eq_astM pqPrimIface ikB, expr_size_eq_astM pqPrimIface eph,
      expr_size_eq_astM pqPrimIface pq]
    auto_ast
  · rw [expr_lit_eq_astM pqPrimIface, expr_lit_eq_astM pqPrimIface ikA,
      expr_lit_eq_astM pqPrimIface ikB, expr_lit_eq_astM pqPrimIface eph,
      expr_lit_eq_astM pqPrimIface pq]
    auto_ast

/-! ## Section 1: `prfCkSend1KeyKindProg` Cost, Query, Size, Block, and Per-Kind Bounds -/

section CkSendBounds

theorem sampleCkSendKC_cost_le {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (idx : Var Γ₁ .nat) (sc : Var Γ₂ .nat) (chalP : Var Γ₃ (.prod (B 32) (B 32)))
    (p : Var Γ₄ preparedM5SendTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (sampleCkSendKC idx sc chalP p (Δ := Δ)).cost ≤ 600 := by
  simp only [sampleCkSendKC, pmsIsIdeal, pmsCk1_0, natLt, natEq, bindV,
    cost_samplePrim, cost_queryPrim, PSamp.cost, _root_.SignalPqxdh.LegacyCosted.Ty.wd,
    PNat.val_ofNat, v, Comp.cost, Expr.cost]
  pm_omega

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
  rw [comp_cost_eq_astW]; auto_ast

private theorem finishPreparedSendCkKC_r64_eq {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (ckPair : Var Γ₂ (.prod (B 32) (B 32)))
    (mst : Var Γ₃ authM5StateTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (finishPreparedSendCkKC p ckPair mst (Δ := Δ)).queries (fun _ => 0) (sampR64W rfl) = 0 := by
  rw [comp_queries_eq_astW]; exact Nat.eq_zero_of_le_zero (by auto_ast)

private theorem finishPreparedSendCkKC_prim_le {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (ckPair : Var Γ₂ (.prod (B 32) (B 32)))
    (mst : Var Γ₃ authM5StateTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (finishPreparedSendCkKC p ckPair mst (Δ := Δ)).queries primW primWS ≤ 3 := by
  rw [comp_queries_eq_astW]; auto_ast

private theorem finishPreparedSendCkKC_size_le {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (ckPair : Var Γ₂ (.prod (B 32) (B 32)))
    (mst : Var Γ₃ authM5StateTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (finishPreparedSendCkKC p ckPair mst (Δ := Δ)).size ≤ 1700 ∧
    compLitSize (finishPreparedSendCkKC p ckPair mst (Δ := Δ)) ≤ 50 := by
  constructor
  · rw [comp_size_eq_astM]; auto_ast
  · exact (comp_lit_le_astM _).trans (by auto_ast)

private theorem ckSendLegSendC_bounds (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    (ckSendLegSendC S K_on K_ro opk).cost ≤
      105000 + K_on * 3600 + min K_on S.N_dh * 1900 + K_ro * 550 ∧
    (ckSendLegSendC S K_on K_ro opk).queries (fun _ => 0) (sampR64W rfl) = 0 ∧
    (ckSendLegSendC S K_on K_ro opk).queries primW primWS ≤ min K_on S.N_dh * 20 + 18 ∧
    (ckSendLegSendC S K_on K_ro opk).size ≤
      3400 + 8 * bits K_on + 12 * bits (min K_on S.N_dh) + 2 * bits K_ro ∧
    compLitSize (ckSendLegSendC S K_on K_ro opk) ≤ 180 := by
  have _hm : K_on.min S.N_dh = min K_on S.N_dh := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [comp_cost_eq_astW]
    have _hP : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
        (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ sendQTy),
        astCompW (costSpec pqPrimIface)
          (prepareAuthM5SendKC true S K_on K_ro opk (.bool false) (Δ := Δ) mst x) ≤
          35001 + K_on * 3600 + min K_on S.N_dh * 1900 + K_ro * 550 :=
      fun mst x => by
        rw [← comp_cost_eq_astW]
        exact (prepareAuthM5SendKC_cost_le true S K_on K_ro opk (.bool false) mst x).trans (by dsimp only [Expr.cost, bits_1]; pm_omega)
    have _hF : ∀ {Γ₁ Γ₂ Γ₃ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ]
        (p : Var Γ₁ preparedM5SendTy) (ckPair : Var Γ₂ (.prod (B 32) (B 32))) (mst : Var Γ₃ authM5StateTy),
        astCompW (costSpec pqPrimIface) (finishPreparedSendCkKC p ckPair mst (Δ := Δ)) ≤ 67000 :=
      fun p ck mst => by rw [← comp_cost_eq_astW]; exact finishPreparedSendCkKC_cost_le p ck mst
    have _hS : ∀ {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
        (idx : Var Γ₁ .nat) (sc : Var Γ₂ .nat) (chalP : Var Γ₃ (.prod (B 32) (B 32))) (p : Var Γ₄ preparedM5SendTy),
        astCompW (costSpec pqPrimIface) (sampleCkSendKC idx sc chalP p (Δ := Δ)) ≤ 600 :=
      fun idx sc chalP p => by rw [← comp_cost_eq_astW]; exact sampleCkSendKC_cost_le idx sc chalP p
    have _hOpk : ∀ {Δ : List PT} (e : Expr pqxdhOps Δ preKeyBundleTy),
        astExprW (costSpec pqPrimIface) (if opk then pkbOpkB? e else .none) ≤ 10 + astExprW (costSpec pqPrimIface) e := by
      intro Δ e; cases opk <;> (simp only [Bool.false_eq_true, ↓reduceIte]; auto_ast)
    auto_ast
  · rw [comp_queries_eq_astW]
    have _hP : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
        (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ sendQTy),
        astCompW (sqWeightSpec pqPrimIface (sampR64W rfl) (fun _ => 0))
          (prepareAuthM5SendKC true S K_on K_ro opk (.bool false) (Δ := Δ) mst x) ≤ 0 :=
      fun mst x => by rw [← comp_queries_eq_astW, prepareAuthM5SendKC_r64_eq]
    have _hF : ∀ {Γ₁ Γ₂ Γ₃ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ]
        (p : Var Γ₁ preparedM5SendTy) (ckPair : Var Γ₂ (.prod (B 32) (B 32))) (mst : Var Γ₃ authM5StateTy),
        astCompW (sqWeightSpec pqPrimIface (sampR64W rfl) (fun _ => 0))
          (finishPreparedSendCkKC p ckPair mst (Δ := Δ)) ≤ 0 :=
      fun p ck mst => by rw [← comp_queries_eq_astW, finishPreparedSendCkKC_r64_eq]
    have _hS : ∀ {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
        (idx : Var Γ₁ .nat) (sc : Var Γ₂ .nat) (chalP : Var Γ₃ (.prod (B 32) (B 32))) (p : Var Γ₄ preparedM5SendTy),
        astCompW (sqWeightSpec pqPrimIface (sampR64W rfl) (fun _ => 0))
          (sampleCkSendKC idx sc chalP p (Δ := Δ)) ≤ 0 :=
      fun idx sc chalP p => by rw [← comp_queries_eq_astW, sampleCkSendKC_r64_eq]
    have _hOpk : ∀ {Δ : List PT} (e : Expr pqxdhOps Δ preKeyBundleTy),
        astExprW (sqWeightSpec pqPrimIface (sampR64W rfl) (fun _ => 0)) (if opk then pkbOpkB? e else .none) ≤ 0 := by
      intro Δ e; cases opk <;> (simp only [Bool.false_eq_true, ↓reduceIte]; auto_ast)
    exact Nat.eq_zero_of_le_zero (by auto_ast)
  · rw [comp_queries_eq_astW]
    have _hP : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
        (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ sendQTy),
        astCompW (sqWeightSpec pqPrimIface primWS primW)
          (prepareAuthM5SendKC true S K_on K_ro opk (.bool false) (Δ := Δ) mst x) ≤
          min K_on S.N_dh * 20 + 13 :=
      fun mst x => by rw [← comp_queries_eq_astW]; exact prepareAuthM5SendKC_prim_le true S K_on K_ro opk (.bool false) mst x
    have _hF : ∀ {Γ₁ Γ₂ Γ₃ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ]
        (p : Var Γ₁ preparedM5SendTy) (ckPair : Var Γ₂ (.prod (B 32) (B 32))) (mst : Var Γ₃ authM5StateTy),
        astCompW (sqWeightSpec pqPrimIface primWS primW)
          (finishPreparedSendCkKC p ckPair mst (Δ := Δ)) ≤ 3 :=
      fun p ck mst => by rw [← comp_queries_eq_astW]; exact finishPreparedSendCkKC_prim_le p ck mst
    have _hS : ∀ {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
        (idx : Var Γ₁ .nat) (sc : Var Γ₂ .nat) (chalP : Var Γ₃ (.prod (B 32) (B 32))) (p : Var Γ₄ preparedM5SendTy),
        astCompW (sqWeightSpec pqPrimIface primWS primW)
          (sampleCkSendKC idx sc chalP p (Δ := Δ)) ≤ 2 :=
      fun idx sc chalP p => by rw [← comp_queries_eq_astW]; exact sampleCkSendKC_prim_le idx sc chalP p
    have _hOpk : ∀ {Δ : List PT} (e : Expr pqxdhOps Δ preKeyBundleTy),
        astExprW (sqWeightSpec pqPrimIface primWS primW) (if opk then pkbOpkB? e else .none) ≤ 0 := by
      intro Δ e; cases opk <;> (simp only [Bool.false_eq_true, ↓reduceIte]; auto_ast)
    auto_ast
  · rw [comp_size_eq_astM]
    have _hP : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
        (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ sendQTy),
        astCompM (sizeSpec pqPrimIface)
          (prepareAuthM5SendKC true S K_on K_ro opk (.bool false) (Δ := Δ) mst x) ≤
          1351 + 8 * bits K_on + 12 * bits (min K_on S.N_dh) + 2 * bits K_ro :=
      fun mst x => by
        rw [← comp_size_eq_astM]
        exact (prepareAuthM5SendKC_size_le true S K_on K_ro opk (.bool false) mst x).1.trans (by dsimp only [Expr.size, bits_1]; pm_omega)
    have _hF : ∀ {Γ₁ Γ₂ Γ₃ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ]
        (p : Var Γ₁ preparedM5SendTy) (ckPair : Var Γ₂ (.prod (B 32) (B 32))) (mst : Var Γ₃ authM5StateTy),
        astCompM (sizeSpec pqPrimIface) (finishPreparedSendCkKC p ckPair mst (Δ := Δ)) ≤ 1700 :=
      fun p ck mst => by rw [← comp_size_eq_astM]; exact (finishPreparedSendCkKC_size_le p ck mst).1
    have _hS : ∀ {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
        (idx : Var Γ₁ .nat) (sc : Var Γ₂ .nat) (chalP : Var Γ₃ (.prod (B 32) (B 32))) (p : Var Γ₄ preparedM5SendTy),
        astCompM (sizeSpec pqPrimIface) (sampleCkSendKC idx sc chalP p (Δ := Δ)) ≤ 120 :=
      fun idx sc chalP p => by rw [← comp_size_eq_astM]; exact (sampleCkSendKC_size_le idx sc chalP p).1
    have _hOpk : ∀ {Δ : List PT} (e : Expr pqxdhOps Δ preKeyBundleTy),
        astExprM (sizeSpec pqPrimIface) (if opk then pkbOpkB? e else .none) ≤ 10 + astExprM (sizeSpec pqPrimIface) e := by
      intro Δ e; cases opk <;> (simp only [Bool.false_eq_true, ↓reduceIte]; auto_ast)
    auto_ast
  · let Γ0 : List PT := [.prod ckSendStTy sendQTy]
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
    have hP := (prepareAuthM5SendKC_size_le true S K_on K_ro opk (.bool false) (Δ := Γbu) mstV xV).2
    have hS := (sampleCkSendKC_size_le (Δ := Γp) idxV scV chalV pV).2
    have hF := (finishPreparedSendCkKC_size_le (Δ := Γck) pV ckV mstV).2
    dsimp only [Γ0, Γs, Γx, Γsecb, Γidx, Γsc, Γchal, Γmst, Γsc', ΓsInc, Γbu, Γp?, Γp, Γck,
      xV, idxV, scV, chalV, mstV, pV, ckV, exprLitSize] at hP hS hF
    simp only [ckSendLegSendC, letV, bindV, caseOptV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      ckStSecb, ckStIdx, ckStCount, ckStChal, ckStMst, ckStMk, isSomeE, pkbOpkB?, aNone,
      v, Ext.wk, compLitSize, exprLitSize]
    generalize compLitSize (prepareAuthM5SendKC true S K_on K_ro opk (.bool false) (Δ := Γbu) mstV xV) = lp at hP ⊢
    generalize compLitSize (sampleCkSendKC (Δ := Γp) idxV scV chalV pV) = ls at hS ⊢
    generalize compLitSize (finishPreparedSendCkKC (Δ := Γck) pV ckV mstV) = lf at hF ⊢
    cases opk <;> (simp only [Bool.false_eq_true, ↓reduceIte, exprLitSize]; clear * - hP hS hF; omega)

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
    pm_omega
  · simp [ckSendLegRecvC, letV, bindV, caseOptV, queries_letC, Comp.queries,
      prepareAuthM5RecvKC_r64_eq, evalRecvScheduleG3_7KC_r64_eq, finishAuthM5RecvKC_r64_eq]
  · have hP := prepareAuthM5RecvKC_prim_le true S K_on opk (Δ := Γx) mstV xV
    have hS := evalRecvScheduleG3_7KC_prim_le K_on K_ro (Δ := Γdec) decV pV
    have hF := finishAuthM5RecvKC_prim_le true S K_on (Δ := Γtag) tagV (v srV)
    dsimp only [Γ0, Γmst, Γx, Γp?, Γp, Γdec, Γsr, Γtag, mstV, xV, pV, decV, srV, tagV] at hP hS hF
    simp only [ckSendLegRecvC, letV, bindV, caseOptV, queries_letC, Comp.queries]
    pm_omega
  · have hP := (prepareAuthM5RecvKC_size_le true S K_on opk (Δ := Γx) mstV xV).1
    have hS := (evalRecvScheduleG3_7KC_size_le K_on K_ro (Δ := Γdec) decV pV).1
    have hF := (finishAuthM5RecvKC_size_le true S K_on (Δ := Γtag) tagV (v srV)).1
    dsimp only [Γ0, Γmst, Γx, Γp?, Γp, Γdec, Γsr, Γtag, mstV, xV, pV, decV, srV, tagV] at hP hS hF
    simp only [ckSendLegRecvC, letV, bindV, caseOptV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      m5Upd, m5Irc, m5Mkc, pmrHstDec, pmrTag, aNone, v, Ext.wk, Comp.size, Expr.size] at hF ⊢
    pm_omega
  · have hP := (prepareAuthM5RecvKC_size_le true S K_on opk (Δ := Γx) mstV xV).2
    have hS := (evalRecvScheduleG3_7KC_size_le K_on K_ro (Δ := Γdec) decV pV).2
    have hF := (finishAuthM5RecvKC_size_le true S K_on (Δ := Γtag) tagV (v srV)).2
    dsimp only [Γ0, Γmst, Γx, Γp?, Γp, Γdec, Γsr, Γtag, mstV, xV, pV, decV, srV, tagV] at hP hS hF
    simp only [ckSendLegRecvC, letV, bindV, caseOptV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      m5Upd, m5Irc, m5Mkc, pmrHstDec, pmrTag, aNone, v, Ext.wk, compLitSize, exprLitSize] at hF ⊢
    pm_omega

private theorem liftM5Comp1_tlAuthPrim_cost_le {a r : PT}
    (c : Comp pqxdhOps pqPrimIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) :
    2 * (@Comp.cost _ _ _ _ pqAuthPrimIface Γ (embedTy r) (liftM5Comp1 tlAuthPrim c e)) ≤
      2 * e.cost + 4 + 3 * c.cost + 78 * c.queries (fun _ => 0) (sampR64W rfl) :=
  liftM5Comp1_cost_two_mul_le tlAuthPrim c e

private theorem liftM5Comp1_tlAuthPrim_queries_le {a r : PT}
    (c : Comp pqxdhOps pqPrimIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) :
    (@Comp.queries _ _ _ _ pqAuthPrimIface authPrimIfacePrimQueryWeight samplerZeroQueryWeight
      Γ (embedTy r) (liftM5Comp1 tlAuthPrim c e)) ≤
      c.queries primW primWS :=
  liftM5Comp1_queries_le tlAuthPrim primW primWS authPrimIfacePrimQueryWeight tlAuthPrim_primW c e

private theorem liftM5Comp1_tlAuthPrim_size_le {a r : PT}
    (c : Comp pqxdhOps pqPrimIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) :
    (@Comp.size _ _ _ _ pqAuthPrimIface Γ (embedTy r) (liftM5Comp1 tlAuthPrim c e)) ≤
      e.size + 2 + 10 * c.size + compLitSize c :=
  liftM5Comp1_size_le tlAuthPrim tlAuthPrim_sizeLe c e

theorem ckSendKindInitC_bounds (S : Setup) (b : QueryBudget) :
    (ckSendKindInitC S b).cost ≤ 800 + 2 * bits (min b.q_total S.N_send_tot) ∧
    (ckSendKindInitC S b).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight = 0 ∧
    (ckSendKindInitC S b).size ≤ 2000 + 20 * bits (min b.q_total S.N_send_tot) := by
  have hc : (ckSendInitDslK S b.q_total).cost ≤ 80 + bits (min b.q_total S.N_send_tot) := by
    rw [comp_cost_eq_astW]; auto_ast
  have hr64 : (ckSendInitDslK S b.q_total).queries (fun _ => 0) (sampR64W rfl) = 0 := by
    rw [comp_queries_eq_astW]; exact Nat.eq_zero_of_le_zero (by auto_ast)
  have hq : (ckSendInitDslK S b.q_total).queries primW primWS = 0 := by
    rw [comp_queries_eq_astW]; exact Nat.eq_zero_of_le_zero (by auto_ast)
  have hs : (ckSendInitDslK S b.q_total).size ≤ 140 + 2 * bits (min b.q_total S.N_send_tot) := by
    rw [comp_size_eq_astM]; auto_ast
  have hl : compLitSize (ckSendInitDslK S b.q_total) = 0 :=
    Nat.eq_zero_of_le_zero ((comp_lit_le_astM _).trans (by auto_ast))
  have hmC := mapComp_cost_two_mul_le tlAuthPrim (ckSendInitDslK S b.q_total)
  have hmQ := mapComp_queries_le tlAuthPrim primW primWS authPrimIfacePrimQueryWeight
    tlAuthPrim_primW (ckSendInitDslK S b.q_total)
  have hmS := mapComp_size_le tlAuthPrim tlAuthPrim_sizeLe (ckSendInitDslK S b.q_total)
  have heC := emptyRoBothAvlE_cost_le (Γ := [embedTy (.prod .unit ckSendStTy), .prod (PB 32) (PB 32)])
  have heS := emptyRoBothAvlE_size_le (Γ := [embedTy (.prod .unit ckSendStTy), .prod (PB 32) (PB 32)])
  refine ⟨?_, ?_, ?_⟩
  · unfold ckSendKindInitC
    dsimp only [Comp.cost, Expr.cost, Expr.v0]
    rw [hr64] at hmC; pm_omega
  · unfold ckSendKindInitC
    dsimp only [Comp.queries]
    rw [Nat.add_zero]; rw [hq] at hmQ; exact Nat.eq_zero_of_le_zero hmQ
  · unfold ckSendKindInitC
    dsimp only [Comp.size, Expr.size, Expr.v0]
    pm_omega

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
  have hmEC : mE.cost = 7 := rfl
  have hmES : mE.size = 7 := rfl
  have hSndC : (Expr.snd (.v0 : Expr pqAtomicOps Γ' _)).cost = 2 := rfl
  have hSndS : (Expr.snd (.v0 : Expr pqAtomicOps Γ' _)).size = 2 := rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold syncCkSendShadowRespC
    rw [hmEC] at hRC hRtC; rw [hSndC] at hSC
    dsimp only [mE, Expr.v0, Expr.v1] at hSC hRC hRtC ⊢
    dsimp only [Comp.cost, Expr.cost]; pm_omega
  · unfold syncCkSendShadowRespC
    dsimp only [mE] at hSQ
    dsimp only [Comp.queries]
    rw [Nat.zero_add, Nat.add_zero]; exact hSQ
  · unfold syncCkSendShadowRespC
    rw [hmES] at hRS hRtS; rw [hSndS] at hSS
    dsimp only [mE, Expr.v0, Expr.v1] at hSS hRS hRtS ⊢
    dsimp only [Comp.size, Expr.size]; pm_omega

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
    dsimp only [body, letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.cost, Expr.cost]; pm_omega
  have hBodyR : body.queries (fun _ => 0) (sampR64W rfl) ≤ R := by
    dsimp only [body, letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.queries]; rw [Nat.zero_add, Nat.zero_add]; exact hR
  have hBodyQ : body.queries primW primWS ≤ Q := by
    dsimp only [body, letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.queries]; rw [Nat.zero_add, Nat.zero_add]; exact hQ
  have hBodyS : body.size ≤ Sz + 8 := by
    dsimp only [body, letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.size, Expr.size]; pm_omega
  have hBodyL : compLitSize body ≤ Lt := by
    dsimp only [body, letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, compLitSize, exprLitSize]; rw [Nat.zero_add, Nat.zero_add]; exact hLt
  let argE : Expr pqAtomicOps [embedTy arg, ckSendShadowStTy, authQueryAtomicTy] _ :=
    .pair (ckAtomMstE (.fst .v1)) .v0
  have hArgC : argE.cost = 8 := rfl
  have hArgS : argE.size = 8 := rfl
  have hbC := liftM5Comp1_tlAuthPrim_cost_le body argE
  have hbQ := liftM5Comp1_tlAuthPrim_queries_le body argE
  have hbS := liftM5Comp1_tlAuthPrim_size_le body argE
  rw [hArgC] at hbC; rw [hArgS] at hbS
  refine ⟨?_, ?_, ?_⟩
  · unfold ckSendBaseArmC
    dsimp only [body, argE, Expr.v0, Expr.v1, Expr.v2] at hbC hBodyC hBodyR ⊢
    dsimp only [Comp.cost, Expr.cost, ckAtomSetMstE]
    pm_omega
  · unfold ckSendBaseArmC
    dsimp only [body, argE] at hbQ
    dsimp only [Comp.queries]
    rw [Nat.add_zero]; exact hbQ.trans hBodyQ
  · unfold ckSendBaseArmC
    dsimp only [body, argE, Expr.v0, Expr.v1, Expr.v2] at hbS hBodyS hBodyL ⊢
    dsimp only [Comp.size, Expr.size, ckAtomSetMstE]
    pm_omega

private theorem ckSendArm_send_bounds (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (ckSendArm_send S F opk).cost ≤
      160000 + 5400 * F.K_on + 2850 * min F.K_on S.N_dh + 825 * F.K_ro + 8500 * bits F.K_cap ∧
    (ckSendArm_send S F opk).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      min F.K_on S.N_dh * 20 + 18 ∧
    (ckSendArm_send S F opk).size ≤
      39000 + 80 * bits F.K_on + 120 * bits (min F.K_on S.N_dh) + 20 * bits F.K_ro +
        4 * bits (avlHeightCap F.K_cap) := by
  rcases ckSendLegSendC_bounds S F.K_on F.K_ro opk with ⟨hC, hR, hP, hS, hL⟩
  let argE : Expr pqAtomicOps [authSendQAtomicTy, ckSendShadowStTy, authQueryAtomicTy] _ :=
    .pair (.fst .v1) .v0
  have hArgC : argE.cost = 4 := rfl
  have hArgS : argE.size = 4 := rfl
  have hlC := liftM5Comp1_tlAuthPrim_cost_le (ckSendLegSendC S F.K_on F.K_ro opk) argE
  have hlQ := liftM5Comp1_tlAuthPrim_queries_le (ckSendLegSendC S F.K_on F.K_ro opk) argE
  have hlS := liftM5Comp1_tlAuthPrim_size_le (ckSendLegSendC S F.K_on F.K_ro opk) argE
  rw [hArgC, hR] at hlC; rw [hArgS] at hlS
  have hSy := syncCkSendShadowRespC_bounds F.K_cap
    (.v0 : Expr pqAtomicOps [embedTy (.prod authRespTy ckSendStTy), authSendQAtomicTy,
      ckSendShadowStTy, authQueryAtomicTy] _) (.snd .v2)
  have hV0C : (Expr.v0 : Expr pqAtomicOps [embedTy (.prod authRespTy ckSendStTy), authSendQAtomicTy,
      ckSendShadowStTy, authQueryAtomicTy] _).cost = 1 := rfl
  have hV2C : (Expr.snd (.v2 : Expr pqAtomicOps [embedTy (.prod authRespTy ckSendStTy), authSendQAtomicTy,
      ckSendShadowStTy, authQueryAtomicTy] _)).cost = 2 := rfl
  have hV0S : (Expr.v0 : Expr pqAtomicOps [embedTy (.prod authRespTy ckSendStTy), authSendQAtomicTy,
      ckSendShadowStTy, authQueryAtomicTy] _).size = 1 := rfl
  have hV2S : (Expr.snd (.v2 : Expr pqAtomicOps [embedTy (.prod authRespTy ckSendStTy), authSendQAtomicTy,
      ckSendShadowStTy, authQueryAtomicTy] _)).size = 2 := rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold ckSendArm_send
    dsimp only [Comp.cost]
    refine (Nat.add_le_add_right (Nat.add_le_add (le_refl _) (syncCkSendShadowRespC_bounds _ _ _).1) 1).trans ?_
    dsimp only [argE, Expr.cost, Expr.v0, Expr.v1, Expr.v2] at hlC ⊢
    pm_omega
  · unfold ckSendArm_send
    dsimp only [Comp.queries]
    exact (Nat.add_le_add (hlQ.trans hP) (le_of_eq hSy.2.1)).trans (by pm_omega)
  · unfold ckSendArm_send
    dsimp only [Comp.size]
    refine (Nat.add_le_add_right (Nat.add_le_add (le_refl _) (syncCkSendShadowRespC_bounds _ _ _).2.2) 1).trans ?_
    dsimp only [argE, Expr.size, Expr.v0, Expr.v1, Expr.v2] at hlS ⊢
    pm_omega

private theorem ckSendArm_recv_bounds (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (ckSendArm_recv S F opk).cost ≤
      133000 + 705 * F.K_on + 42300 * min F.K_on S.N_dh + 825 * F.K_ro + 8500 * bits F.K_cap ∧
    (ckSendArm_recv S F opk).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      min F.K_on S.N_dh * 26 + 16 ∧
    (ckSendArm_recv S F opk).size ≤
      56000 + 110 * bits F.K_on + 100 * bits (min F.K_on S.N_dh) + 20 * bits F.K_ro +
        4 * bits (avlHeightCap F.K_cap) := by
  rcases ckSendLegRecvC_bounds S F.K_on F.K_ro opk with ⟨hC, hR, hP, hS, hL⟩
  let argE : Expr pqAtomicOps [authRecvQAtomicTy, ckSendShadowStTy, authQueryAtomicTy] _ :=
    .pair (ckAtomMstE (.fst .v1)) .v0
  have hArgC : argE.cost = 8 := rfl
  have hArgS : argE.size = 8 := rfl
  have hlC := liftM5Comp1_tlAuthPrim_cost_le (ckSendLegRecvC S F.K_on F.K_ro opk) argE
  have hlQ := liftM5Comp1_tlAuthPrim_queries_le (ckSendLegRecvC S F.K_on F.K_ro opk) argE
  have hlS := liftM5Comp1_tlAuthPrim_size_le (ckSendLegRecvC S F.K_on F.K_ro opk) argE
  rw [hArgC, hR] at hlC; rw [hArgS] at hlS
  have hSyQ := syncM5ShadowRespC_queries_zero (I := pqAuthPrimIface)
    (Γ := [embedTy RSM5, authRecvQAtomicTy, ckSendShadowStTy, authQueryAtomicTy])
    authPrimIfacePrimQueryWeight samplerZeroQueryWeight F.K_cap .v0 (.snd .v2)
  refine ⟨?_, ?_, ?_⟩
  · unfold ckSendArm_recv
    dsimp only [Comp.cost]
    refine (Nat.add_le_add_right (Nat.add_le_add (le_refl _)
      (Nat.add_le_add_right (Nat.add_le_add (syncM5ShadowRespC_cost_le F.K_cap _ _) (le_refl _)) 1)) 1).trans ?_
    dsimp only [argE, Expr.cost, ckAtomRebuildShadowE, Expr.v0, Expr.v1, Expr.v2, Expr.v3] at hlC ⊢
    clear * - hC hlC; omega
  · unfold ckSendArm_recv
    dsimp only [argE] at hlQ
    dsimp only [Comp.queries]
    rw [hSyQ, Nat.add_zero, Nat.add_zero]; exact hlQ.trans hP
  · unfold ckSendArm_recv
    dsimp only [Comp.size]
    refine (Nat.add_le_add_right (Nat.add_le_add (le_refl _)
      (Nat.add_le_add_right (Nat.add_le_add (syncM5ShadowRespC_size_le F.K_cap _ _) (le_refl _)) 1)) 1).trans ?_
    dsimp only [argE, Expr.size, ckAtomRebuildShadowE, Expr.v0, Expr.v1, Expr.v2, Expr.v3] at hlS ⊢
    clear * - hS hL hlS; omega

theorem ckSendArm_ro_bounds (S : Setup) (F : AuthKindFuels) :
    (ckSendArm_roQuery S F).cost ≤ 4420 * bits F.K_cap + 1600 ∧
    (ckSendArm_roRootQuery S F).cost ≤ 4420 * bits F.K_cap + 1600 ∧
    (ckSendArm_roQuery S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight = 0 ∧
    (ckSendArm_roRootQuery S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight = 0 ∧
    (ckSendArm_roQuery S F).size ≤ 2500 + 2 * bits (avlHeightCap F.K_cap) ∧
    (ckSendArm_roRootQuery S F).size ≤ 2500 + 2 * bits (avlHeightCap F.K_cap) := by
  let stE1 : Expr pqAtomicOps [PB 192, ckSendShadowStTy, authQueryAtomicTy] _ :=
    .pair (ckAtomMstE (.fst .v1)) (.snd .v1)
  let stE2 : Expr pqAtomicOps [.prod (PB 32) (PB 32), ckSendShadowStTy, authQueryAtomicTy] _ :=
    .pair (ckAtomMstE (.fst .v1)) (.snd .v1)
  have h1C := roM5ShadowArmC_cost_le aiAuthPrim true F.K_cap stE1 .v0
  have h2C := roRootM5ShadowArmC_cost_le aiAuthPrim true F.K_cap stE2 .v0
  have h1Q := roM5ShadowArmC_queries_zero aiAuthPrim true authPrimIfacePrimQueryWeight F.K_cap stE1 .v0
  have h2Q := roRootM5ShadowArmC_queries_zero aiAuthPrim true authPrimIfacePrimQueryWeight F.K_cap stE2 .v0
  have h1S := roM5ShadowArmC_size_le aiAuthPrim true F.K_cap stE1 .v0
  have h2S := roRootM5ShadowArmC_size_le aiAuthPrim true F.K_cap stE2 .v0
  have hSt1C : stE1.cost = 9 := rfl; have hSt2C : stE2.cost = 9 := rfl
  have hSt1S : stE1.size = 9 := rfl; have hSt2S : stE2.size = 9 := rfl
  have hV01C : (Expr.v0 : Expr pqAtomicOps [PB 192, ckSendShadowStTy, authQueryAtomicTy] _).cost = 1 := rfl
  have hV02C : (Expr.v0 : Expr pqAtomicOps [.prod (PB 32) (PB 32), ckSendShadowStTy, authQueryAtomicTy] _).cost = 1 := rfl
  have hV01S : (Expr.v0 : Expr pqAtomicOps [PB 192, ckSendShadowStTy, authQueryAtomicTy] _).size = 1 := rfl
  have hV02S : (Expr.v0 : Expr pqAtomicOps [.prod (PB 32) (PB 32), ckSendShadowStTy, authQueryAtomicTy] _).size = 1 := rfl
  rw [hSt1C, hV01C] at h1C; rw [hSt2C, hV02C] at h2C
  rw [hSt1S, hV01S] at h1S; rw [hSt2S, hV02S] at h2S
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold ckSendArm_roQuery; dsimp only [stE1, Expr.v0, Expr.v1, Expr.v2] at h1C ⊢
    dsimp only [Comp.cost, Expr.cost, ckAtomRebuildShadowE]; pm_omega
  · unfold ckSendArm_roRootQuery; dsimp only [stE2, Expr.v0, Expr.v1, Expr.v2] at h2C ⊢
    dsimp only [Comp.cost, Expr.cost, ckAtomRebuildShadowE]; pm_omega
  · unfold ckSendArm_roQuery; dsimp only [stE1] at h1Q; dsimp only [Comp.queries]; rw [Nat.add_zero]; exact h1Q
  · unfold ckSendArm_roRootQuery; dsimp only [stE2] at h2Q; dsimp only [Comp.queries]; rw [Nat.add_zero]; exact h2Q
  · unfold ckSendArm_roQuery; dsimp only [stE1, Expr.v0, Expr.v1, Expr.v2] at h1S ⊢
    dsimp only [Comp.size, Expr.size, ckAtomRebuildShadowE]; pm_omega
  · unfold ckSendArm_roRootQuery; dsimp only [stE2, Expr.v0, Expr.v1, Expr.v2] at h2S ⊢
    dsimp only [Comp.size, Expr.size, ckAtomRebuildShadowE]; pm_omega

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
    rw [hR] at hlC; pm_omega
  · unfold ckSendKindFinishC; exact hlQ.trans hP
  · unfold ckSendKindFinishC
    simp only [Expr.size, Expr.v0, Expr.v1, ckAtomMstE] at hlS ⊢; pm_omega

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
    pm_omega
  have hRevS : (Comp.ret (I := pqAuthPrimIface)
      (.pair aNoneAtomicE (.v1 : Expr pqAtomicOps [.unit, ckSendShadowStTy, authQueryAtomicTy] _) :
        Expr pqAtomicOps [.unit, ckSendShadowStTy, authQueryAtomicTy]
          (.prod (authCodec S).R ckSendShadowStTy))).size ≤ 30 := by
    have hA := aNoneAtomicE_size_le (Γ := [.unit, ckSendShadowStTy, authQueryAtomicTy])
    change (aNoneAtomicE (Γ := [.unit, ckSendShadowStTy, authQueryAtomicTy])).size + 1 + 1 + 1 ≤ 30
    pm_omega
  have hMd : min F.K_on S.N_dh ≤ F.K_on := Nat.min_le_left _ _
  let B0 := 160000 + 15000 * F.K_on + 32768 * min F.K_on S.N_dh + 825 * F.K_ro + 8500 * bits F.K_cap
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s q hk
    unfold ckSendKindHandleC
    refine (dispatchAuthQ_v1_costAt_kind0_le (S := S) (B₀ := B0)
      _ _ _ _ _ _ _ _ _ _ _ _ s q .nil hk
      (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega)
      (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega)
      (by exact hRevC.trans (by pm_omega)) (by pm_omega)).trans (by pm_omega)
  · intro s q hk
    unfold ckSendKindHandleC
    refine (dispatchAuthQ_v1_costAt_kind1_le (S := S) (B₁ := 4420 * bits F.K_cap + 1600)
      _ _ _ _ _ _ _ _ _ _ _ _ s q .nil hk hRoC hRtC).trans (by pm_omega)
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
      (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega)
      (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega)
      (by pm_omega) (by pm_omega) (by exact hRevC.trans (by pm_omega)) (by pm_omega)
    simp only [Expr.cost] at hD
    unfold ckSendKindHandleC
    exact hD.trans (by pm_omega)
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
      (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega)
      (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega)
      (by pm_omega) (by pm_omega) (by simp [Comp.queries]) (by pm_omega)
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
    exact hD.trans (by pm_omega)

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
  have hKdh : min F.K_on S.N_dh ≤ min b.q_total S.N_dh := by pm_omega
  have hCap : bits F.K_cap ≤ b.q_total + 3 := ofBudget_bits_K_cap_le S b
  have hCodec : (authCodec S).codecCost = 32 := rfl
  rw [hCodec, Nat.max_eq_right (by pm_omega)]
  have hStep : (ckSendKindHandleC S F).cost + 32 ≤
      185700 + 24325 * b.q_total + 32768 * min b.q_total S.N_dh := by pm_omega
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
  pm_omega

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
    Nat.mul_le_mul_left b.q_total (by pm_omega)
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
  pm_omega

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
  rw [hQ0, hQ1, hCodec, Nat.max_eq_right (by pm_omega), Nat.max_eq_right (by pm_omega)]
  rw [hKdh, hKon] at hFin ⊢
  have hOn : F.M_on * (160100 + 15000 * F.M_on + 32768 * F.M_dh + 825 * F.K_ro +
        8500 * bits F.K_cap + 32) ≤
      F.M_on * (158032 + 15825 * F.M_on + 32768 * F.M_dh + 825 * F.M_off +
        (8500 * bits F.K_cap + 2100)) :=
    Nat.mul_le_mul_left F.M_on (by pm_omega)
  have hOff : F.M_off * (4420 * bits F.K_cap + 1650 + 32) ≤
      F.M_off * (4420 * bits F.K_cap + 1750) :=
    Nat.mul_le_mul_left F.M_off (by pm_omega)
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
    pm_omega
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
    pm_omega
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
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [comp_cost_eq_astW]
    have _hL := @astW_cost_liftPrimComp
    auto_ast
  · rw [comp_queries_eq_astW]
    have _hL := @astW_q_liftPrimComp_r64
    exact Nat.eq_zero_of_le_zero (by auto_ast)
  · erw [comp_queries_eq_astW]
    have _hL := @astW_q_liftPrimComp_chalPrim
    auto_ast
  · rw [comp_size_eq_astM]
    have _hL := @astM_size_liftPrimComp
    auto_ast
  · refine (comp_lit_le_astM _).trans ?_
    have _hL := @astM_lit_liftPrimComp
    auto_ast

theorem evalTypeAMkChalKC_bounds (K_on : ℕ) {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    (idx : Var Γ₁ .nat) (slots : Var Γ₂ slotOfSidTy) (mst : Var Γ₃ authM5StateTy)
    (sess : Var Γ₄ idealAuthSessionTy) (salt? : Var Γ₅ (.opt (B 32)))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] :
    (evalTypeAMkChalKC K_on idx slots mst sess salt? (Δ := Δ)).cost ≤ 1200 + K_on * 240 ∧
    (evalTypeAMkChalKC K_on idx slots mst sess salt? (Δ := Δ)).queries (fun _ => 0) (sampR64W rfl) = 0 ∧
    (evalTypeAMkChalKC K_on idx slots mst sess salt? (Δ := Δ)).queries chalIfacePrimQueryWeight (fun _ => 0) ≤ 1 ∧
    (evalTypeAMkChalKC K_on idx slots mst sess salt? (Δ := Δ)).size ≤ 650 + 2 * bits K_on ∧
    compLitSize (evalTypeAMkChalKC K_on idx slots mst sess salt? (Δ := Δ)) ≤ 200 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [comp_cost_eq_astW]
    have _hL := @astW_cost_liftPrimComp
    auto_ast
  · rw [comp_queries_eq_astW]
    have _hL := @astW_q_liftPrimComp_r64
    exact Nat.eq_zero_of_le_zero (by auto_ast)
  · change (evalTypeAMkChalKC K_on idx slots mst sess salt? (Δ := Δ)).queries mkPrimW (fun _ => 0) ≤ 1
    rw [comp_queries_eq_astW]
    have _hL := @astW_q_liftPrimComp_chalPrim
    auto_ast
  · rw [comp_size_eq_astM]
    have _hL := @astM_size_liftPrimComp
    auto_ast
  · refine (comp_lit_le_astM _).trans ?_
    have _hL := @astM_lit_liftPrimComp
    auto_ast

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
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [comp_cost_eq_astW]
    have _hL := @astW_cost_liftPrimComp
    have _hG : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
        (m : Var Γ₁ authM5StateTy) (pr : Var Γ₂ preparedM5RecvTy),
        astCompW (costSpec pqPrimIface) (evalRecvScheduleG3_7KC K_on K_ro (Δ := Δ) m pr) ≤
          52000 + K_on * 160 + K_ro * 550 :=
      fun m pr => by rw [← comp_cost_eq_astW]; exact evalRecvScheduleG3_7KC_cost_le K_on K_ro m pr
    have _hA : ∀ {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
        (i : Var Γ₁ .nat) (sl : Var Γ₂ slotOfSidTy) (m : Var Γ₃ authM5StateTy)
        (se : Var Γ₄ idealAuthSessionTy) (sa : Var Γ₅ (.opt (B 32))),
        astCompW (costSpec _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface)
          (evalTypeAMkChalKC K_on i sl m se sa (Δ := Δ)) ≤ 1200 + K_on * 240 :=
      fun i sl m se sa => by rw [← comp_cost_eq_astW]; exact (evalTypeAMkChalKC_bounds K_on i sl m se sa).1
    auto_ast
  · rw [comp_queries_eq_astW]
    have _hL := @astW_q_liftPrimComp_r64
    have _hG : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
        (m : Var Γ₁ authM5StateTy) (pr : Var Γ₂ preparedM5RecvTy),
        astCompW (sqWeightSpec pqPrimIface (sampR64W rfl) (fun _ => 0))
          (evalRecvScheduleG3_7KC K_on K_ro (Δ := Δ) m pr) ≤ 0 :=
      fun m pr => by rw [← comp_queries_eq_astW, evalRecvScheduleG3_7KC_r64_eq]
    have _hA : ∀ {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
        (i : Var Γ₁ .nat) (sl : Var Γ₂ slotOfSidTy) (m : Var Γ₃ authM5StateTy)
        (se : Var Γ₄ idealAuthSessionTy) (sa : Var Γ₅ (.opt (B 32))),
        astCompW (sqWeightSpec _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface (sampR64W rfl) (fun _ => 0))
          (evalTypeAMkChalKC K_on i sl m se sa (Δ := Δ)) ≤ 0 :=
      fun i sl m se sa => by rw [← comp_queries_eq_astW, (evalTypeAMkChalKC_bounds K_on i sl m se sa).2.1]
    exact Nat.eq_zero_of_le_zero (by auto_ast)
  · change (evalRecvScheduleMkChalKC K_on K_ro idx slots mst p (Δ := Δ)).queries mkPrimW (fun _ => 0) ≤ 5
    rw [comp_queries_eq_astW]
    have _hL := @astW_q_liftPrimComp_chalPrim
    have _hG : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
        (m : Var Γ₁ authM5StateTy) (pr : Var Γ₂ preparedM5RecvTy),
        astCompW (sqWeightSpec pqPrimIface primWS primW)
          (evalRecvScheduleG3_7KC K_on K_ro (Δ := Δ) m pr) ≤ 5 :=
      fun m pr => by rw [← comp_queries_eq_astW]; exact evalRecvScheduleG3_7KC_prim_le K_on K_ro m pr
    have _hA : ∀ {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
        (i : Var Γ₁ .nat) (sl : Var Γ₂ slotOfSidTy) (m : Var Γ₃ authM5StateTy)
        (se : Var Γ₄ idealAuthSessionTy) (sa : Var Γ₅ (.opt (B 32))),
        astCompW (sqWeightSpec _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface (fun _ => 0) mkPrimW)
          (evalTypeAMkChalKC K_on i sl m se sa (Δ := Δ)) ≤ 1 :=
      fun i sl m se sa => by rw [← comp_queries_eq_astW]; exact (evalTypeAMkChalKC_bounds K_on i sl m se sa).2.2.1
    auto_ast
  · rw [comp_size_eq_astM]
    have _hL := @astM_size_liftPrimComp
    have _hG : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
        (m : Var Γ₁ authM5StateTy) (pr : Var Γ₂ preparedM5RecvTy),
        astCompM (sizeSpec pqPrimIface) (evalRecvScheduleG3_7KC K_on K_ro (Δ := Δ) m pr) ≤
          1200 + bits K_on + 2 * bits K_ro :=
      fun m pr => by rw [← comp_size_eq_astM]; exact (evalRecvScheduleG3_7KC_size_le K_on K_ro m pr).1
    have _hA : ∀ {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
        (i : Var Γ₁ .nat) (sl : Var Γ₂ slotOfSidTy) (m : Var Γ₃ authM5StateTy)
        (se : Var Γ₄ idealAuthSessionTy) (sa : Var Γ₅ (.opt (B 32))),
        astCompM (sizeSpec _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface)
          (evalTypeAMkChalKC K_on i sl m se sa (Δ := Δ)) ≤ 650 + 2 * bits K_on :=
      fun i sl m se sa => by rw [← comp_size_eq_astM]; exact (evalTypeAMkChalKC_bounds K_on i sl m se sa).2.2.2.1
    auto_ast
  · refine (comp_lit_le_astM _).trans ?_
    have _hL := @astM_lit_liftPrimComp
    auto_ast

private theorem mkSendLegSendC_bounds (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    (mkSendLegSendC S K_on K_ro opk).cost ≤
      106000 + K_on * 3600 + min K_on S.N_dh * 1900 + K_ro * 550 ∧
    (mkSendLegSendC S K_on K_ro opk).queries (fun _ => 0) (sampR64W rfl) = 0 ∧
    (mkSendLegSendC S K_on K_ro opk).queries mkPrimW primWS ≤ min K_on S.N_dh * 20 + 18 ∧
    (mkSendLegSendC S K_on K_ro opk).size ≤
      3600 + 8 * bits K_on + 12 * bits (min K_on S.N_dh) + 2 * bits K_ro ∧
    compLitSize (mkSendLegSendC S K_on K_ro opk) ≤ 180 := by
  have _hm : K_on.min S.N_dh = min K_on S.N_dh := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [comp_cost_eq_astW]
    have _hL := @astW_cost_liftPrimComp
    have _hP : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
        (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ sendQTy),
        astCompW (costSpec pqPrimIface)
          (prepareAuthM5SendKC true S K_on K_ro opk (.bool false) (Δ := Δ) mst x) ≤
          35001 + K_on * 3600 + min K_on S.N_dh * 1900 + K_ro * 550 :=
      fun mst x => by
        rw [← comp_cost_eq_astW]
        exact (prepareAuthM5SendKC_cost_le true S K_on K_ro opk (.bool false) mst x).trans (by dsimp only [Expr.cost, bits_1]; pm_omega)
    have _hCk : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
        (isId : Var Γ₁ .bool) (ck0 : Var Γ₂ (B 32)),
        astCompW (costSpec pqPrimIface) (sampleCkG3_7KC isId ck0 (Δ := Δ)) ≤ 600 :=
      fun isId ck0 => by rw [← comp_cost_eq_astW]; exact (sampleCkG3_7KC_bounds isId ck0).1
    have _hF : ∀ {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
        (s : Var Γ₁ mkSendStTy) (p : Var Γ₂ preparedM5SendTy) (ms : Var Γ₃ (B 32)) (c1 : Var Γ₄ (B 32)),
        astCompW (costSpec _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface)
          (finishPreparedSendMkChalKC s p ms c1 (Δ := Δ)) ≤ 68000 :=
      fun s p ms c1 => by rw [← comp_cost_eq_astW]; exact (finishPreparedSendMkChalKC_bounds s p ms c1).1
    have _hOpk : ∀ {Δ : List PT} (e : Expr pqxdhOps Δ preKeyBundleTy),
        astExprW (costSpec _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface) (if opk then pkbOpkB? e else .none) ≤
          10 + astExprW (costSpec _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface) e := by
      intro Δ e; cases opk <;> (simp only [Bool.false_eq_true, ↓reduceIte]; auto_ast)
    auto_ast
  · rw [comp_queries_eq_astW]
    have _hL := @astW_q_liftPrimComp_r64
    have _hP : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
        (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ sendQTy),
        astCompW (sqWeightSpec pqPrimIface (sampR64W rfl) (fun _ => 0))
          (prepareAuthM5SendKC true S K_on K_ro opk (.bool false) (Δ := Δ) mst x) ≤ 0 :=
      fun mst x => by rw [← comp_queries_eq_astW, prepareAuthM5SendKC_r64_eq]
    have _hCk : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
        (isId : Var Γ₁ .bool) (ck0 : Var Γ₂ (B 32)),
        astCompW (sqWeightSpec pqPrimIface (sampR64W rfl) (fun _ => 0)) (sampleCkG3_7KC isId ck0 (Δ := Δ)) ≤ 0 :=
      fun isId ck0 => by rw [← comp_queries_eq_astW, (sampleCkG3_7KC_bounds isId ck0).2.1]
    have _hF : ∀ {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
        (s : Var Γ₁ mkSendStTy) (p : Var Γ₂ preparedM5SendTy) (ms : Var Γ₃ (B 32)) (c1 : Var Γ₄ (B 32)),
        astCompW (sqWeightSpec _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface (sampR64W rfl) (fun _ => 0))
          (finishPreparedSendMkChalKC s p ms c1 (Δ := Δ)) ≤ 0 :=
      fun s p ms c1 => by rw [← comp_queries_eq_astW, (finishPreparedSendMkChalKC_bounds s p ms c1).2.1]
    have _hOpk : ∀ {Δ : List PT} (e : Expr pqxdhOps Δ preKeyBundleTy),
        astExprW (sqWeightSpec _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface (sampR64W rfl) (fun _ => 0))
          (if opk then pkbOpkB? e else .none) ≤ 0 := by
      intro Δ e; cases opk <;> (simp only [Bool.false_eq_true, ↓reduceIte]; auto_ast)
    exact Nat.eq_zero_of_le_zero (by auto_ast)
  · erw [comp_queries_eq_astW]
    have _hL := @astW_q_liftPrimComp_chalPrim
    have _hP : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
        (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ sendQTy),
        astCompW (sqWeightSpec pqPrimIface primWS primW)
          (prepareAuthM5SendKC true S K_on K_ro opk (.bool false) (Δ := Δ) mst x) ≤
          min K_on S.N_dh * 20 + 13 :=
      fun mst x => by rw [← comp_queries_eq_astW]; exact prepareAuthM5SendKC_prim_le true S K_on K_ro opk (.bool false) mst x
    have _hCk : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
        (isId : Var Γ₁ .bool) (ck0 : Var Γ₂ (B 32)),
        astCompW (sqWeightSpec pqPrimIface primWS primW) (sampleCkG3_7KC isId ck0 (Δ := Δ)) ≤ 2 :=
      fun isId ck0 => by rw [← comp_queries_eq_astW]; exact (sampleCkG3_7KC_bounds isId ck0).2.2.1
    have _hF : ∀ {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
        (s : Var Γ₁ mkSendStTy) (p : Var Γ₂ preparedM5SendTy) (ms : Var Γ₃ (B 32)) (c1 : Var Γ₄ (B 32)),
        astCompW (sqWeightSpec _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface (fun _ => 0) mkPrimW)
          (finishPreparedSendMkChalKC s p ms c1 (Δ := Δ)) ≤ 3 :=
      fun s p ms c1 => by erw [← comp_queries_eq_astW]; exact (finishPreparedSendMkChalKC_bounds s p ms c1).2.2.1
    have _hOpk : ∀ {Δ : List PT} (e : Expr pqxdhOps Δ preKeyBundleTy),
        astExprW (sqWeightSpec _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface (fun _ => 0) mkPrimW)
          (if opk then pkbOpkB? e else .none) ≤ 0 := by
      intro Δ e; cases opk <;> (simp only [Bool.false_eq_true, ↓reduceIte]; auto_ast)
    auto_ast
  · rw [comp_size_eq_astM]
    have _hL := @astM_size_liftPrimComp
    have _hP : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
        (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ sendQTy),
        astCompM (sizeSpec pqPrimIface)
          (prepareAuthM5SendKC true S K_on K_ro opk (.bool false) (Δ := Δ) mst x) ≤
          1351 + 8 * bits K_on + 12 * bits (min K_on S.N_dh) + 2 * bits K_ro :=
      fun mst x => by
        rw [← comp_size_eq_astM]
        exact (prepareAuthM5SendKC_size_le true S K_on K_ro opk (.bool false) mst x).1.trans (by dsimp only [Expr.size, bits_1]; pm_omega)
    have _hCk : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
        (isId : Var Γ₁ .bool) (ck0 : Var Γ₂ (B 32)),
        astCompM (sizeSpec pqPrimIface) (sampleCkG3_7KC isId ck0 (Δ := Δ)) ≤ 60 :=
      fun isId ck0 => by rw [← comp_size_eq_astM]; exact (sampleCkG3_7KC_bounds isId ck0).2.2.2.1
    have _hF : ∀ {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
        (s : Var Γ₁ mkSendStTy) (p : Var Γ₂ preparedM5SendTy) (ms : Var Γ₃ (B 32)) (c1 : Var Γ₄ (B 32)),
        astCompM (sizeSpec _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface)
          (finishPreparedSendMkChalKC s p ms c1 (Δ := Δ)) ≤ 1900 :=
      fun s p ms c1 => by rw [← comp_size_eq_astM]; exact (finishPreparedSendMkChalKC_bounds s p ms c1).2.2.2.1
    have _hOpk : ∀ {Δ : List PT} (e : Expr pqxdhOps Δ preKeyBundleTy),
        astExprM (sizeSpec _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface) (if opk then pkbOpkB? e else .none) ≤
          10 + astExprM (sizeSpec _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface) e := by
      intro Δ e; cases opk <;> (simp only [Bool.false_eq_true, ↓reduceIte]; auto_ast)
    auto_ast
  · let Γ0 : List PT := [.prod mkSendStTy sendQTy]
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
    have hP := (prepareAuthM5SendKC_size_le true S K_on K_ro opk (.bool false) (Δ := Γbu) mstV xV).2
    have hCk := (sampleCkG3_7KC_bounds (Δ := Γck0) idV ck0V).2.2.2.2
    have hF := (finishPreparedSendMkChalKC_bounds (Δ := Γc1) sV pV msV c1V).2.2.2.2
    dsimp only [Γ0, Γs, Γx, Γsecb, Γidx, Γsc, Γslots, Γmst, Γsc', ΓsInc, Γbu, Γp?, Γp,
      Γid, Γck0, Γckp, Γms, Γc1, sV, xV, mstV, pV, idV, ck0V, msV, c1V, exprLitSize] at hP hCk hF
    simp only [mkSendLegSendC, letV, bindV, caseOptV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      liftPrimComp_litSize_mk, mkStSecb, mkStIdx, mkStCount, mkStSlots, mkStMst, mkStMk,
      pmsIsIdeal, pmsCk1_0, isSomeE, pkbOpkB?, aNone,
      v, Ext.wk, compLitSize, exprLitSize]
    generalize compLitSize (prepareAuthM5SendKC true S K_on K_ro opk (.bool false) (Δ := Γbu) mstV xV) = lp at hP ⊢
    generalize compLitSize (sampleCkG3_7KC (Δ := Γck0) idV ck0V) = lck at hCk ⊢
    generalize compLitSize (finishPreparedSendMkChalKC (Δ := Γc1) sV pV msV c1V) = lf at hF ⊢
    cases opk <;> (simp only [Bool.false_eq_true, ↓reduceIte, exprLitSize, Nat.add_zero, Nat.zero_add]; clear * - hP hCk hF; omega)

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
    dsimp only [mkSendLegRecvC, letV, bindV, caseOptV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      mkStSecb, mkStIdx, mkStCount, mkStSlots, mkStMst, mkStMk, pmrTag, aNone,
      v, Ext.wk, Comp.cost, Expr.cost] at hF ⊢
    rw [cost_liftPrimComp, cost_liftPrimComp]
    generalize (prepareAuthM5RecvKC true S K_on opk (Δ := Γmst) mstV xV).cost = cp at hP ⊢
    generalize (evalRecvScheduleMkChalKC K_on K_ro (Δ := Γp) idxV slotsV mstV pV).cost = cs at hS ⊢
    generalize (finishAuthM5RecvKC true S K_on (Δ := Γtag) tagV (v srV)).cost = cf at hF ⊢
    clear * - hP hS hF; omega
  · dsimp only [mkSendLegRecvC, letV, bindV, caseOptV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.queries]
    rw [liftPrimComp_queries_r64_mk, liftPrimComp_queries_r64_mk, prepareAuthM5RecvKC_r64_eq,
      (evalRecvScheduleMkChalKC_bounds K_on K_ro _ _ _ _).2.1, finishAuthM5RecvKC_r64_eq]; rfl
  · have hP := prepareAuthM5RecvKC_prim_le true S K_on opk (Δ := Γmst) mstV xV
    have hS : (evalRecvScheduleMkChalKC K_on K_ro (Δ := Γp) idxV slotsV mstV pV).queries mkPrimW primWS ≤ 5 :=
      (evalRecvScheduleMkChalKC_bounds K_on K_ro (Δ := Γp) idxV slotsV mstV pV).2.2.1
    have hF := finishAuthM5RecvKC_prim_le true S K_on (Δ := Γtag) tagV (v srV)
    dsimp only [Γ0, Γs, Γx, Γsecb, Γidx, Γsc, Γslots, Γmst, Γp?, Γp, Γsr, Γtag,
      xV, idxV, slotsV, mstV, pV, srV, tagV] at hP hS hF
    dsimp only [mkSendLegRecvC, letV, bindV, caseOptV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.queries]
    rw [liftPrimComp_queries_mkPrim_mk, liftPrimComp_queries_mkPrim_mk]
    generalize (prepareAuthM5RecvKC true S K_on opk (Δ := Γmst) mstV xV).queries primW primWS = qp at hP ⊢
    generalize (evalRecvScheduleMkChalKC K_on K_ro (Δ := Γp) idxV slotsV mstV pV).queries mkPrimW primWS = qs at hS ⊢
    generalize (finishAuthM5RecvKC true S K_on (Δ := Γtag) tagV (v srV)).queries primW primWS = qf at hF ⊢
    clear * - hP hS hF; omega
  · have hP := (prepareAuthM5RecvKC_size_le true S K_on opk (Δ := Γmst) mstV xV).1
    have hS := (evalRecvScheduleMkChalKC_bounds K_on K_ro (Δ := Γp) idxV slotsV mstV pV).2.2.2.1
    have hF := (finishAuthM5RecvKC_size_le true S K_on (Δ := Γtag) tagV (v srV)).1
    dsimp only [Γ0, Γs, Γx, Γsecb, Γidx, Γsc, Γslots, Γmst, Γp?, Γp, Γsr, Γtag,
      xV, idxV, slotsV, mstV, pV, srV, tagV] at hP hS hF
    dsimp only [mkSendLegRecvC, letV, bindV, caseOptV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      mkStSecb, mkStIdx, mkStCount, mkStSlots, mkStMst, mkStMk, pmrTag, aNone,
      v, Ext.wk, Comp.size, Expr.size] at hF ⊢
    rw [liftPrimComp_size_mk, liftPrimComp_size_mk]
    generalize (prepareAuthM5RecvKC true S K_on opk (Δ := Γmst) mstV xV).size = sp at hP ⊢
    generalize (evalRecvScheduleMkChalKC K_on K_ro (Δ := Γp) idxV slotsV mstV pV).size = ss at hS ⊢
    generalize (finishAuthM5RecvKC true S K_on (Δ := Γtag) tagV (v srV)).size = sf at hF ⊢
    clear * - hP hS hF; omega
  · have hP := (prepareAuthM5RecvKC_size_le true S K_on opk (Δ := Γmst) mstV xV).2
    have hS := (evalRecvScheduleMkChalKC_bounds K_on K_ro (Δ := Γp) idxV slotsV mstV pV).2.2.2.2
    have hF := (finishAuthM5RecvKC_size_le true S K_on (Δ := Γtag) tagV (v srV)).2
    dsimp only [Γ0, Γs, Γx, Γsecb, Γidx, Γsc, Γslots, Γmst, Γp?, Γp, Γsr, Γtag,
      xV, idxV, slotsV, mstV, pV, srV, tagV] at hP hS hF
    dsimp only [mkSendLegRecvC, letV, bindV, caseOptV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      mkStSecb, mkStIdx, mkStCount, mkStSlots, mkStMst, mkStMk, pmrTag, aNone,
      v, Ext.wk, compLitSize, exprLitSize] at hF ⊢
    rw [liftPrimComp_litSize_mk, liftPrimComp_litSize_mk]
    generalize compLitSize (prepareAuthM5RecvKC true S K_on opk (Δ := Γmst) mstV xV) = lp at hP ⊢
    generalize compLitSize (evalRecvScheduleMkChalKC K_on K_ro (Δ := Γp) idxV slotsV mstV pV) = ls at hS ⊢
    generalize compLitSize (finishAuthM5RecvKC true S K_on (Δ := Γtag) tagV (v srV)) = lf at hF ⊢
    clear * - hP hS hF; omega

theorem mkSendKindInitC_bounds (S : Setup) (b : QueryBudget) :
    (mkSendKindInitC S b).cost ≤ 800 + 2 * bits (min b.q_total S.N_send_tot) ∧
    (mkSendKindInitC S b).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight = 0 ∧
    (mkSendKindInitC S b).size ≤ 2000 + 20 * bits (min b.q_total S.N_send_tot) := by
  have hc : (mkSendInitDslK S b.q_total).cost ≤ 80 + bits (min b.q_total S.N_send_tot) := by
    rw [comp_cost_eq_astW]; auto_ast
  have hr64 : (mkSendInitDslK S b.q_total).queries (fun _ => 0) (sampR64W rfl) = 0 := by
    rw [comp_queries_eq_astW]; exact Nat.eq_zero_of_le_zero (by auto_ast)
  have hq : (mkSendInitDslK S b.q_total).queries chalIfacePrimQueryWeight (fun _ => 0) = 0 := by
    erw [comp_queries_eq_astW]; exact Nat.eq_zero_of_le_zero (by auto_ast)
  have hs : (mkSendInitDslK S b.q_total).size ≤ 140 + 2 * bits (min b.q_total S.N_send_tot) := by
    rw [comp_size_eq_astM]; auto_ast
  have hl : compLitSize (mkSendInitDslK S b.q_total) = 0 :=
    Nat.eq_zero_of_le_zero ((comp_lit_le_astM _).trans (by auto_ast))
  have hmC := mapComp_tlPrfMk_cost_le (mkSendInitDslK S b.q_total)
  have hmQ := mapComp_tlPrfMk_queries_le (mkSendInitDslK S b.q_total)
  have hmS := mapComp_tlPrfMk_size_le (mkSendInitDslK S b.q_total)
  have heC := emptyRoBothAvlE_cost_le (Γ := [embedTy (.prod .unit mkSendStTy), .unit])
  have heS := emptyRoBothAvlE_size_le (Γ := [embedTy (.prod .unit mkSendStTy), .unit])
  refine ⟨?_, ?_, ?_⟩
  · unfold mkSendKindInitC
    dsimp only [Comp.cost, Expr.cost, Expr.v0]
    rw [hr64] at hmC; pm_omega
  · unfold mkSendKindInitC
    dsimp only [Comp.queries]
    rw [Nat.add_zero]; rw [hq] at hmQ; exact Nat.eq_zero_of_le_zero hmQ
  · unfold mkSendKindInitC
    dsimp only [Comp.size, Expr.size, Expr.v0]
    pm_omega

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
  have hmEC : mE.cost = 7 := rfl
  have hmES : mE.size = 7 := rfl
  have hSndC : (Expr.snd (.v0 : Expr pqAtomicOps Γ' _)).cost = 2 := rfl
  have hSndS : (Expr.snd (.v0 : Expr pqAtomicOps Γ' _)).size = 2 := rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold syncMkSendShadowRespC
    rw [hmEC] at hRC hRtC; rw [hSndC] at hSC
    dsimp only [mE, Expr.v0, Expr.v1] at hSC hRC hRtC ⊢
    dsimp only [Comp.cost, Expr.cost]; pm_omega
  · unfold syncMkSendShadowRespC
    dsimp only [mE] at hSQ
    dsimp only [Comp.queries]
    rw [Nat.zero_add, Nat.add_zero]; exact hSQ
  · unfold syncMkSendShadowRespC
    rw [hmES] at hRS hRtS; rw [hSndS] at hSS
    dsimp only [mE, Expr.v0, Expr.v1] at hSS hRS hRtS ⊢
    dsimp only [Comp.size, Expr.size]; pm_omega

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
    dsimp only [body, letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.cost, Expr.cost]; pm_omega
  have hBodyR : body.queries (fun _ => 0) (sampR64W rfl) ≤ R := by
    dsimp only [body, letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.queries]; rw [Nat.zero_add, Nat.zero_add]; exact hR
  have hBodyQ : body.queries primW primWS ≤ Q := by
    dsimp only [body, letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.queries]; rw [Nat.zero_add, Nat.zero_add]; exact hQ
  have hBodyS : body.size ≤ Sz + 8 := by
    dsimp only [body, letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.size, Expr.size]; pm_omega
  have hBodyL : compLitSize body ≤ Lt := by
    dsimp only [body, letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, compLitSize, exprLitSize]; rw [Nat.zero_add, Nat.zero_add]; exact hLt
  let argE : Expr pqAtomicOps [embedTy arg, mkSendShadowStTy, authQueryAtomicTy] _ :=
    .pair (mkAtomMstE (.fst .v1)) .v0
  have hArgC : argE.cost = 8 := rfl
  have hArgS : argE.size = 8 := rfl
  have hbC := liftM5PrimChal1_tlPrfMk_cost_le body argE
  have hbQ := liftM5PrimChal1_tlPrfMk_queries_le body argE
  have hbS := liftM5PrimChal1_tlPrfMk_size_le body argE
  rw [hArgC] at hbC; rw [hArgS] at hbS
  refine ⟨?_, ?_, ?_⟩
  · unfold mkSendBaseArmC
    dsimp only [body, argE, Expr.v0, Expr.v1, Expr.v2] at hbC hBodyC hBodyR ⊢
    dsimp only [Comp.cost, Expr.cost, mkAtomSetMstE]
    pm_omega
  · unfold mkSendBaseArmC
    dsimp only [body, argE] at hbQ
    dsimp only [Comp.queries]
    rw [Nat.add_zero]; exact hbQ.trans hBodyQ
  · unfold mkSendBaseArmC
    dsimp only [body, argE, Expr.v0, Expr.v1, Expr.v2] at hbS hBodyS hBodyL ⊢
    dsimp only [Comp.size, Expr.size, mkAtomSetMstE]
    pm_omega

private theorem mkSendArm_send_bounds (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (mkSendArm_send S F opk).cost ≤
      162000 + 5400 * F.K_on + 2850 * min F.K_on S.N_dh + 825 * F.K_ro + 8500 * bits F.K_cap ∧
    (mkSendArm_send S F opk).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      min F.K_on S.N_dh * 20 + 18 ∧
    (mkSendArm_send S F opk).size ≤
      41000 + 80 * bits F.K_on + 120 * bits (min F.K_on S.N_dh) + 20 * bits F.K_ro +
        4 * bits (avlHeightCap F.K_cap) := by
  rcases mkSendLegSendC_bounds S F.K_on F.K_ro opk with ⟨hC, hR, hP, hS, hL⟩
  let argE : Expr pqAtomicOps [authSendQAtomicTy, mkSendShadowStTy, authQueryAtomicTy] _ :=
    .pair (.fst .v1) .v0
  have hArgC : argE.cost = 4 := rfl
  have hArgS : argE.size = 4 := rfl
  have hlC := liftM5Comp1_tlPrfMk_cost_le (mkSendLegSendC S F.K_on F.K_ro opk) argE
  have hlQ := liftM5Comp1_tlPrfMk_queries_le (mkSendLegSendC S F.K_on F.K_ro opk) argE
  have hlS := liftM5Comp1_tlPrfMk_size_le (mkSendLegSendC S F.K_on F.K_ro opk) argE
  rw [hArgC, hR] at hlC; rw [hArgS] at hlS
  have hSy := syncMkSendShadowRespC_bounds F.K_cap
    (.v0 : Expr pqAtomicOps [embedTy (.prod authRespTy mkSendStTy), authSendQAtomicTy,
      mkSendShadowStTy, authQueryAtomicTy] _) (.snd .v2)
  have hV0C : (Expr.v0 : Expr pqAtomicOps [embedTy (.prod authRespTy mkSendStTy), authSendQAtomicTy,
      mkSendShadowStTy, authQueryAtomicTy] _).cost = 1 := rfl
  have hV2C : (Expr.snd (.v2 : Expr pqAtomicOps [embedTy (.prod authRespTy mkSendStTy), authSendQAtomicTy,
      mkSendShadowStTy, authQueryAtomicTy] _)).cost = 2 := rfl
  have hV0S : (Expr.v0 : Expr pqAtomicOps [embedTy (.prod authRespTy mkSendStTy), authSendQAtomicTy,
      mkSendShadowStTy, authQueryAtomicTy] _).size = 1 := rfl
  have hV2S : (Expr.snd (.v2 : Expr pqAtomicOps [embedTy (.prod authRespTy mkSendStTy), authSendQAtomicTy,
      mkSendShadowStTy, authQueryAtomicTy] _)).size = 2 := rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold mkSendArm_send
    dsimp only [Comp.cost]
    refine (Nat.add_le_add_right (Nat.add_le_add (le_refl _) (syncMkSendShadowRespC_bounds _ _ _).1) 1).trans ?_
    dsimp only [argE, Expr.cost, Expr.v0, Expr.v1, Expr.v2] at hlC ⊢
    pm_omega
  · unfold mkSendArm_send
    dsimp only [Comp.queries]
    exact (Nat.add_le_add (hlQ.trans hP) (le_of_eq hSy.2.1)).trans (by pm_omega)
  · unfold mkSendArm_send
    dsimp only [Comp.size]
    refine (Nat.add_le_add_right (Nat.add_le_add (le_refl _) (syncMkSendShadowRespC_bounds _ _ _).2.2) 1).trans ?_
    dsimp only [argE, Expr.size, Expr.v0, Expr.v1, Expr.v2] at hlS ⊢
    pm_omega

private theorem mkSendArm_recv_bounds (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (mkSendArm_recv S F opk).cost ≤
      134500 + 855 * F.K_on + 42300 * min F.K_on S.N_dh + 825 * F.K_ro + 8500 * bits F.K_cap ∧
    (mkSendArm_recv S F opk).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      min F.K_on S.N_dh * 26 + 16 ∧
    (mkSendArm_recv S F opk).size ≤
      80000 + 140 * bits F.K_on + 100 * bits (min F.K_on S.N_dh) + 40 * bits F.K_ro +
        4 * bits (avlHeightCap F.K_cap) := by
  rcases mkSendLegRecvC_bounds S F.K_on F.K_ro opk with ⟨hC, hR, hP, hS, hL⟩
  let argE : Expr pqAtomicOps [authRecvQAtomicTy, mkSendShadowStTy, authQueryAtomicTy] _ :=
    .pair (.fst .v1) .v0
  have hArgC : argE.cost = 4 := rfl
  have hArgS : argE.size = 4 := rfl
  have hlC := liftM5Comp1_tlPrfMk_cost_le (mkSendLegRecvC S F.K_on F.K_ro opk) argE
  have hlQ := liftM5Comp1_tlPrfMk_queries_le (mkSendLegRecvC S F.K_on F.K_ro opk) argE
  have hlS := liftM5Comp1_tlPrfMk_size_le (mkSendLegRecvC S F.K_on F.K_ro opk) argE
  rw [hArgC, hR] at hlC; rw [hArgS] at hlS
  have hSy := syncMkSendShadowRespC_bounds F.K_cap
    (.v0 : Expr pqAtomicOps [embedTy (.prod authRespTy mkSendStTy), authRecvQAtomicTy,
      mkSendShadowStTy, authQueryAtomicTy] _) (.snd .v2)
  have hV0C : (Expr.v0 : Expr pqAtomicOps [embedTy (.prod authRespTy mkSendStTy), authRecvQAtomicTy,
      mkSendShadowStTy, authQueryAtomicTy] _).cost = 1 := rfl
  have hV2C : (Expr.snd (.v2 : Expr pqAtomicOps [embedTy (.prod authRespTy mkSendStTy), authRecvQAtomicTy,
      mkSendShadowStTy, authQueryAtomicTy] _)).cost = 2 := rfl
  have hV0S : (Expr.v0 : Expr pqAtomicOps [embedTy (.prod authRespTy mkSendStTy), authRecvQAtomicTy,
      mkSendShadowStTy, authQueryAtomicTy] _).size = 1 := rfl
  have hV2S : (Expr.snd (.v2 : Expr pqAtomicOps [embedTy (.prod authRespTy mkSendStTy), authRecvQAtomicTy,
      mkSendShadowStTy, authQueryAtomicTy] _)).size = 2 := rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold mkSendArm_recv
    dsimp only [Comp.cost]
    refine (Nat.add_le_add_right (Nat.add_le_add (le_refl _) (syncMkSendShadowRespC_bounds _ _ _).1) 1).trans ?_
    dsimp only [argE, Expr.cost, Expr.v0, Expr.v1, Expr.v2] at hlC ⊢
    pm_omega
  · unfold mkSendArm_recv
    dsimp only [Comp.queries]
    exact (Nat.add_le_add (hlQ.trans hP) (le_of_eq hSy.2.1)).trans (by pm_omega)
  · unfold mkSendArm_recv
    dsimp only [Comp.size]
    refine (Nat.add_le_add_right (Nat.add_le_add (le_refl _) (syncMkSendShadowRespC_bounds _ _ _).2.2) 1).trans ?_
    dsimp only [argE, Expr.size, Expr.v0, Expr.v1, Expr.v2] at hlS ⊢
    pm_omega

theorem mkSendArm_ro_bounds (S : Setup) (F : AuthKindFuels) :
    (mkSendArm_roQuery S F).cost ≤ 4420 * bits F.K_cap + 1600 ∧
    (mkSendArm_roRootQuery S F).cost ≤ 4420 * bits F.K_cap + 1600 ∧
    (mkSendArm_roQuery S F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight = 0 ∧
    (mkSendArm_roRootQuery S F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight = 0 ∧
    (mkSendArm_roQuery S F).size ≤ 2500 + 2 * bits (avlHeightCap F.K_cap) ∧
    (mkSendArm_roRootQuery S F).size ≤ 2500 + 2 * bits (avlHeightCap F.K_cap) := by
  let stE1 : Expr pqAtomicOps [PB 192, mkSendShadowStTy, authQueryAtomicTy] _ :=
    .pair (mkAtomMstE (.fst .v1)) (.snd .v1)
  let stE2 : Expr pqAtomicOps [.prod (PB 32) (PB 32), mkSendShadowStTy, authQueryAtomicTy] _ :=
    .pair (mkAtomMstE (.fst .v1)) (.snd .v1)
  have h1C := roM5ShadowArmC_cost_le aiPrfMk true F.K_cap stE1 .v0
  have h2C := roRootM5ShadowArmC_cost_le aiPrfMk true F.K_cap stE2 .v0
  have h1Q := roM5ShadowArmC_queries_zero aiPrfMk true authChalIfacePrimQueryWeight F.K_cap stE1 .v0
  have h2Q := roRootM5ShadowArmC_queries_zero aiPrfMk true authChalIfacePrimQueryWeight F.K_cap stE2 .v0
  have h1S := roM5ShadowArmC_size_le aiPrfMk true F.K_cap stE1 .v0
  have h2S := roRootM5ShadowArmC_size_le aiPrfMk true F.K_cap stE2 .v0
  have hSt1C : stE1.cost = 9 := rfl; have hSt2C : stE2.cost = 9 := rfl
  have hSt1S : stE1.size = 9 := rfl; have hSt2S : stE2.size = 9 := rfl
  have hV01C : (Expr.v0 : Expr pqAtomicOps [PB 192, mkSendShadowStTy, authQueryAtomicTy] _).cost = 1 := rfl
  have hV02C : (Expr.v0 : Expr pqAtomicOps [.prod (PB 32) (PB 32), mkSendShadowStTy, authQueryAtomicTy] _).cost = 1 := rfl
  have hV01S : (Expr.v0 : Expr pqAtomicOps [PB 192, mkSendShadowStTy, authQueryAtomicTy] _).size = 1 := rfl
  have hV02S : (Expr.v0 : Expr pqAtomicOps [.prod (PB 32) (PB 32), mkSendShadowStTy, authQueryAtomicTy] _).size = 1 := rfl
  rw [hSt1C, hV01C] at h1C; rw [hSt2C, hV02C] at h2C
  rw [hSt1S, hV01S] at h1S; rw [hSt2S, hV02S] at h2S
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold mkSendArm_roQuery; dsimp only [stE1, Expr.v0, Expr.v1, Expr.v2] at h1C ⊢
    dsimp only [Comp.cost, Expr.cost, mkAtomRebuildShadowE]; rw [cost_pqPrfMk_eq]; pm_omega
  · unfold mkSendArm_roRootQuery; dsimp only [stE2, Expr.v0, Expr.v1, Expr.v2] at h2C ⊢
    dsimp only [Comp.cost, Expr.cost, mkAtomRebuildShadowE]; rw [cost_pqPrfMk_eq]; pm_omega
  · unfold mkSendArm_roQuery; dsimp only [stE1] at h1Q; dsimp only [Comp.queries]; rw [Nat.add_zero]; exact h1Q
  · unfold mkSendArm_roRootQuery; dsimp only [stE2] at h2Q; dsimp only [Comp.queries]; rw [Nat.add_zero]; exact h2Q
  · unfold mkSendArm_roQuery; dsimp only [stE1, Expr.v0, Expr.v1, Expr.v2] at h1S ⊢
    dsimp only [Comp.size, Expr.size, mkAtomRebuildShadowE]; rw [size_pqPrfMk_eq]; pm_omega
  · unfold mkSendArm_roRootQuery; dsimp only [stE2, Expr.v0, Expr.v1, Expr.v2] at h2S ⊢
    dsimp only [Comp.size, Expr.size, mkAtomRebuildShadowE]; rw [size_pqPrfMk_eq]; pm_omega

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
    rw [hR] at hlC; pm_omega
  · unfold mkSendKindFinishC
    exact hlQ.trans hP
  · unfold mkSendKindFinishC
    simp only [Expr.size, Expr.v0, Expr.v1, mkAtomMstE] at hlS ⊢; pm_omega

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
    pm_omega
  have hRevS : (Comp.ret (I := pqPrfMkIface)
      (.pair aNoneAtomicE (.v1 : Expr pqAtomicOps [.unit, mkSendShadowStTy, authQueryAtomicTy] _) :
        Expr pqAtomicOps [.unit, mkSendShadowStTy, authQueryAtomicTy]
          (.prod (authCodec S).R mkSendShadowStTy))).size ≤ 30 := by
    have hA := aNoneAtomicE_size_le (Γ := [.unit, mkSendShadowStTy, authQueryAtomicTy])
    change (aNoneAtomicE (Γ := [.unit, mkSendShadowStTy, authQueryAtomicTy])).size + 1 + 1 + 1 ≤ 30
    pm_omega
  have hMd : min F.K_on S.N_dh ≤ F.K_on := Nat.min_le_left _ _
  let B0 := 162000 + 15000 * F.K_on + 32768 * min F.K_on S.N_dh + 825 * F.K_ro + 8500 * bits F.K_cap
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s q hk
    unfold mkSendKindHandleC
    refine (dispatchAuthQ_v1_costAt_kind0_le (S := S) (B₀ := B0)
      _ _ _ _ _ _ _ _ _ _ _ _ s q .nil hk
      (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega)
      (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega)
      (by exact hRevC.trans (by pm_omega)) (by pm_omega)).trans (by pm_omega)
  · intro s q hk
    unfold mkSendKindHandleC
    refine (dispatchAuthQ_v1_costAt_kind1_le (S := S) (B₁ := 4420 * bits F.K_cap + 1600)
      _ _ _ _ _ _ _ _ _ _ _ _ s q .nil hk hRoC hRtC).trans (by pm_omega)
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
      (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega)
      (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega)
      (by pm_omega) (by pm_omega) (by exact hRevC.trans (by pm_omega)) (by pm_omega)
    simp only [Expr.cost] at hD
    unfold mkSendKindHandleC
    exact hD.trans (by pm_omega)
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
      (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega)
      (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega)
      (by pm_omega) (by pm_omega) (by simp [Comp.queries]) (by pm_omega)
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
    exact hD.trans (by pm_omega)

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
  have hKdh : min F.K_on S.N_dh ≤ min b.q_total S.N_dh := by pm_omega
  have hCap : bits F.K_cap ≤ b.q_total + 3 := ofBudget_bits_K_cap_le S b
  have hCodec : (authCodec S).codecCost = 32 := rfl
  rw [hCodec, Nat.max_eq_right (by pm_omega)]
  have hStep : (mkSendKindHandleC S F).cost + 32 ≤
      187700 + 24325 * b.q_total + 32768 * min b.q_total S.N_dh := by pm_omega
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
  pm_omega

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
    Nat.mul_le_mul_left b.q_total (by pm_omega)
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
  pm_omega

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
  rw [hQ0, hQ1, hCodec, Nat.max_eq_right (by pm_omega), Nat.max_eq_right (by pm_omega)]
  rw [hKdh, hKon] at hFin ⊢
  have hOn : F.M_on * (162100 + 15000 * F.M_on + 32768 * F.M_dh + 825 * F.K_ro +
        8500 * bits F.K_cap + 32) ≤
      F.M_on * (160032 + 15825 * F.M_on + 32768 * F.M_dh + 825 * F.M_off +
        (8500 * bits F.K_cap + 2100)) :=
    Nat.mul_le_mul_left F.M_on (by pm_omega)
  have hOff : F.M_off * (4420 * bits F.K_cap + 1650 + 32) ≤
      F.M_off * (4420 * bits F.K_cap + 1750) :=
    Nat.mul_le_mul_left F.M_off (by pm_omega)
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
